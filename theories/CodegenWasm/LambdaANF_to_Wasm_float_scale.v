From Stdlib Require Import Reals ZArith Lia Lra.
From Flocq Require Import Core.Core.
From Flocq Require IEEE754.PrimFloat IEEE754.Bits IEEE754.Binary.
From Wasm Require Import datatypes operations.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm_primfloats
  CodegenWasm.LambdaANF_to_Wasm_primfloats_correct
  CodegenWasm.LambdaANF_to_Wasm_float_fields
  CodegenWasm.LambdaANF_to_Wasm_float_neighbours.

Local Open Scope Z_scope.
Local Notation shiftB := (@S.Bldexp 53 1024 PrimFloat.Hprec PrimFloat.Hmax S.mode_NE).
Local Notation mulB := (@S.Bmult 53 1024 PrimFloat.Hprec PrimFloat.Hmax S.mode_NE).

(** Multiplying by an exactly represented positive power of two performs
    the same single rounding as the source exponent operation. *)
Lemma mul_pow2_shiftB x p k :
  S.B2R p = bpow radix2 k -> S.is_finite p = true -> S.Bsign p = false ->
  mulB x p = shiftB x k.
Proof.
  intros E F Sign.
  pose proof (@S.Bmult_correct 53 1024 PrimFloat.Hprec PrimFloat.Hmax S.mode_NE x p) as Mul.
  pose proof (@S.Bldexp_correct 53 1024 PrimFloat.Hprec PrimFloat.Hmax S.mode_NE x k) as Scale.
  rewrite E,F,Sign,Bool.xorb_false_r,Bool.andb_true_r in Mul.
  destruct x as [sx|sx| |sx mx ex Hx].
  1-3: destruct p as [sp|sp| |sp mp ep Hp]; try discriminate;
    try (cbn in E; exfalso; pose proof (bpow_gt_0 radix2 k); lra);
    cbn in Sign; subst; try destruct sx; reflexivity.
  match type of Mul with context [if ?c then _ else _] => destruct c eqn:T end.
  - destruct Mul as [Mr [Mf Ms]]. destruct Scale as [Sr [Sf Ss]].
    apply S.B2R_Bsign_inj; try assumption; try congruence.
    rewrite Ms; [exact (eq_sym Ss)|].
    destruct (mulB _ _) eqn:U; try reflexivity; discriminate Mf.
  - apply S.B2SF_inj. congruence.
Qed.

Definition pow2bits k := (k+1023)*2^52.
Lemma decoded_pow2 k (K : -1022 <= k <= 1023) :
  let p := Binary.B2BSN _ _ (Bits.b64_of_bits (pow2bits k)) in
  S.B2R p = bpow radix2 k /\ S.is_finite p = true /\ S.Bsign p = false.
Proof.
  cbv zeta.
  assert (B : SF.bounded 53 1024 4503599627370496 (k-52) = true).
  { apply Bool.andb_true_iff. split; [apply Z.eqb_eq; apply canonical64; lia|apply Z.leb_le; lia]. }
  pose (v := @Binary.B754_finite 53 1024 false 4503599627370496 (k-52) B).
  assert (E : Bits.bits_of_b64 v = pow2bits k).
  { unfold v. rewrite finite_bits64. cbn [magnitude64]. unfold pow2bits. lia. }
  rewrite <- E. unfold Bits.b64_of_bits,Bits.bits_of_b64. rewrite Bits.binary_float_of_bits_of_binary_float.
  split; [|easy]. change (IZR 4503599627370496 * bpow radix2 (k-52) = bpow radix2 k)%R.
  replace (IZR 4503599627370496) with (bpow radix2 52) by reflexivity.
  rewrite <- bpow_plus. f_equal. lia.
Qed.

Lemma f64_scale_is_ldexp x k :
  -1022 <= k <= 1023 ->
  PrimFloat.Prim2B (prim_of_binary64 (Wasm_float.Float64.fmul x (Bits.b64_of_bits (pow2bits k)))) =
    shiftB (Binary.B2BSN _ _ x) k.
Proof.
  intro K. pose proof (f64_mul_correct x (Bits.b64_of_bits (pow2bits k))) as M.
  injection M as M. rewrite M,PrimFloat.mul_equiv. unfold prim_of_binary64.
  rewrite !PrimFloat.Prim2B_B2Prim. destruct (decoded_pow2 k K) as [E [F Sign]].
  now apply mul_pow2_shiftB.
Qed.

(** For a nonzero subnormal the first multiply of [frshiftexp] produces
    a normal number with the same normalized significand as the result.
    No bits are rounded off. *)
Lemma subnormal_scale54 s m H :
  Z.pos m < 2^52 ->
  let d := Z.pos (SF.digits2_pos m) in
  let n := Pos.iter xO m (Z.to_pos (53-d)) in
  S.B2SF (shiftB (@S.B754_finite 53 1024 s m (-1074) H) 54) =
    SF.S754_finite s n (d-1073) /\
  2^52 <= Z.pos n < 2^53.
Proof.
  intros M d n. pose proof (digits2_bounds m) as D. fold d in D.
  assert (Bd : 1 <= d <= 52).
  { assert (0 < d) by (unfold d; lia).
    destruct (Z_le_gt_dec d 52); [lia|].
    assert (2^52 <= 2^(d-1)) by (apply Z.pow_le_mono_r; lia). lia. }
  assert (N : Z.pos n = Z.pos m * 2^(53-d)).
  { pose proof (Zpower.shift_equiv (53-d) m ltac:(lia)) as K.
    rewrite Z.shiftl_mul_pow2 in K by lia. unfold n,Zpower.shift in *.
    destruct (53-d) eqn:E; try lia. exact K. }
  assert (Bn : 2^52 <= Z.pos n < 2^53).
  { rewrite N. assert (L : 2^52 = 2^(d-1)*2^(53-d)) by
      (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (U : 2^53 = 2^d*2^(53-d)) by
      (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    rewrite L,U. split; [apply Z.mul_le_mono_nonneg_r|apply Z.mul_lt_mono_pos_r];
      try lia; apply Z.pow_pos_nonneg; lia. }
  split; [|exact Bn].
  unfold S.Bldexp. rewrite S.B2SF_SF2B. unfold S.binary_round,S.shl_align_fexp,SF.shl_align.
  fold d. change (-1074+54) with (-1020).
  replace (SF.fexp 53 1024 (d+ -1020)) with (d-1073)
    by (unfold SF.fexp; change (SF.emin 53 1024) with (-1074); lia).
  replace (d-1073- -1020) with (-(53-d)) by lia.
  destruct (53-d) as [|p|p] eqn:Ep; try lia. fold n.
  change (S.binary_round_aux 53 1024 S.mode_NE s (Z.pos n) (d-1073) SF.loc_Exact =
    SF.S754_finite s n (d-1073)).
  rewrite round_aux_canonical64 by (apply canonical64; lia).
  unfold S.binary_fit_aux. rewrite (proj2 (Z.leb_le (d-1073) (1024-53))) by lia. reflexivity.
Qed.

Lemma pack_lor h l k :
  0 <= k -> 0 <= l < 2^k ->
  Z.lor (Z.shiftl h k) l = h*2^k+l.
Proof.
  intros K L. assert (D : Z.land (Z.shiftl h k) l = 0).
  { apply Z.bits_inj. intro i. rewrite Z.land_spec,Z.bits_0.
    destruct (Z_lt_ge_dec i k).
    - rewrite Z.shiftl_spec_low by lia. reflexivity.
    - replace l with (l mod 2^k) at 1 by (apply Z.mod_small; lia).
      rewrite Z.mod_pow2_bits_high by lia. apply Bool.andb_false_r. }
  rewrite <- (Z.lxor_lor _ _ D), <- (Z.add_nocarry_lxor _ _ D),Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

Lemma bitand_slice h l k :
  0 <= l < 2^52 ->
  Z.land (h*2^52+l) (k*2^52+(2^52-1)) = (Z.land h k)*2^52+l.
Proof.
  intro L. rewrite <- !pack_lor by lia.
  rewrite Z.land_lor_distr_l,!Z.land_lor_distr_r.
  rewrite <- Z.shiftl_land.
  replace (2^52-1) with (Z.ones 52) by reflexivity.
  rewrite !Z.land_ones by lia. rewrite (Z.mod_small l) by lia.
  rewrite (Z.shiftl_mul_pow2 h 52),Z.mod_mul by lia.
  assert (T : Z.land l (Z.shiftl k 52) = 0).
  { apply Z.bits_inj. intro i. rewrite Z.land_spec,Z.bits_0.
    destruct (Z_lt_ge_dec i 52).
    - rewrite Z.shiftl_spec_low by lia. apply Bool.andb_false_r.
    - replace l with (l mod 2^52) at 1 by (apply Z.mod_small; lia).
      rewrite Z.mod_pow2_bits_high by lia. reflexivity. }
  rewrite T,Z.lor_0_r,Z.lor_0_l. reflexivity.
Qed.

Lemma fraction_box_bits s ef frac :
  0 <= ef < 2048 -> 0 <= frac < 2^52 ->
  let high := (if s : bool then 2048 else 0)+ef in
  Z.lor (Z.land (high*2^52+frac) f64_sign_mant_mask) f64_half_exp_bits =
   ((if s then 2048 else 0)+1022)*2^52+frac.
Proof.
  intros E F h. change f64_sign_mant_mask with (2048*2^52+(2^52-1)).
  rewrite bitand_slice by lia.
  assert (Mask : Z.land h 2048 = (if s then 2048 else 0)).
  { assert (Eq : h = Z.lor (Z.shiftl (if s then 1 else 0) 11) ef)
      by (rewrite pack_lor by lia; unfold h; destruct s; lia).
    rewrite Eq,Z.land_lor_distr_l.
    assert (L : Z.land ef 2048 = 0).
    { apply Z.bits_inj. intro i. rewrite Z.land_spec,Z.bits_0.
      destruct (Z.eq_dec i 11) as [->|D].
      - replace ef with (ef mod 2^11) at 1 by (apply Z.mod_small; lia).
        rewrite Z.mod_pow2_bits_high by lia. reflexivity.
      - change 2048 with (2^11). rewrite Z.pow2_bits_false by lia. apply Bool.andb_false_r. }
    rewrite L,Z.lor_0_r. destruct s; reflexivity. }
  rewrite Mask, <- pack_lor by lia. change f64_half_exp_bits with (Z.shiftl 1022 52).
  rewrite (Z.lor_comm _ (Z.shiftl 1022 52)),Z.lor_assoc,<-Z.shiftl_lor,pack_lor by lia.
  destruct s; reflexivity.
Qed.

Definition fpword := Wasm_int.Int64.repr.
Definition uint := Wasm_int.Int64.unsigned.
Definition field_pack (s:bool) ef frac := ((if s then 2048 else 0)+ef)*2^52+frac.
Lemma packed_fields s ef frac :
  0 <= ef < 2048 -> 0 <= frac < 2^52 ->
  let w := fpword (field_pack s ef frac) in
  uint w = field_pack s ef frac /\ exponent64 w = ef /\ fraction64 w = frac /\ negative64 w = s.
Proof.
  intros E F w. assert (B : 0 <= field_pack s ef frac < 2^64) by (unfold field_pack; destruct s; lia).
  assert (U : uint w = field_pack s ef frac).
  { apply Wasm_int.Int64.unsigned_repr. change Wasm_int.Int64.max_unsigned with 18446744073709551615. lia. }
  split; [exact U|]. unfold exponent64,fraction64,negative64. fold (uint w). rewrite U. unfold field_pack.
  assert (D : (((if s then 2048 else 0)+ef)*2^52+frac)/2^52 = (if s then 2048 else 0)+ef) by lia.
  rewrite D. destruct s; split; [lia|split; [lia|apply Z.leb_le; lia]|lia|split; [lia|apply Z.leb_gt; lia]].
Qed.
Lemma unpack_fields w :
  uint w = field_pack (negative64 w) (exponent64 w) (fraction64 w).
Proof.
  unfold uint,field_pack,negative64,exponent64,fraction64.
  pose proof (Wasm_int.Int64.unsigned_range w) as B. change Wasm_int.Int64.modulus with (2^64) in B.
  destruct (Z.leb_spec (2^63) (Wasm_int.Int64.unsigned w)); lia.
Qed.
Definition scale54word w :=
  fpword (Bits.bits_of_b64 (Wasm_float.Float64.fmul (Bits.b64_of_bits (uint w)) (Bits.b64_of_bits f64_two_pow_54_bits))).
Definition frexp_words w :=
  if orb (exponent64 w =? 2047) (Z.land (uint w) f64_abs_mask =? 0) then (w,0)
  else let sub := exponent64 w =? 0 in let t := if sub then scale54word w else w in
    (fpword (Z.lor (Z.land (uint t) f64_sign_mant_mask) f64_half_exp_bits),
     exponent64 t+1079+(if sub then -54 else 0)).

Lemma scaled_subnormal_bits w m :
  exponent64 w = 0 -> fraction64 w = Z.pos m ->
  let d := Z.pos (SF.digits2_pos m) in
  let n := Pos.iter xO m (Z.to_pos (53-d)) in
  uint (scale54word w) = field_pack (negative64 w) (d+2) (Z.pos n-2^52) /\
  exponent64 (scale54word w) = d+2 /\ 2^52 <= Z.pos n < 2^53.
Proof.
  intros E F d n. set (x := Bits.b64_of_bits (uint w)).
  assert (M : Z.pos m < 2^52) by (rewrite <- F; apply Z.mod_pos_bound; lia).
  assert (R : represents_primfloat (prim_of_binary64 x) w) by reflexivity.
  pose proof (fields_to_spec _ _ R) as A. rewrite E,F in A.
  change (FloatOps.Prim2SF (prim_of_binary64 x) = SF.S754_finite (negative64 w) m (-1074)) in A.
  rewrite <- PrimFloat.B2SF_Prim2B in A. unfold prim_of_binary64 in A. rewrite PrimFloat.Prim2B_B2Prim in A.
  destruct (Binary.B2BSN _ _ x) as [s|s| |s mx ex Hx] eqn:Ex; try discriminate.
  injection A as -> -> ->.
  set (y := Wasm_float.Float64.fmul x (Bits.b64_of_bits f64_two_pow_54_bits)).
  pose proof (f64_scale_is_ldexp x 54 ltac:(lia)) as K.
  change (PrimFloat.Prim2B (prim_of_binary64 y) = shiftB (Binary.B2BSN _ _ x) 54) in K.
  unfold prim_of_binary64 in K. rewrite PrimFloat.Prim2B_B2Prim,Ex in K.
  pose proof (subnormal_scale54 (negative64 w) m Hx M) as [Q Bn]. fold d n in Q,Bn.
  rewrite <- K in Q.
  assert (Y : Bits.bits_of_b64 y = field_pack (negative64 w) (d+2) (Z.pos n-2^52)).
  { destruct y as [s|s|s pl h|s my ey Hy]; try discriminate.
    change (SF.S754_finite s my ey = SF.S754_finite (negative64 w) n (d-1073)) in Q.
    assert (Es : s = negative64 w) by congruence. assert (Em : my = n) by congruence.
    assert (Ee : ey = d-1073) by congruence.
    rewrite finite_bits64. rewrite Es,Em,Ee. cbn [magnitude64]. unfold field_pack. destruct (negative64 w); lia. }
  pose proof (digits2_bounds m) as D. fold d in D.
  assert (Bd : 1 <= d <= 52).
  { assert (0 < d) by (unfold d; lia). destruct (Z_le_gt_dec d 52); [lia|].
    assert (2^52 <= 2^(d-1)) by (apply Z.pow_le_mono_r; lia). lia. }
  change (scale54word w) with (fpword (Bits.bits_of_b64 y)).
  rewrite Y. destruct (packed_fields (negative64 w) (d+2) (Z.pos n-2^52) ltac:(lia) ltac:(lia))
    as [U [Ef _]]. auto.
Qed.

Lemma fraction_literal f s n :
  FloatOps.Prim2SF f = SF.S754_finite s n (-53) -> 2^52 <= Z.pos n < 2^53 ->
  bits_of_primfloat f = field_pack s 1022 (Z.pos n-2^52).
Proof.
  intros E B. unfold bits_of_primfloat. rewrite E. unfold f64_hidden_bit,field_pack.
  destruct (Z.ltb_spec (Z.pos n) 4503599627370496); destruct s; lia.
Qed.

Lemma frexp_words_correct w a mant exp :
  represents_primfloat a w -> Corelib.Floats.PrimFloat.frshiftexp a = (mant,exp) ->
  represents_primfloat mant (fst (frexp_words w)) /\ Uint63.to_Z exp = snd (frexp_words w).
Proof.
  intros R Pair. pose proof (frshiftexp_fields _ _ _ _ R Pair) as K. cbv zeta in K.
  pose proof (unpack_fields w) as U.
  assert (E : 0 <= exponent64 w < 2048) by (apply Z.mod_pos_bound; lia).
  assert (F : 0 <= fraction64 w < 2^52) by (apply Z.mod_pos_bound; lia).
  assert (A : Z.land (uint w) f64_abs_mask = exponent64 w*2^52+fraction64 w).
  { change f64_abs_mask with (Z.ones 63). rewrite Z.land_ones,U by lia.
    unfold field_pack. destruct (negative64 w); lia. }
  unfold frexp_words. rewrite A. destruct (Z.eqb_spec (exponent64 w) 2047) as [Max|Notmax].
  - cbn [orb fst snd]. injection K as K1 K2. split; [|exact K2].
    assert (mant = a) by (apply FloatAxioms.Prim2SF_inj; exact K1). congruence.
  - destruct (Z.eqb_spec (exponent64 w) 0) as [Ez|Ez].
    + rewrite Ez. replace (0*2^52+fraction64 w) with (fraction64 w) by lia.
      destruct (fraction64 w) as [|p|p] eqn:Ep; try lia.
      * cbn [orb Z.eqb fst snd]. injection K as K1 K2. split; [|exact K2].
        assert (mant = a) by (apply FloatAxioms.Prim2SF_inj; exact K1). congruence.
      * cbn [orb Z.eqb fst snd]. set (d := Z.pos (SF.digits2_pos p)) in *.
        set (n := Pos.iter xO p (Z.to_pos (53-d))) in *.
        change ((FloatOps.Prim2SF mant,Uint63.to_Z exp) = (SF.S754_finite (negative64 w) n (-53),1027+d)) in K.
        assert (K1 : FloatOps.Prim2SF mant = SF.S754_finite (negative64 w) n (-53)) by congruence.
        assert (K2 : Uint63.to_Z exp = 1027+d) by congruence.
        destruct (scaled_subnormal_bits w p Ez Ep) as [T [Te Bn]]. fold d n in T,Te,Bn.
        split; [|lia]. rewrite T. unfold field_pack. rewrite fraction_box_bits.
        -- fold (field_pack (negative64 w) 1022 (Z.pos n-2^52)).
           rewrite <- (fraction_literal _ _ _ K1 Bn). apply literal_represents_primfloat.
        -- rewrite <- Te. apply Z.mod_pos_bound; lia.
        -- lia.
    + assert (Nz : (exponent64 w*2^52+fraction64 w =? 0) = false) by (apply Z.eqb_neq; lia).
      rewrite Nz. cbn [orb fst snd]. destruct (fraction64 w+2^52) as [|p|p] eqn:Ep; try lia.
      assert (K1 : FloatOps.Prim2SF mant = SF.S754_finite (negative64 w) p (-53)) by congruence.
      assert (K2 : Uint63.to_Z exp = exponent64 w+1079) by congruence.
      split; [|lia]. rewrite U. unfold field_pack. rewrite fraction_box_bits by lia.
      replace (fraction64 w) with (Z.pos p-2^52) by lia.
      fold (field_pack (negative64 w) 1022 (Z.pos p-2^52)).
      rewrite <- (fraction_literal _ _ _ K1 ltac:(lia)). apply literal_represents_primfloat.
Qed.
