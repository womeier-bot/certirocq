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
