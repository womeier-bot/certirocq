From Stdlib Require Import ZArith Lia.
From Flocq Require IEEE754.PrimFloat IEEE754.Bits IEEE754.Binary.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm_float_fields.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm_primfloats
  CodegenWasm.LambdaANF_to_Wasm_primfloats_correct.
From Wasm Require Import datatypes operations.
Local Open Scope Z_scope.
Module S := BinarySingleNaN.
Module SF := Corelib.Floats.SpecFloat.

Definition magnitude64 (x : SF.spec_float) :=
  match x with
  | SF.S754_finite _ m e => Z.pos m + (e+1074)*2^52
  | SF.S754_infinity _ => 2047*2^52
  | _ => 0
  end.

Lemma digits_in_binade m k :
  2^(k-1) <= Z.pos m < 2^k -> 0 < k -> Z.pos (SF.digits2_pos m) = k.
Proof.
  intros B K. pose proof (digits2_bounds m) as D.
  destruct (Z.lt_trichotomy (Z.pos (SF.digits2_pos m)) k) as [L|[E|G]]; auto.
  - assert (2^Z.pos (SF.digits2_pos m) <= 2^(k-1)) by (apply Z.pow_le_mono_r; lia). lia.
  - assert (2^k <= 2^(Z.pos (SF.digits2_pos m)-1)) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

(* A neighbour's sign must also be retained when its magnitude reaches zero. *)
Definition sign64 x := match x with SF.S754_zero s | SF.S754_infinity s
  | SF.S754_finite s _ _ => s | SF.S754_nan => false end.

Lemma canonical64 m e :
  -1074 <= e -> Z.pos m < 2^53 -> (e = -1074 \/ 2^52 <= Z.pos m) ->
  SF.fexp 53 1024 (Z.pos (SF.digits2_pos m)+e) = e.
Proof.
  intros B M [->|N]; unfold SF.fexp; change (SF.emin 53 1024) with (-1074).
  - pose proof (digits2_bounds m) as D.
    assert (Z.pos (SF.digits2_pos m) <= 53).
    { destruct (Z_le_gt_dec (Z.pos (SF.digits2_pos m)) 53); auto.
      assert (2^53 <= 2^(Z.pos (SF.digits2_pos m)-1)) by (apply Z.pow_le_mono_r; lia). lia. }
    lia.
  - rewrite (digits_in_binade m 53) by lia. lia.
Qed.

Lemma round_aux_canonical64 mode s m e :
  SF.fexp 53 1024 (Z.pos (SF.digits2_pos m)+e) = e ->
  S.binary_round_aux 53 1024 mode s (Z.pos m) e SF.loc_Exact =
  S.binary_fit_aux 53 1024 mode s m e.
Proof.
  intro H. unfold S.binary_round_aux, SF.shr_fexp. cbn [SF.Zdigits2].
  rewrite H, Z.sub_diag. cbn [SF.shr SF.shr_record_of_loc SF.shr_m SF.loc_of_shr_record].
  assert (C : S.choice_mode mode s (Z.pos m) SF.loc_Exact = Z.pos m) by (destruct mode,s; reflexivity).
  rewrite C. cbn [SF.Zdigits2]. rewrite H,Z.sub_diag. reflexivity.
Qed.

Lemma round_canonical64 mode s m e :
  SF.fexp 53 1024 (Z.pos (SF.digits2_pos m)+e) = e ->
  S.binary_round 53 1024 mode s m e = S.binary_fit_aux 53 1024 mode s m e.
Proof.
  intro H. unfold S.binary_round,S.shl_align_fexp,SF.shl_align. rewrite H,Z.sub_diag.
  now apply round_aux_canonical64.
Qed.

Lemma bounded64 m e : SF.bounded 53 1024 m e = true ->
  -1074 <= e <= 971 /\ Z.pos m < 2^53 /\ (e = -1074 \/ 2^52 <= Z.pos m).
Proof.
  unfold SF.bounded,SF.canonical_mantissa,SF.fexp. change (SF.emin 53 1024) with (-1074).
  rewrite Bool.andb_true_iff,Z.eqb_eq,Z.leb_le. intros [C E]. pose proof (digits2_bounds m) as D.
  split; [lia|]. split.
  - assert (2^Z.pos (SF.digits2_pos m) <= 2^53) by (apply Z.pow_le_mono_r; lia). lia.
  - destruct (Z.eq_dec e (-1074)); auto. right.
    assert (Z.pos (SF.digits2_pos m) = 53) by lia. rewrite H in D. lia.
Qed.

Lemma round_grow64 m e :
  SF.bounded 53 1024 m e = true ->
  let r := S.binary_round 53 1024 S.mode_UP false (m+1)%positive e in
  sign64 r = false /\
  magnitude64 (S.binary_round 53 1024 S.mode_UP false (m+1)%positive e) =
  magnitude64 (SF.S754_finite false m e) + 1.
Proof.
  intro H. cbv zeta. destruct (bounded64 _ _ H) as [B [M C]].
  destruct (Z.eq_dec (Z.pos m+1) (2^53)) as [E|E].
  - assert (Eq : (m+1)%positive = 9007199254740992%positive) by lia.
    rewrite Eq. unfold S.binary_round,S.shl_align_fexp,SF.shl_align.
    change (Z.pos (SF.digits2_pos 9007199254740992)) with 54.
    assert (F : SF.fexp 53 1024 (54+e) = e+1) by (unfold SF.fexp; change (SF.emin 53 1024) with (-1074); lia).
    rewrite F. replace (e+1-e) with 1 by lia.
    unfold S.binary_round_aux,SF.shr_fexp. cbn [SF.Zdigits2].
    change (Z.pos (SF.digits2_pos 9007199254740992)) with 54.
    rewrite F. replace (e+1-e) with 1 by lia.
    match goal with |- sign64 ?r = _ /\ _ =>
      change r with
      (let '(mrs,ex) := SF.shr (SF.shr_record_of_loc (2^52) SF.loc_Exact) (e+1)
           (SF.fexp 53 1024 (53+(e+1))-(e+1)) in
       match SF.shr_m mrs with Z0 => SF.S754_zero false | Zpos p => S.binary_fit_aux 53 1024 S.mode_UP false p ex
       | Zneg _ => SF.S754_nan end) end.
    replace (SF.fexp 53 1024 (53+(e+1))-(e+1)) with 0 by
      (unfold SF.fexp; change (SF.emin 53 1024) with (-1074); lia).
    cbn [SF.shr SF.shr_m SF.shr_record_of_loc]. unfold S.binary_fit_aux.
    change (2^52) with 4503599627370496.
    destruct (Z.leb_spec (e+1) (1024-53)); split; try reflexivity;
      cbn [magnitude64 S.binary_overflow S.overflow_to_inf negb]; lia.
  - rewrite round_canonical64 by (apply canonical64; lia).
    unfold S.binary_fit_aux. rewrite (proj2 (Z.leb_le e (1024-53))) by lia.
    split; [reflexivity|]. cbn [magnitude64]. lia.
Qed.

Lemma round_shrink64 m e :
  SF.bounded 53 1024 m e = true ->
  let r := S.binary_round 53 1024 S.mode_ZR true (xO m-1)%positive (e-1) in
  sign64 r = true /\ magnitude64 r = magnitude64 (SF.S754_finite true m e)-1.
Proof.
  intro H. cbv zeta. destruct (bounded64 _ _ H) as [B [M C]].
  destruct (Z.eq_dec (Z.pos m) 1) as [U|U].
  { assert (m = 1%positive) by lia. assert (e = -1074) by lia. subst. vm_compute; auto. }
  destruct (Z.eq_dec (Z.pos m) (2^52)) as [E|E]; [destruct (Z.eq_dec e (-1074)) as [Emin|Above]|].
  2: { assert (Eq : (xO m-1)%positive = 9007199254740991%positive) by lia.
       rewrite Eq,round_canonical64 by (apply canonical64; lia).
       unfold S.binary_fit_aux. rewrite (proj2 (Z.leb_le (e-1) (1024-53))) by lia.
       split; [reflexivity|]. cbn [magnitude64]. lia. }
  all: assert (Cq : e = -1074 \/ 2^52 < Z.pos m) by lia.
  all: clear C; clear E; try clear Emin.
  all: set (q := Pos.pred m); assert (Eq : Z.pos q = Z.pos m - 1) by (unfold q; lia);
       assert (Ep : (xO m-1)%positive = xI q) by lia; rewrite Ep.
  all: assert (D : SF.fexp 53 1024 (Z.pos (SF.digits2_pos (xI q))+(e-1)) = e).
  all: try solve [
    destruct Cq as [->|G]; unfold SF.fexp; change (SF.emin 53 1024) with (-1074);
    [pose proof (digits2_bounds (xI q)) as Bd;
     assert (Z.pos (SF.digits2_pos (xI q)) <= 54) by
       (destruct (Z_le_gt_dec (Z.pos (SF.digits2_pos (xI q))) 54); auto;
        assert (2^54 <= 2^(Z.pos (SF.digits2_pos (xI q))-1)) by (apply Z.pow_le_mono_r; lia); lia); lia
    |rewrite (digits_in_binade (xI q) 54) by lia; lia]].
  all: unfold S.binary_round,S.shl_align_fexp,SF.shl_align; rewrite D;
       replace (e-(e-1)) with 1 by lia; unfold S.binary_round_aux,SF.shr_fexp; cbn [SF.Zdigits2];
       rewrite D; replace (e-(e-1)) with 1 by lia.
  all: match goal with |- sign64 ?r = _ /\ _ => change r with
    (let '(mrs,ex) := SF.shr_fexp 53 1024 (Z.pos q) (e-1+1) SF.loc_Exact in
     match SF.shr_m mrs with Z0 => SF.S754_zero true | Zpos p => S.binary_fit_aux 53 1024 S.mode_ZR true p ex
     | Zneg _ => SF.S754_nan end) end.
  all: replace (e-1+1) with e by lia; unfold SF.shr_fexp; cbn [SF.Zdigits2];
    rewrite (canonical64 q e) by lia; rewrite Z.sub_diag; cbn [SF.shr SF.shr_m SF.shr_record_of_loc];
    unfold S.binary_fit_aux; rewrite (proj2 (Z.leb_le e (1024-53))) by lia;
    split; [reflexivity|cbn [magnitude64]; lia].
Qed.

Definition next_prim (up : bool) := if up then Corelib.Floats.PrimFloat.next_up else Corelib.Floats.PrimFloat.next_down.
Definition next_B (up : bool) := if up then @S.Bsucc 53 1024 PrimFloat.Hprec PrimFloat.Hmax
  else @S.Bpred 53 1024 PrimFloat.Hprec PrimFloat.Hmax.
Lemma next_equiv up f : PrimFloat.Prim2B (next_prim up f) = next_B up (PrimFloat.Prim2B f).
Proof. destruct up; [apply PrimFloat.next_up_equiv|apply PrimFloat.next_down_equiv]. Qed.

Lemma succ_finite64 s m e H :
  let r := S.B2SF (@S.Bsucc 53 1024 PrimFloat.Hprec PrimFloat.Hmax (S.B754_finite s m e H)) in
  sign64 r = s /\ magnitude64 r = magnitude64 (SF.S754_finite s m e) + (if s then -1 else 1).
Proof.
  destruct s; unfold S.Bsucc; rewrite S.B2SF_SF2B.
  - exact (round_shrink64 m e H).
  - exact (round_grow64 m e H).
Qed.
Lemma next_finite64 up s m e H :
  let r := S.B2SF (next_B up (@S.B754_finite 53 1024 s m e H)) in
  sign64 r = s /\ magnitude64 r = magnitude64 (SF.S754_finite s m e) + (if xorb up s then 1 else -1).
Proof.
  destruct up; cbv zeta.
  - destruct s; apply succ_finite64.
  - unfold next_B,S.Bpred. cbn [S.Bopp].
    pose proof (succ_finite64 (negb s) m e H) as K.
    pose proof (@S.is_nan_Bsucc 53 1024 PrimFloat.Hprec PrimFloat.Hmax (S.B754_finite (negb s) m e H)) as N.
    destruct (S.Bsucc _) as [t|t| |t p k h]; try discriminate;
      destruct s,t; cbn [S.B2SF S.Bopp negb xorb sign64 magnitude64] in *; intuition congruence.
Qed.

Lemma finite_bits64 s m e H :
  Bits.bits_of_b64 (@Binary.B754_finite 53 1024 s m e H) =
  (if s then 2^63 else 0) + magnitude64 (SF.S754_finite s m e).
Proof.
  destruct (bounded64 _ _ H) as [B [M C]].
  unfold Bits.bits_of_b64,Bits.bits_of_binary_float,Bits.join_bits.
  rewrite !Z.shiftl_mul_pow2 by lia.
  change (Zpower 2 52) with 4503599627370496. change (SF.emin (52+1) (2^(11-1))) with (-1074).
  destruct (Z.leb_spec 0 (Z.pos m-4503599627370496)); destruct s; cbn [magnitude64]; lia.
Qed.

Lemma encode_non_nan64 f :
  S.is_nan (PrimFloat.Prim2B f) = false ->
  bits_of_primfloat f = (if sign64 (FloatOps.Prim2SF f) then 2^63 else 0) + magnitude64 (FloatOps.Prim2SF f).
Proof.
  rewrite bits_of_primfloat_spec, <- PrimFloat.B2SF_Prim2B. unfold binary64_of_primfloat.
  destruct (PrimFloat.Prim2B f) as [[]|[]| |s m e H]; try discriminate; try reflexivity.
  intro. apply finite_bits64.
Qed.

Definition neighbour_word (up : bool) w :=
  let u := Wasm_int.Int64.unsigned w in
  let x := Bits.b64_of_bits u in
  if app_relop_f f64m ROF_ne x x then w else
  if (u =? (if up then f64_pos_inf_bits else f64_neg_inf_bits)) then w else
  if app_relop_f f64m ROF_eq x (Bits.b64_of_bits 0) then
    Wasm_int.Int64.repr (if up then f64_min_subn_bits else f64_neg_min_subn_bits)
  else Wasm_int.Int64.repr (if xorb up (negative64 w) then u+1 else u-1).

Lemma neighbour_word_correct up w a :
  represents_primfloat a w -> represents_primfloat (next_prim up a) (neighbour_word up w).
Proof.
  intro R. set (u := Wasm_int.Int64.unsigned w).
  remember (Bits.b64_of_bits u) as x eqn:X.
  assert (U : Bits.bits_of_b64 x = u).
  { rewrite X. apply Bits.bits_of_binary_float_of_bits. apply Wasm_int.Int64.unsigned_range. }
  change (prim_of_binary64 (Bits.b64_of_bits u) = a) in R. rewrite <- X in R.
  assert (A : PrimFloat.Prim2B a = Binary.B2BSN _ _ x)
    by (rewrite <- R; apply PrimFloat.Prim2B_B2Prim).
  destruct x as [s|s|s p h|s m e H].
  1,2: destruct s; change u with (Wasm_int.Int64.unsigned w) in U;
    apply (f_equal Wasm_int.Int64.repr) in U; rewrite Wasm_int.Int64.repr_unsigned in U;
    rewrite <- U, <- R; destruct up; vm_compute; reflexivity.
  - assert (Na : next_prim up a = a).
    { apply PrimFloat.Prim2B_inj. rewrite next_equiv,A. destruct up; reflexivity. }
    rewrite Na. unfold neighbour_word. fold u. rewrite <- X.
    change (represents_primfloat a w). unfold represents_primfloat. fold u. rewrite <- X. exact R.
  - pose proof (finite_bits64 s m e H) as V. rewrite U in V.
    destruct (bounded64 _ _ H) as [B [M C]].
    assert (Range : 0 < magnitude64 (SF.S754_finite s m e) < 2047*2^52) by (cbn [magnitude64]; lia).
    assert (N : S.is_nan (next_B up (@S.B754_finite 53 1024 s m e H)) = false)
      by (destruct up; [apply S.is_nan_Bsucc|apply S.is_nan_Bpred]).
    pose proof (next_finite64 up s m e H) as [Sign Mag].
    assert (E : bits_of_primfloat (next_prim up a) =
        u + (if xorb up s then 1 else -1)).
    { rewrite encode_non_nan64; [|now rewrite next_equiv,A].
      rewrite <- PrimFloat.B2SF_Prim2B,next_equiv,A. cbn [Binary.B2BSN].
      change ((if sign64 (S.B2SF (next_B up (@S.B754_finite 53 1024 s m e H))) then 2^63 else 0)
        + magnitude64 (S.B2SF (next_B up (@S.B754_finite 53 1024 s m e H))) =
        u+(if xorb up s then 1 else -1)).
      rewrite Sign,Mag,V. lia. }
    assert (Ne : app_relop_f f64m ROF_ne (@Binary.B754_finite 53 1024 s m e H)
      (@Binary.B754_finite 53 1024 s m e H) = false).
    { change (negb (@S.Beqb 53 1024 (S.B754_finite s m e H) (S.B754_finite s m e H)) = false).
      rewrite S.Beqb_refl. reflexivity. }
    assert (Zero : app_relop_f f64m ROF_eq (@Binary.B754_finite 53 1024 s m e H) (Bits.b64_of_bits 0) = false)
      by (destruct s; reflexivity).
    assert (Fixp : (u =? (if up then f64_pos_inf_bits else f64_neg_inf_bits)) = false)
      by (apply Z.eqb_neq; destruct s,up; unfold f64_pos_inf_bits,f64_neg_inf_bits; lia).
    assert (Signbit : negative64 w = s).
    { unfold negative64. fold u. destruct s; [apply Z.leb_le|apply Z.leb_gt]; lia. }
    unfold neighbour_word. fold u. rewrite <- X,Ne,Fixp,Zero,Signbit.
    replace (if xorb up s then u+1 else u-1) with (bits_of_primfloat (next_prim up a))
      by (rewrite E; destruct (xorb up s); lia).
    apply literal_represents_primfloat.
Qed.
