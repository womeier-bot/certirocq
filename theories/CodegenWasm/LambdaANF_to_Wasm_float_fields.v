From Stdlib Require Import ZArith Lia Uint63.
From Flocq Require IEEE754.PrimFloat IEEE754.Bits IEEE754.Binary.
From Wasm Require Import datatypes operations.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm_primfloats
  CodegenWasm.LambdaANF_to_Wasm_primfloats_correct.
Local Open Scope Z_scope.

(** Decode the raw IEEE fields before forgetting the NaN payload. *)
Definition exponent64 (w : i64) := (Wasm_int.Int64.unsigned w / 2^52) mod 2048.
Definition fraction64 (w : i64) := Wasm_int.Int64.unsigned w mod 2^52.
Definition negative64 (w : i64) := (2^63 <=? Wasm_int.Int64.unsigned w).

Lemma fields_to_spec f w :
  represents_primfloat f w ->
  FloatOps.Prim2SF f =
  let e := exponent64 w in let m := fraction64 w in let s := negative64 w in
  if e =? 0 then
    match m with Z0 => SpecFloat.S754_zero s | Zpos p => SpecFloat.S754_finite s p (-1074)
               | Zneg _ => SpecFloat.S754_nan end
  else if e =? 2047 then
    match m with Z0 => SpecFloat.S754_infinity s | _ => SpecFloat.S754_nan end
  else match m + 2^52 with Zpos p => SpecFloat.S754_finite s p (e-1075)
                           | _ => SpecFloat.S754_nan end.
Proof.
  intros <-. rewrite PrimFloat.Prim2SF_B2Prim, Binary.B2SF_B2BSN.
  unfold Bits.b64_of_bits, Bits.binary_float_of_bits. rewrite Binary.B2SF_FF2B.
  unfold Bits.binary_float_of_bits_aux, Bits.split_bits.
  change (Z.pow 2 52 * Z.pow 2 11) with (2^63).
  fold (negative64 w) (fraction64 w). change (2^11) with 2048. fold (exponent64 w).
  change (2048-1) with 2047.
  destruct (exponent64 w =? 0) eqn:E0;
    [destruct (fraction64 w)|destruct (exponent64 w =? 2047) eqn:Ei;
      [destruct (fraction64 w)|destruct (fraction64 w + 2^52)]]; try reflexivity.
  cbn [Binary.FF2SF]. f_equal. change (exponent64 w + -1074 - 1 = exponent64 w - 1075). lia.
Qed.

Lemma digits2_bounds p :
  2 ^ (Z.pos (SpecFloat.digits2_pos p)-1) <= Z.pos p < 2 ^ Z.pos (SpecFloat.digits2_pos p).
Proof.
  induction p; [| |easy]; cbn [SpecFloat.digits2_pos]; rewrite Pos2Z.inj_succ;
  replace (Z.succ (Z.pos (SpecFloat.digits2_pos p))-1) with (Z.pos (SpecFloat.digits2_pos p)) by lia;
  rewrite Z.pow_succ_r by lia;
  assert (E : 2 ^ Z.pos (SpecFloat.digits2_pos p) = 2 * 2 ^ (Z.pos (SpecFloat.digits2_pos p)-1))
    by (rewrite <- Z.pow_succ_r by lia; f_equal; lia); lia.
Qed.

Definition class_of_fields w :=
  let e := exponent64 w in let m := fraction64 w in let s := negative64 w in
  if e =? 2047 then
    if m =? 0 then if s then FloatClass.NInf else FloatClass.PInf else FloatClass.NaN
  else if e =? 0 then
    if m =? 0 then if s then FloatClass.NZero else FloatClass.PZero
    else if s then FloatClass.NSubn else FloatClass.PSubn
  else if s then FloatClass.NNormal else FloatClass.PNormal.

Lemma classify_fields f w :
  represents_primfloat f w -> PrimFloat.classify f = class_of_fields w.
Proof.
  intro H. rewrite FloatAxioms.classify_spec, (fields_to_spec _ _ H).
  unfold class_of_fields. cbv zeta.
  assert (Bm : 0 <= fraction64 w < 2^52) by (unfold fraction64; apply Z.mod_pos_bound; lia).
  destruct (exponent64 w =? 0) eqn:E.
  - apply Z.eqb_eq in E. rewrite E. destruct (fraction64 w) as [|p|p] eqn:Ep; try lia;
      destruct (negative64 w); try reflexivity;
      assert (D : (Z.pos (SpecFloat.digits2_pos p) =? 53) = false)
        by (apply Z.eqb_neq; intro K; pose proof (digits2_bounds p) as B; rewrite K in B; lia);
      unfold FloatAxioms.SF64classify,SpecFloat.SFclassify; change FloatOps.prec with 53; now rewrite D.
  - destruct (exponent64 w =? 2047); [destruct (fraction64 w); destruct (negative64 w); try reflexivity; lia|].
    destruct (fraction64 w+2^52) as [|p|p] eqn:Ep; try lia.
    pose proof (digits2_bounds p) as B.
    assert (D : Z.pos (SpecFloat.digits2_pos p) = 53).
    { destruct (Z.lt_trichotomy (Z.pos (SpecFloat.digits2_pos p)) 53) as [L|[L|L]]; auto.
      - assert (2 ^ Z.pos (SpecFloat.digits2_pos p) <= 2^52) by (apply Z.pow_le_mono_r; lia). lia.
      - assert (2^53 <= 2 ^ (Z.pos (SpecFloat.digits2_pos p)-1)) by (apply Z.pow_le_mono_r; lia). lia. }
    destruct (negative64 w); unfold FloatAxioms.SF64classify,SpecFloat.SFclassify;
      rewrite D; reflexivity.
Qed.

Lemma normfr_mantissa_fields f w :
  represents_primfloat f w ->
  Uint63.to_Z (PrimFloat.normfr_mantissa f) =
    if exponent64 w =? 1022 then fraction64 w + 2^52 else 0.
Proof.
  intro H. rewrite FloatAxioms.normfr_mantissa_spec, (fields_to_spec _ _ H).
  assert (Bm : 0 <= fraction64 w < 2^52) by (unfold fraction64; apply Z.mod_pos_bound; lia).
  set (e := exponent64 w). set (m := fraction64 w) in *.
  cbv zeta.
  destruct (Z.eqb_spec e 0) as [->|H0]; [destruct m; reflexivity|].
  destruct (Z.eqb_spec e 2047) as [->|Hmax]; [destruct m; reflexivity|].
  destruct (m + 2^52) eqn:Em; try lia.
  change (Z.of_N (if (e-1075 =? -53) then N.pos p else 0%N) =
    (if e =? 1022 then Z.pos p else 0)).
  destruct (Z.eqb_spec (e-1075) (-53)), (Z.eqb_spec e 1022); cbn; lia.
Qed.

(** The two components computed by frexp, before boxing the product.  In
    particular the exponent of an exceptional input is *zero*, not the bias. *)
Lemma frshiftexp_fields f w mant exp :
  represents_primfloat f w -> PrimFloat.frshiftexp f = (mant, exp) ->
  (FloatOps.Prim2SF mant, Uint63.to_Z exp) =
  let e := exponent64 w in let m := fraction64 w in let s := negative64 w in
  if e =? 2047 then (FloatOps.Prim2SF f, 0)
  else if e =? 0 then
    match m with
    | Zpos p =>
      let d := Z.pos (SpecFloat.digits2_pos p) in
      (SpecFloat.S754_finite s (Pos.iter xO p (Z.to_pos (53-d))) (-53), 1027+d)
    | _ => (FloatOps.Prim2SF f, 0)
    end
  else match m + 2^52 with
       | Zpos p => (SpecFloat.S754_finite s p (-53), e+1079)
       | _ => (FloatOps.Prim2SF f, 0)
       end.
Proof.
  intros R Hpair. pose proof (FloatAxioms.frshiftexp_spec f) as H.
  rewrite Hpair in H. cbv zeta in H |- *.
  rewrite (fields_to_spec _ _ R) in H |- *. cbv zeta in H |- *.
  change FloatOps.shift with 2101 in H. change FloatOps.prec with 53 in H.
  change FloatOps.emax with 1024 in H.
  assert (Bm : 0 <= fraction64 w < 2^52) by (apply Z.mod_pos_bound; lia).
  destruct (exponent64 w =? 0) eqn:E, (exponent64 w =? 2047) eqn:T;
    try (apply Z.eqb_eq in E; apply Z.eqb_eq in T; lia).
  - destruct (fraction64 w) as [|p|p] eqn:M; try lia.
    + cbn [SpecFloat.SFfrexp] in H. injection H as -> Hz. f_equal; lia.
    + pose proof (digits2_bounds p) as B.
      assert (D : (53 <=? Z.pos (SpecFloat.digits2_pos p)) = false).
      { apply Z.leb_gt. destruct (Z_lt_ge_dec (Z.pos (SpecFloat.digits2_pos p)) 53); auto.
        assert (2^52 <= 2^(Z.pos (SpecFloat.digits2_pos p)-1)) by (apply Z.pow_le_mono_r; lia). lia. }
      cbn [SpecFloat.SFfrexp] in H. rewrite D in H. injection H as -> Hz.
      change (Uint63.to_Z exp - 2101 = -1074+53-(53-Z.pos (SpecFloat.digits2_pos p))) in Hz.
      f_equal; lia.
  - destruct (fraction64 w); cbn [SpecFloat.SFfrexp] in H; injection H as -> Hz; f_equal; lia.
  - destruct (fraction64 w + 2^52) as [|p|p] eqn:M; try lia.
    pose proof (digits2_bounds p) as B.
    assert (D : (53 <=? Z.pos (SpecFloat.digits2_pos p)) = true).
    { apply Z.leb_le. destruct (Z_lt_ge_dec (Z.pos (SpecFloat.digits2_pos p)) 53); try lia.
      assert (2^(Z.pos (SpecFloat.digits2_pos p)) <= 2^52) by (apply Z.pow_le_mono_r; lia). lia. }
    cbn [SpecFloat.SFfrexp] in H. rewrite D in H. injection H as -> Hz. f_equal; lia.
Qed.
