From Stdlib Require Import ZArith Lia Eqdep_dec.
From Flocq Require IEEE754.PrimFloat IEEE754.Bits IEEE754.Binary.
From compcert Require Floats.
From Wasm Require Import datatypes operations.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm_primfloats.

Local Open Scope Z_scope.

(** The encoder uses Rocq's single-NaN view.  Interpret it in the same
    binary64 format as WasmCert, choosing its default quiet NaN for literals. *)
Definition binary64_of_primfloat f : Bits.binary64 :=
  Binary.BSN2B _ _ Bits.default_nan_pl64 (PrimFloat.Prim2B f).

Lemma bits_of_primfloat_spec f :
  bits_of_primfloat f = Bits.bits_of_b64 (binary64_of_primfloat f).
Proof.
  unfold bits_of_primfloat, binary64_of_primfloat.
  rewrite <- PrimFloat.B2SF_Prim2B.
  destruct (PrimFloat.Prim2B f) as [s|s| |s m e H].
  1,2: now destruct s.
  - reflexivity.
  - change ((if s then 9223372036854775808 else 0) +
      (if Z.pos m <? 4503599627370496 then Z.pos m
       else (e + 1075) * 4503599627370496 + (Z.pos m - 4503599627370496)) =
      (if Z.leb 0 (Z.pos m - 4503599627370496) then
         Bits.join_bits 52 11 s (Z.pos m - 4503599627370496) (e - (-1074) + 1)
       else Bits.join_bits 52 11 s (Z.pos m) 0)).
    unfold Bits.join_bits. rewrite !Z.shiftl_mul_pow2 by lia.
    change (2^52) with 4503599627370496. change (2^11) with 2048.
    destruct (Z.ltb_spec (Z.pos m) 4503599627370496);
      destruct (Z.leb_spec 0 (Z.pos m - 4503599627370496)); destruct s; lia.
Qed.


(** This is a cross-type memory read: literals are stored with [i64.store],
    but arithmetic reads the very same eight bytes with [f64.load]. *)
Lemma deserialise_boxed_primfloat f :
  wasm_deserialise (serialise_i64 (Wasm_int.Int64.repr (bits_of_primfloat f))) T_f64 =
  VAL_float64 (binary64_of_primfloat f).
Proof.
  rewrite bits_of_primfloat_spec.
  set (b := binary64_of_primfloat f).
  assert (Hr : 0 <= Bits.bits_of_b64 b < 2 ^ 64).
  { apply (Bits.bits_of_binary_float_range 52 11); reflexivity. }
  change (VAL_float64 (Floats.Float.of_bits
    (Integers.Int64.repr (Memdata.decode_int (Memdata.encode_int 8
      (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr (Bits.bits_of_b64 b))))))) = VAL_float64 b).
  rewrite Memdata.decode_encode_int.
  unfold Wasm_int.Int64.unsigned, Wasm_int.Int64.repr.
  cbn [Wasm_int.Int64.intval].
  rewrite Wasm_int.Int64.Z_mod_modulus_id by (change (-1 < Bits.bits_of_b64 b < 2^64); lia).
  rewrite Z.mod_small by exact Hr.
  f_equal. exact (Floats.Float.of_to_bits b).
Qed.

Lemma bits_of_primfloat_roundtrip f :
  PrimFloat.B2Prim (Binary.B2BSN _ _ (Bits.b64_of_bits (bits_of_primfloat f))) = f.
Proof.
  rewrite bits_of_primfloat_spec. unfold Bits.b64_of_bits, Bits.bits_of_b64.
  rewrite Bits.binary_float_of_bits_of_binary_float.
  unfold binary64_of_primfloat. rewrite Binary.B2BSN_BSN2B.
  apply PrimFloat.B2Prim_Prim2B.
Qed.

(** Wasm NaNs carry a sign and payload. Rocq identifies all of them.
    Comparing boxes against the literal encoder would incorrectly reject,
    for example, the result of [f64.neg] on a canonical positive NaN. *)
Definition represents_primfloat (f : Corelib.Floats.PrimFloat.float) (word : i64) :=
  PrimFloat.B2Prim (Binary.B2BSN _ _ (Bits.b64_of_bits (Wasm_int.Int64.unsigned word))) = f.

Lemma literal_represents_primfloat f :
  represents_primfloat f (Wasm_int.Int64.repr (bits_of_primfloat f)).
Proof.
  unfold represents_primfloat, Wasm_int.Int64.unsigned, Wasm_int.Int64.repr.
  cbn [Wasm_int.Int64.intval]. rewrite Wasm_int.Int64.Z_mod_modulus_id.
  - apply bits_of_primfloat_roundtrip.
  - rewrite bits_of_primfloat_spec.
    pose proof (Bits.bits_of_binary_float_range 52 11 eq_refl eq_refl (binary64_of_primfloat f)).
    change (0 <= Bits.bits_of_b64 (binary64_of_primfloat f) < 2 ^ 64) in H.
    change (-1 < Bits.bits_of_b64 (binary64_of_primfloat f) < 2 ^ 64). lia.
Qed.

(** Comparison operates on the decoded values, independent of how a NaN
    was produced. These are the relops used by the boolean primitives. *)
Definition prim_of_binary64 (x : f64) := PrimFloat.B2Prim (Binary.B2BSN _ _ x).

Lemma f64_eq_correct x y :
  app_relop_f f64m ROF_eq x y =
  Corelib.Floats.PrimFloat.eqb (prim_of_binary64 x) (prim_of_binary64 y).
Proof.
  unfold prim_of_binary64. rewrite PrimFloat.eqb_equiv, !PrimFloat.Prim2B_B2Prim.
  reflexivity.
Qed.

Lemma f64_lt_correct x y :
  app_relop_f f64m ROF_lt x y =
  Corelib.Floats.PrimFloat.ltb (prim_of_binary64 x) (prim_of_binary64 y).
Proof.
  unfold prim_of_binary64. rewrite PrimFloat.ltb_equiv, !PrimFloat.Prim2B_B2Prim.
  reflexivity.
Qed.

Lemma f64_le_correct x y :
  app_relop_f f64m ROF_le x y =
  Corelib.Floats.PrimFloat.leb (prim_of_binary64 x) (prim_of_binary64 y).
Proof.
  unfold prim_of_binary64. rewrite PrimFloat.leb_equiv, !PrimFloat.Prim2B_B2Prim.
  reflexivity.
Qed.

Lemma f64_neg_correct x :
  prim_of_binary64 (app_unop_f f64m UOF_neg x) =
  Corelib.Floats.PrimFloat.opp (prim_of_binary64 x).
Proof.
  unfold prim_of_binary64. apply PrimFloat.Prim2B_inj.
  rewrite PrimFloat.opp_equiv, !PrimFloat.Prim2B_B2Prim.
  now destruct x as [[]|[]|[] p h|[] m e h].
Qed.

Lemma f64_abs_correct x :
  prim_of_binary64 (app_unop_f f64m UOF_abs x) =
  Corelib.Floats.PrimFloat.abs (prim_of_binary64 x).
Proof.
  unfold prim_of_binary64. apply PrimFloat.Prim2B_inj.
  rewrite PrimFloat.abs_equiv, !PrimFloat.Prim2B_B2Prim.
  now destruct x as [[]|[]|[] p h|[] m e h].
Qed.

Lemma nans_single_nan xs :
  Binary.B2BSN _ _ (Wasm_float.Float64.nans xs) =
  @BinarySingleNaN.B754_nan 53 1024.
Proof.
  pose proof (Wasm_float.Float64.nans_is_nan xs) as Hnan.
  destruct (Wasm_float.Float64.nans xs); try discriminate; reflexivity.
Qed.

Lemma f64_sqrt_correct x :
  prim_of_binary64 (app_unop_f f64m UOF_sqrt x) =
  Corelib.Floats.PrimFloat.sqrt (prim_of_binary64 x).
Proof.
  change (prim_of_binary64 (Wasm_float.Float64.fsqrt x) =
          Corelib.Floats.PrimFloat.sqrt (prim_of_binary64 x)).
  apply PrimFloat.Prim2B_inj. unfold prim_of_binary64.
  rewrite PrimFloat.sqrt_equiv, !PrimFloat.Prim2B_B2Prim.
  unfold Wasm_float.Float64.fsqrt.
  destruct x as [[]|[]|s p h|[] m e h];
    cbn [Wasm_float.Float64.is_nan Binary.is_nan Wasm_float.Float64.is_zero
         Wasm_float.Float64.sign Binary.Bsign]; try rewrite nans_single_nan; try reflexivity.
  do 2 match goal with
  | |- context [if @eqtype.eq_op ?T ?a ?b then _ else _] =>
      destruct (@eqtype.eq_op T a b) eqn:E;
      [pose proof (ssrbool.elimT (@eqtype.eqP T a b) E); discriminate|clear E]
  end.
  unfold Wasm_float.Float64.sqrt, Binary.Bsqrt. rewrite Binary.B2BSN_BSN2B.
  replace Wasm_float.FloatSize64.prec_gt_0 with PrimFloat.Hprec by (apply UIP_dec; decide equality).
  replace Wasm_float.FloatSize64.Hmax with PrimFloat.Hmax by (apply UIP_dec; decide equality). reflexivity.
Qed.

Local Transparent Wasm_float.FloatSize64.mul Floats.Float.mul.
Lemma f64_of_uint63_correct i :
  prim_of_binary64 (Wasm_float.float_convert_ui64 f64m (Wasm_int.Int64.repr (Uint63.to_Z i))) =
  Corelib.Floats.PrimFloat.of_uint63 i.
Proof.
  apply PrimFloat.Prim2B_inj. unfold prim_of_binary64.
  rewrite PrimFloat.Prim2B_B2Prim, PrimFloat.of_int63_equiv.
  change (Wasm_float.float_convert_ui64 f64m (Wasm_int.Int64.repr (Uint63.to_Z i)))
    with (Wasm_float.Float64.BofZ (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr (Uint63.to_Z i)))).
  rewrite Wasm_int.Int64.unsigned_repr by (pose proof (Uint63.to_Z_bounded i);
    change Wasm_int.Int64.max_unsigned with 18446744073709551615; change Uint63.wB with (2^63) in *; lia).
  unfold Wasm_float.Float64.BofZ, IEEE754_extra.BofZ, Binary.binary_normalize.
  rewrite Binary.B2BSN_BSN2B'.
  replace Wasm_float.FloatSize64.prec_gt_0 with PrimFloat.Hprec by (apply UIP_dec; decide equality).
  replace Wasm_float.FloatSize64.Hmax with PrimFloat.Hmax by (apply UIP_dec; decide equality). reflexivity.
Qed.

Lemma f64_mul_correct x y :
  option_map prim_of_binary64 (app_binop_f f64m BOF_mul x y) =
  Some (Corelib.Floats.PrimFloat.mul (prim_of_binary64 x) (prim_of_binary64 y)).
Proof.
  change (Some (prim_of_binary64 (Wasm_float.Float64.fmul x y)) =
    Some (Corelib.Floats.PrimFloat.mul (prim_of_binary64 x) (prim_of_binary64 y))).
  f_equal. apply PrimFloat.Prim2B_inj.
  unfold prim_of_binary64. rewrite PrimFloat.mul_equiv, !PrimFloat.Prim2B_B2Prim.
  unfold Wasm_float.Float64.fmul.
  destruct x as [[]|[]|sx px hx|[] mx ex hx],
           y as [[]|[]|sy py hy|[] my ey hy];
    cbn [Wasm_float.Float64.is_nan Binary.is_nan Wasm_float.Float64.is_infinity
         Wasm_float.Float64.is_zero Wasm_float.Float64.sign Binary.Bsign
         orb andb negb]; try rewrite nans_single_nan; try reflexivity;
    unfold Wasm_float.FloatSize64.mul, Floats.Float.mul, Binary.Bmult;
    rewrite Binary.B2BSN_BSN2B; reflexivity.
Qed.

Local Transparent Wasm_float.FloatSize64.div Floats.Float.div.
Lemma f64_div_correct x y :
  option_map prim_of_binary64 (app_binop_f f64m BOF_div x y) =
  Some (Corelib.Floats.PrimFloat.div (prim_of_binary64 x) (prim_of_binary64 y)).
Proof.
  change (Some (prim_of_binary64 (Wasm_float.Float64.fdiv x y)) =
    Some (Corelib.Floats.PrimFloat.div (prim_of_binary64 x) (prim_of_binary64 y))).
  f_equal. apply PrimFloat.Prim2B_inj.
  unfold prim_of_binary64. rewrite PrimFloat.div_equiv, !PrimFloat.Prim2B_B2Prim.
  unfold Wasm_float.Float64.fdiv.
  destruct x as [[]|[]|sx px hx|[] mx ex hx],
           y as [[]|[]|sy py hy|[] my ey hy];
    cbn [Wasm_float.Float64.is_nan Binary.is_nan Wasm_float.Float64.is_infinity
         Wasm_float.Float64.is_zero Wasm_float.Float64.sign Binary.Bsign
         orb andb negb]; try rewrite nans_single_nan; try reflexivity;
    unfold Wasm_float.FloatSize64.div, Floats.Float.div, Binary.Bdiv;
    rewrite Binary.B2BSN_BSN2B; reflexivity.
Qed.

(** Correspondence between Wasm comparisons/arithmetic and Rocq binary64. *)
Definition prim_lt_tag a b := match Corelib.Floats.PrimFloat.compare a b with
  | PrimFloat.FLt => true | _ => false end.
Definition prim_gt_tag a b := match Corelib.Floats.PrimFloat.compare a b with
  | PrimFloat.FGt => true | _ => false end.
Definition prim_eq_tag a b := match Corelib.Floats.PrimFloat.compare a b with
  | PrimFloat.FEq => true | _ => false end.

Lemma f64_compare_tests x y :
  app_relop_f f64m ROF_lt x y = prim_lt_tag (prim_of_binary64 x) (prim_of_binary64 y) /\
  app_relop_f f64m ROF_gt x y = prim_gt_tag (prim_of_binary64 x) (prim_of_binary64 y) /\
  app_relop_f f64m ROF_eq x y = prim_eq_tag (prim_of_binary64 x) (prim_of_binary64 y).
Proof.
  unfold prim_lt_tag, prim_gt_tag, prim_eq_tag, prim_of_binary64.
  rewrite PrimFloat.compare_equiv, !PrimFloat.Prim2B_B2Prim.
  set (cmp := Binary.Bcompare 53 1024 x y).
  change ((match cmp with Some Lt => true | _ => false end) =
    (match FloatAxioms.flatten_cmp_opt cmp with PrimFloat.FLt => true | _ => false end) /\
    (match cmp with Some Gt => true | _ => false end) =
    (match FloatAxioms.flatten_cmp_opt cmp with PrimFloat.FGt => true | _ => false end) /\
    (match cmp with Some Eq => true | _ => false end) =
    (match FloatAxioms.flatten_cmp_opt cmp with PrimFloat.FEq => true | _ => false end)).
  destruct cmp as [[| |]|]; auto.
Qed.

(** WasmCert short-circuits exact cancellation to positive zero before
    dispatching to CompCert's arithmetic. Flocq instead normalizes a
    zero signed mantissa. *)
Lemma float_add_cancellation s m e h :
  @BinarySingleNaN.Bplus 53 1024 PrimFloat.Hprec PrimFloat.Hmax BinarySingleNaN.mode_NE
    (@BinarySingleNaN.B754_finite _ _ s m e h)
    (@BinarySingleNaN.B754_finite _ _ (negb s) m e h) =
  @BinarySingleNaN.B754_zero _ _ false.
Proof.
  cbn [BinarySingleNaN.Bplus]. unfold BinarySingleNaN.Fplus_naive.
  destruct s; cbn [negb SpecFloat.cond_Zopp]; rewrite ?Z.add_opp_diag_l, ?Z.add_opp_diag_r; reflexivity.
Qed.

Local Transparent Wasm_float.FloatSize64.add Floats.Float.add.
Lemma f64_add_correct x y :
  option_map prim_of_binary64 (app_binop_f f64m BOF_add x y) =
  Some (Corelib.Floats.PrimFloat.add (prim_of_binary64 x) (prim_of_binary64 y)).
Proof.
  change (Some (prim_of_binary64 (Wasm_float.Float64.fadd x y)) =
    Some (Corelib.Floats.PrimFloat.add (prim_of_binary64 x) (prim_of_binary64 y))).
  f_equal. apply PrimFloat.Prim2B_inj. unfold prim_of_binary64.
  rewrite PrimFloat.add_equiv, !PrimFloat.Prim2B_B2Prim.
  unfold Wasm_float.Float64.fadd.
  destruct x as [[]|[]|sx px hx|sx mx ex hx],
           y as [[]|[]|sy py hy|sy my ey hy];
    cbn [Wasm_float.Float64.is_nan Binary.is_nan Wasm_float.Float64.is_infinity
         Wasm_float.Float64.is_zero Wasm_float.Float64.sign Binary.Bsign
         orb andb negb]; try rewrite nans_single_nan; try reflexivity.
  match goal with |- context [if @eqtype.eq_op ?T ?a ?b then _ else _] =>
    destruct (@eqtype.eq_op T a b) eqn:E;
      [pose proof (ssrbool.elimT (@eqtype.eqP T a b) E) as Eq|] end.
  - unfold Wasm_float.Float64.opp, Binary.Bopp in Eq. cbn in Eq. inversion Eq; subst.
    replace hx with hy by (apply UIP_dec; decide equality).
    symmetry. destruct sy; [exact (float_add_cancellation false my ey hy)|exact (float_add_cancellation true my ey hy)].
  - unfold Wasm_float.FloatSize64.add, Floats.Float.add, Binary.Bplus. rewrite Binary.B2BSN_BSN2B. reflexivity.
Qed.

Local Transparent Wasm_float.FloatSize64.sub Floats.Float.sub.
Lemma f64_sub_correct x y :
  option_map prim_of_binary64 (app_binop_f f64m BOF_sub x y) =
  Some (Corelib.Floats.PrimFloat.sub (prim_of_binary64 x) (prim_of_binary64 y)).
Proof.
  change (Some (prim_of_binary64 (Wasm_float.Float64.fsub x y)) =
    Some (Corelib.Floats.PrimFloat.sub (prim_of_binary64 x) (prim_of_binary64 y))).
  f_equal. apply PrimFloat.Prim2B_inj. unfold prim_of_binary64.
  rewrite PrimFloat.sub_equiv, !PrimFloat.Prim2B_B2Prim.
  unfold Wasm_float.Float64.fsub.
  destruct x as [[]|[]|sx px hx|sx mx ex hx],
           y as [[]|[]|sy py hy|sy my ey hy];
    cbn [Wasm_float.Float64.is_nan Binary.is_nan Wasm_float.Float64.is_infinity
         Wasm_float.Float64.is_zero Wasm_float.Float64.sign Binary.Bsign
         orb andb negb]; try rewrite nans_single_nan; try reflexivity.
  match goal with |- context [if @eqtype.eq_op ?T ?a ?b then _ else _] =>
    destruct (@eqtype.eq_op T a b) eqn:E;
      [pose proof (ssrbool.elimT (@eqtype.eqP T a b) E) as Eq|] end.
  - inversion Eq; subst. cbn [Binary.B2BSN BinarySingleNaN.Bminus].
    unfold BinarySingleNaN.Fplus_naive. destruct sy; cbn [negb SpecFloat.cond_Zopp];
      rewrite ?Z.add_opp_diag_l, ?Z.add_opp_diag_r; reflexivity.
  - unfold Wasm_float.FloatSize64.sub, Floats.Float.sub, Binary.Bminus. rewrite Binary.B2BSN_BSN2B. reflexivity.
Qed.
