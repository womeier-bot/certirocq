From Stdlib Require Import ZArith Lia Eqdep_dec.
From Flocq Require IEEE754.PrimFloat IEEE754.Bits IEEE754.Binary.
From compcert Require Floats.
From Wasm Require Import datatypes operations.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm_primfloats_correct.
Local Open Scope Z_scope.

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
