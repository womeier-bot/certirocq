From Stdlib Require Import ZArith Lia Eqdep_dec.
From Flocq Require IEEE754.PrimFloat IEEE754.Bits IEEE754.Binary.
From compcert Require Floats.
From Wasm Require Import datatypes operations.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm_primfloats.

From CertiRocq.CodegenWasm Require Import LambdaANF_to_Wasm_correct LambdaANF_to_Wasm_primops_correct.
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

From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From compcert Require Floats.
From Flocq Require IEEE754.Bits.
From Wasm Require Import datatypes operations host opsem type_preservation.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm
  CodegenWasm.LambdaANF_to_Wasm_utils
  CodegenWasm.LambdaANF_to_Wasm_primints
  CodegenWasm.LambdaANF_to_Wasm_primfloats.
Module FloatExpressions.
Import ListNotations.

Section FloatExpressions.
Context `{ho : host}.
Local Open Scope N_scope.
Local Notation run hs sr fr code val :=
  (reduce_trans (hs,sr,fr,map AI_basic code) (hs,sr,fr,[AI_basic (BI_const_num val)])).

Lemma float_operand_reduce hs sr fr m i addr word :
  smem sr (f_inst fr) = Some m ->
  lookup_N (f_locs fr) i = Some (VAL_num (VAL_int32 (N_to_i32 addr))) ->
  (Z.of_N addr < Wasm_int.Int32.modulus)%Z ->
  load_i64 m addr = Some (VAL_int64 word) ->
  run hs sr fr (load_local_f64 i)
    (VAL_float64 (Bits.b64_of_bits (Wasm_int.Int64.unsigned word))).
Proof.
  intros Hm Hi Hb Hw. unfold load_i64 in Hw.
  destruct (load m addr 0 8) as [bs|] eqn:Hd; try discriminate.
  change (Some (VAL_int64 (Wasm_int.Int64.repr (Memdata.decode_int bs))) = Some (VAL_int64 word)) in Hw.
  injection Hw as <-.
  change (Bits.b64_of_bits (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr (Memdata.decode_int bs))))
    with (Floats.Float.of_bits (Integers.Int64.repr (Memdata.decode_int bs))).
  eapply rt_trans with (y := (hs,sr,fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)));
      AI_basic (BI_load T_f64 None {|memarg_offset:=0; memarg_align:=2|})])).
  - apply rt_step. apply r_elimr with (es := [AI_basic (BI_local_get i)])
        (es' := [AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)))])
        (les := [AI_basic (BI_load T_f64 None {|memarg_offset:=0; memarg_align:=2|})]).
    apply r_local_get with (v:=VAL_num (VAL_int32 (N_to_i32 addr))). exact Hi.
  - apply rt_step. apply r_load_success with (m:=m) (bs:=bs); [exact Hm|].
    cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id by lia. now rewrite N2Z.id.
Qed.

Lemma float_binop_expr hs sr fr m i j a b wi wj op f g h :
  smem sr (f_inst fr) = Some m ->
  lookup_N (f_locs fr) i = Some (VAL_num (VAL_int32 (N_to_i32 a))) ->
  lookup_N (f_locs fr) j = Some (VAL_num (VAL_int32 (N_to_i32 b))) ->
  (Z.of_N a < Wasm_int.Int32.modulus)%Z -> (Z.of_N b < Wasm_int.Int32.modulus)%Z ->
  load_i64 m a = Some (VAL_int64 wi) -> load_i64 m b = Some (VAL_int64 wj) ->
  represents_primfloat f wi -> represents_primfloat g wj ->
  (forall x y, option_map prim_of_binary64 (app_binop_f f64m op x y) =
     Some (h (prim_of_binary64 x) (prim_of_binary64 y))) ->
  exists z, run hs sr fr (load_local_f64 i ++ load_local_f64 j ++ [BI_binop T_f64 (Binop_f op)])
                (VAL_float64 z) /\ prim_of_binary64 z = h f g.
Proof.
  intros Hm Hi Hj Ha Hb Hwi Hwj Hf Hg Hspec.
  set (x := Bits.b64_of_bits (Wasm_int.Int64.unsigned wi)).
  set (y := Bits.b64_of_bits (Wasm_int.Int64.unsigned wj)).
  specialize (Hspec x y). destruct (app_binop_f f64m op x y) as [z|] eqn:E; try discriminate.
  exists z. split.
  - apply (eval_bin_code hs sr fr _ _ T_f64 (Binop_f op) (VAL_float64 x) (VAL_float64 y)).
    + exact (float_operand_reduce _ _ _ _ _ _ _ Hm Hi Ha Hwi).
    + exact (float_operand_reduce _ _ _ _ _ _ _ Hm Hj Hb Hwj).
    + reflexivity.
    + change (option_map VAL_float64 (app_binop_f f64m op x y) = Some (VAL_float64 z)). now rewrite E.
  - injection Hspec as ->. change (prim_of_binary64 x = f) in Hf. change (prim_of_binary64 y = g) in Hg. now rewrite Hf,Hg.
Qed.
Lemma float_unop_expr hs sr fr m i a wi op f h :
  smem sr (f_inst fr) = Some m ->
  lookup_N (f_locs fr) i = Some (VAL_num (VAL_int32 (N_to_i32 a))) ->
  (Z.of_N a < Wasm_int.Int32.modulus)%Z ->
  load_i64 m a = Some (VAL_int64 wi) -> represents_primfloat f wi ->
  (forall x, prim_of_binary64 (app_unop_f f64m op x) = h (prim_of_binary64 x)) ->
  exists z, run hs sr fr (load_local_f64 i ++ [BI_unop T_f64 (Unop_f op)])
                 (VAL_float64 z) /\ prim_of_binary64 z = h f.
Proof.
  intros Hm Hi Ha Hwi Hf Hspec. set (x := Bits.b64_of_bits (Wasm_int.Int64.unsigned wi)).
  exists (app_unop_f f64m op x). split.
  - rewrite map_app. eapply rt_trans. apply app_trans.
    exact (float_operand_reduce _ _ _ _ _ _ _ Hm Hi Ha Hwi).
    apply rt_step. constructor. apply rs_unop. reflexivity.
  - rewrite Hspec. change (prim_of_binary64 x = f) in Hf. now rewrite Hf.
Qed.

(** After [f64.store], reading the box through the integer view used by
    the representation relation yields the actual result's bit pattern. *)
Local Transparent Floats.Float.to_bits.
Lemma float_store_represents m m' a z :
  store m a 0 (serialise_num (VAL_float64 z)) 8 = Some m' ->
  exists w, load_i64 m' a = Some (VAL_int64 w) /\
            represents_primfloat (prim_of_binary64 z) w.
Proof.
  intro Hstore.
  pose proof (store_load_i64 _ _ _ (serialise_num (VAL_float64 z)) eq_refl Hstore) as Hr.
  exists (Wasm_int.Int64.repr (Bits.bits_of_b64 z)).
  assert (Hb : (0 <= Bits.bits_of_b64 z < 2^64)%Z)
    by apply (Bits.bits_of_binary_float_range 52 11 eq_refl eq_refl).
  split.
  - rewrite Hr. change (Some (VAL_int64 (Wasm_int.Int64.repr
      (Memdata.decode_int (Memdata.encode_int 8 (Integers.Int64.unsigned (Floats.Float.to_bits z)))))) =
      Some (VAL_int64 (Wasm_int.Int64.repr (Bits.bits_of_b64 z)))).
    rewrite Memdata.decode_encode_int. unfold Floats.Float.to_bits.
    rewrite Integers.Int64.unsigned_repr by (change Integers.Int64.max_unsigned with 18446744073709551615%Z; lia).
    rewrite Z.mod_small; [reflexivity|exact Hb].
  - unfold represents_primfloat, prim_of_binary64.
    rewrite Wasm_int.Int64.unsigned_repr by (change Wasm_int.Int64.max_unsigned with 18446744073709551615%Z; lia).
    unfold Bits.b64_of_bits, Bits.bits_of_b64. now rewrite Bits.binary_float_of_bits_of_binary_float.
Qed.
Lemma float_box_expr hs sr fr m base code z :
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z -> base+8 <= mem_length m ->
  run hs sr fr code (VAL_float64 z) ->
  exists m' s', store m base 0 (serialise_num (VAL_float64 z)) 8 = Some m' /\
    supdate_glob (replace_memory sr m') (f_inst fr) glob_mem_ptr
      (VAL_num (VAL_int32 (N_to_i32 (base+8)))) = Some s' /\
    reduce_trans (hs,sr,fr,map AI_basic (box_result glob_mem_ptr T_f64 code))
      (hs,s',fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))]) /\
    smem s' (f_inst fr) = Some m' /\
    exists w, load_i64 m' base = Some (VAL_int64 w) /\ represents_primfloat (prim_of_binary64 z) w.
Proof.
  intros Hi Hm Hg Hb Hspace He. destruct (box_eight_bytes hs sr fr m base code (VAL_float64 z) T_f64
    eq_refl eq_refl Hi Hm Hg Hb Hspace He) as [m' [s' [Hw [Hu [Hr Hm']]]]].
  exists m',s'. repeat split; try assumption. now eapply float_store_represents.
Qed.
Lemma boxed_float_binop_reduce hs sr fr m base i j a b wi wj op f g h :
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z -> base+8 <= mem_length m ->
  lookup_N (f_locs fr) i = Some (VAL_num (VAL_int32 (N_to_i32 a))) ->
  lookup_N (f_locs fr) j = Some (VAL_num (VAL_int32 (N_to_i32 b))) ->
  (Z.of_N a < Wasm_int.Int32.modulus)%Z -> (Z.of_N b < Wasm_int.Int32.modulus)%Z ->
  load_i64 m a = Some (VAL_int64 wi) -> load_i64 m b = Some (VAL_int64 wj) ->
  represents_primfloat f wi -> represents_primfloat g wj ->
  (forall x y, option_map prim_of_binary64 (app_binop_f f64m op x y) =
     Some (h (prim_of_binary64 x) (prim_of_binary64 y))) ->
  exists m' s' z w,
    reduce_trans (hs,sr,fr,map AI_basic (primfloat_binop glob_mem_ptr op i j))
      (hs,s',fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))]) /\
    store m base 0 (serialise_num (VAL_float64 z)) 8 = Some m' /\
    supdate_glob (replace_memory sr m') (f_inst fr) glob_mem_ptr
      (VAL_num (VAL_int32 (N_to_i32 (base+8)))) = Some s' /\
    smem s' (f_inst fr) = Some m' /\ load_i64 m' base = Some (VAL_int64 w) /\
    represents_primfloat (h f g) w.
Proof.
  intros Hidx Hm Hg Hb Hspace Hi Hj Ha Hb' Hwi Hwj Hf Hg' Hspec.
  destruct (float_binop_expr hs sr fr m i j a b wi wj op f g h Hm Hi Hj Ha Hb' Hwi Hwj Hf Hg' Hspec)
    as [z [He Hz]].
  destruct (float_box_expr _ _ _ _ _ _ _ Hidx Hm Hg Hb Hspace He)
    as [m' [s' [Hw [Hu [Hr [Hm' [w [Hl Hval]]]]]]]].
  exists m',s',z,w. rewrite <- Hz. auto 8.
Qed.

Lemma boxed_float_unop_reduce hs sr fr m base i a wi op f h :
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z -> base+8 <= mem_length m ->
  lookup_N (f_locs fr) i = Some (VAL_num (VAL_int32 (N_to_i32 a))) ->
  (Z.of_N a < Wasm_int.Int32.modulus)%Z ->
  load_i64 m a = Some (VAL_int64 wi) -> represents_primfloat f wi ->
  (forall x, prim_of_binary64 (app_unop_f f64m op x) = h (prim_of_binary64 x)) ->
  exists m' s' z w,
    reduce_trans (hs,sr,fr,map AI_basic (primfloat_unop glob_mem_ptr op i))
      (hs,s',fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))]) /\
    store m base 0 (serialise_num (VAL_float64 z)) 8 = Some m' /\
    supdate_glob (replace_memory sr m') (f_inst fr) glob_mem_ptr
      (VAL_num (VAL_int32 (N_to_i32 (base+8)))) = Some s' /\
    smem s' (f_inst fr) = Some m' /\ load_i64 m' base = Some (VAL_int64 w) /\
    represents_primfloat (h f) w.
Proof.
  intros Hidx Hm Hg Hb Hspace Hi Ha Hwi Hf Hspec.
  destruct (float_unop_expr hs sr fr m i a wi op f h Hm Hi Ha Hwi Hf Hspec) as [z [He Hz]].
  destruct (float_box_expr _ _ _ _ _ _ _ Hidx Hm Hg Hb Hspace He)
    as [m' [s' [Hw [Hu [Hr [Hm' [w [Hl Hval]]]]]]]].
  exists m',s',z,w. rewrite <- Hz. auto 8.
Qed.
Lemma float_relop_expr hs sr fr m i j a b wi wj op f g h :
  smem sr (f_inst fr) = Some m ->
  lookup_N (f_locs fr) i = Some (VAL_num (VAL_int32 (N_to_i32 a))) ->
  lookup_N (f_locs fr) j = Some (VAL_num (VAL_int32 (N_to_i32 b))) ->
  (Z.of_N a < Wasm_int.Int32.modulus)%Z -> (Z.of_N b < Wasm_int.Int32.modulus)%Z ->
  load_i64 m a = Some (VAL_int64 wi) -> load_i64 m b = Some (VAL_int64 wj) ->
  represents_primfloat f wi -> represents_primfloat g wj ->
  (forall x y, app_relop_f f64m op x y = h (prim_of_binary64 x) (prim_of_binary64 y)) ->
  run hs sr fr (load_local_f64 i ++ load_local_f64 j ++ [BI_relop T_f64 (Relop_f op)])
    (VAL_int32 (wasm_bool (h f g))).
Proof.
  intros Hm Hi Hj Ha Hb Hwi Hwj Hf Hg Hspec.
  set (x := Bits.b64_of_bits (Wasm_int.Int64.unsigned wi)).
  set (y := Bits.b64_of_bits (Wasm_int.Int64.unsigned wj)).
  assert (E : app_relop (Relop_f op) (VAL_float64 x) (VAL_float64 y) = h f g).
  { change (app_relop_f f64m op x y = h f g). rewrite Hspec.
    change (prim_of_binary64 x = f) in Hf. change (prim_of_binary64 y = g) in Hg. now rewrite Hf,Hg. }
  rewrite !map_app. eapply rt_trans. apply app_trans.
  exact (float_operand_reduce _ _ _ _ _ _ _ Hm Hi Ha Hwi).
  set (rel := AI_basic (BI_relop T_f64 (Relop_f op))).
  set (vx := AI_basic (BI_const_num (VAL_float64 x))).
  set (vy := AI_basic (BI_const_num (VAL_float64 y))).
  eapply rt_trans with (y:=(hs,sr,fr,[vx;vy;rel])).
  - apply app_trans_const with (lconst:=[vx]) (es:=map AI_basic (load_local_f64 j) ++ [rel])
        (es':=[vy;rel]); [reflexivity|].
    apply app_trans with (es:=map AI_basic (load_local_f64 j)) (es':=[vy]) (les:=[rel]).
    exact (float_operand_reduce _ _ _ _ _ _ _ Hm Hj Hb Hwj).
  - rewrite <- E. apply rt_step. constructor. apply rs_relop; reflexivity.
Qed.

Lemma select_i32_reduce hs s f (c : bool) yes no :
  let t := T_num T_i32 in
  run hs s f [BI_const_num (VAL_int32 (wasm_bool c)); BI_if (BT_valtype (Some t))
    [BI_const_num (VAL_int32 yes)] [BI_const_num (VAL_int32 no)]]
    (VAL_int32 (if c then yes else no)).
Proof.
  intros t. eapply rt_trans with (y:=(hs,s,f,[AI_basic (BI_block (BT_valtype (Some t))
    [BI_const_num (VAL_int32 (if c then yes else no))])])).
  - destruct c; apply rt_step; apply r_simple; [apply rs_if_true; discriminate|apply rs_if_false; reflexivity].
  - eapply rt_trans with (y:=(hs,s,f,[AI_label 1 [] [AI_basic (BI_const_num (VAL_int32 (if c then yes else no)))]])).
    + apply rt_step. eapply r_block with (vs:=[]) (t1s:=[]) (t2s:=[t]); reflexivity.
    + apply rt_step. constructor. apply rs_label_const. reflexivity.
Qed.
Lemma boxed_float_of_uint63_reduce hs sr fr m base i addr n :
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z -> base+8 <= mem_length m ->
  lookup_N (f_locs fr) i = Some (VAL_num (VAL_int32 (N_to_i32 addr))) ->
  (Z.of_N addr < Wasm_int.Int32.modulus)%Z ->
  load_i64 m addr = Some (VAL_int64 (Wasm_int.Int64.repr (Uint63.to_Z n))) ->
  exists m' s' z w,
    reduce_trans (hs,sr,fr,map AI_basic (primfloat_of_uint63_instrs glob_mem_ptr i))
      (hs,s',fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))]) /\
    store m base 0 (serialise_num (VAL_float64 z)) 8 = Some m' /\
    supdate_glob (replace_memory sr m') (f_inst fr) glob_mem_ptr
      (VAL_num (VAL_int32 (N_to_i32 (base+8)))) = Some s' /\
    smem s' (f_inst fr) = Some m' /\ load_i64 m' base = Some (VAL_int64 w) /\
    represents_primfloat (PrimFloat.of_uint63 n) w.
Proof.
  intros Hidx Hm Hg Hb Hspace Hi Ha Hn.
  set (num := Wasm_int.Int64.repr (Uint63.to_Z n)) in *.
  assert (Hr : run hs sr fr (load_local_i64 i) (VAL_int64 num)).
  { unfold load_i64 in Hn. destruct (load m addr 0 8) as [bs|] eqn:E; try discriminate.
    eapply rt_trans with (y:=(hs,sr,fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)));
      AI_basic (BI_load T_i64 None {|memarg_offset:=0; memarg_align:=2|})])).
    - apply rt_step. apply r_elimr with (es := [AI_basic (BI_local_get i)])
        (es' := [AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)))])
        (les := [AI_basic (BI_load T_i64 None {|memarg_offset:=0; memarg_align:=2|})]).
      apply r_local_get with (v:=VAL_num (VAL_int32 (N_to_i32 addr))). exact Hi.
    - assert (Hval : wasm_deserialise bs T_i64 = VAL_int64 num) by congruence.
      rewrite <- Hval. apply rt_step. eapply r_load_success; [exact Hm|].
      cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id by lia. now rewrite N2Z.id. }
  set (z := Wasm_float.float_convert_ui64 f64m num).
  pose proof (eval_cvt_code hs sr fr (load_local_i64 i) (VAL_int64 num) (VAL_float64 z)
    T_f64 CVO_convert T_i64 (Some SX_U) Hr eq_refl eq_refl eq_refl) as Hconv.
  destruct (float_box_expr _ _ _ _ _ _ _ Hidx Hm Hg Hb Hspace Hconv)
    as [m' [s' [Hw [Hu [Hrun [Hm' [w [Hl Hv]]]]]]]].
  exists m',s',z,w. rewrite <- f64_of_uint63_correct. auto 8.
Qed.
End FloatExpressions.
End FloatExpressions.
Export FloatExpressions.

From Stdlib Require Import ZArith Lia Uint63.
From Flocq Require IEEE754.PrimFloat IEEE754.Bits IEEE754.Binary.
From Wasm Require Import datatypes operations.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm_primfloats.
Module FloatFields.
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
End FloatFields.
Export FloatFields.

From Stdlib Require Import ZArith Lia.
From Flocq Require IEEE754.PrimFloat IEEE754.Bits IEEE754.Binary.

From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm_primfloats.
From Wasm Require Import datatypes operations.
Module FloatNeighbours.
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
End FloatNeighbours.
Export FloatNeighbours.

From Stdlib Require Import Reals ZArith Lia Lra.
From Flocq Require Import Core.Core.
From Flocq Require Import Core.Round_NE.
From Flocq Require IEEE754.PrimFloat IEEE754.Bits IEEE754.Binary.
From Wasm Require Import datatypes operations.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm_primfloats.
Module FloatScaling.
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

Local Notation bp := (bpow radix2).
Local Notation fmt := (generic_format radix2 (SF.fexp 53 1024)).
Local Notation rnd := (round radix2 (SF.fexp 53 1024) ZnearestE).
Local Notation sc x k := (S.B2R x * bp k)%R.
Local Instance prec64 : Prec_gt_0 53 := PrimFloat.Hprec.
Local Instance valid64 : Valid_exp (SF.fexp 53 1024) := FLT_exp_valid (-1074) 53.
Lemma generic_power64 k : -1074 <= k -> fmt (bp k).
Proof. intro B. apply generic_format_FLT_bpow; [exact prec64|exact B]. Qed.
Lemma abs_power_product x a : Rabs (x*bp a) = (Rabs x*bp a)%R.
Proof. rewrite Rabs_mult,(Rabs_pos_eq (bp a)); [reflexivity|apply bpow_ge_0]. Qed.
Lemma rounded_tiny64 r : (Rabs r < bp (-1075))%R -> rnd r = 0%R.
Proof.
  intro B. destruct (Req_dec r 0) as [->|N]; [apply round_0; typeclasses eauto|].
  apply round_N_small with (ex:=mag radix2 r).
  - destruct (mag radix2 r) as [e He]. apply He. exact N.
  - pose proof (mag_le_bpow radix2 r (-1075) N B). unfold SF.fexp. change (SF.emin 53 1024) with (-1074). lia.
Qed.
Lemma scale_tiny64 x k : S.is_finite x = true -> (Rabs (sc x k) < bp (-1075))%R ->
  shiftB x k = S.B754_zero (S.Bsign x).
Proof.
  intros F B. pose proof (@S.Bldexp_correct 53 1024 PrimFloat.Hprec PrimFloat.Hmax S.mode_NE x k) as C.
  change (S.round_mode S.mode_NE) with ZnearestE in C.
  rewrite (rounded_tiny64 _ B),Rabs_R0,Rlt_bool_true in C by apply bpow_gt_0.
  destruct C as [R [Fin Sign]]. apply S.B2R_Bsign_inj; cbn; congruence.
Qed.
Lemma scale_large64 x k : (bp 1024 <= Rabs (sc x k))%R ->
  shiftB x k = S.B754_infinity (S.Bsign x).
Proof.
  intro B. pose proof (@S.Bldexp_correct 53 1024 PrimFloat.Hprec PrimFloat.Hmax S.mode_NE x k) as C.
  change (S.round_mode S.mode_NE) with ZnearestE in C. rewrite <- round_NE_abs in C.
  rewrite Rlt_bool_false in C.
  - apply S.B2SF_inj. exact C.
  - apply round_ge_generic; try typeclasses eauto; [apply generic_power64; lia|exact B].
  - exact valid64.
Qed.

Lemma scale_same64 x y a b : S.is_finite x = true -> S.is_finite y = true -> S.Bsign x = S.Bsign y ->
  sc x a = sc y b -> shiftB x a = shiftB y b.
Proof.
  intros Fx Fy Sg E.
  pose proof (@S.Bldexp_correct 53 1024 PrimFloat.Hprec PrimFloat.Hmax S.mode_NE x a) as X.
  pose proof (@S.Bldexp_correct 53 1024 PrimFloat.Hprec PrimFloat.Hmax S.mode_NE y b) as Y.
  rewrite E,Fx,Sg in X. rewrite Fy in Y.
  match type of X with context [if ?c then _ else _] => destruct c end.
  - destruct X as [Xr [Xf Xs]],Y as [Yr [Yf Ys]]. apply S.B2R_Bsign_inj; congruence.
  - apply S.B2SF_inj. congruence.
Qed.

Lemma scaled_finite_generic s m e H a :
  -1074 <= e+a -> fmt (sc (@S.B754_finite 53 1024 s m e H) a).
Proof.
  intro E. destruct (bounded64 _ _ H) as [_ [M _]].
  apply generic_format_FLT. apply FLT_spec with (f:=Float radix2 (SF.cond_Zopp s (Z.pos m)) (e+a)).
  - cbn [S.B2R]. unfold F2R; cbn [Fnum Fexp]. rewrite bpow_plus. ring.
  - destruct s; simpl; lia.
  - exact E.
Qed.
Lemma scale_nested_exact x a b :
  S.is_finite x = true -> fmt (sc x a) -> (Rabs (sc x a) < bp 1024)%R ->
  shiftB (shiftB x a) b = shiftB x (a+b).
Proof.
  intros Fx G B. pose proof (@S.Bldexp_correct 53 1024 PrimFloat.Hprec PrimFloat.Hmax S.mode_NE x a) as C.
  rewrite round_generic in C by (exact G || typeclasses eauto). rewrite Rlt_bool_true in C by exact B.
  destruct C as [R [F Sg]]. apply scale_same64; try congruence. rewrite R,bpow_plus. ring.
Qed.
Lemma scale_stage_up x k : 1023 < k ->
  shiftB (shiftB x 1023) (k-1023) = shiftB x k.
Proof.
  intro K. destruct x as [s|s| |s m e H]; try reflexivity.
  pose (x := @S.B754_finite 53 1024 s m e H). fold x.
  destruct (bounded64 _ _ H) as [B _]. destruct (Rlt_le_dec (Rabs (sc x 1023)) (bp 1024)) as [Fit|Over].
  - rewrite scale_nested_exact; [f_equal; lia|reflexivity|apply scaled_finite_generic; lia|exact Fit].
  - rewrite (scale_large64 _ _ Over). change (S.B754_infinity (S.Bsign x) = shiftB x k).
    symmetry. apply scale_large64. rewrite abs_power_product in Over |- *.
    eapply Rle_trans; [exact Over|]. apply Rmult_le_compat_l; [apply Rabs_pos|apply bpow_le; lia].
Qed.
Lemma scale_stage_down x k : k < -1022 ->
  shiftB (shiftB x (-969)) (k+969) = shiftB x k.
Proof.
  intro K. destruct x as [s|s| |s m e H]; try reflexivity.
  pose (x := @S.B754_finite 53 1024 s m e H). fold x.
  assert (Fit : (Rabs (sc x (-969)) < bp 1024)%R).
  { rewrite abs_power_product. eapply Rle_lt_trans; [|exact (@S.abs_B2R_lt_emax 53 1024 x)].
    rewrite <- (Rmult_1_r (Rabs (S.B2R x))) at 2. apply Rmult_le_compat_l; [apply Rabs_pos|].
    change 1%R with (bp 0). apply bpow_le; lia. }
  destruct (Z_le_gt_dec (-1074) (e-969)) as [B|B].
  - rewrite scale_nested_exact; [f_equal; lia|reflexivity|apply scaled_finite_generic; lia|exact Fit].
  - assert (Small : (Rabs (sc x (-969)) <= bp (-1022))%R).
    { destruct (bounded64 _ _ H) as [_ [M _]]. unfold x; cbn [S.B2R].
      rewrite abs_power_product,F2R_cond_Zopp,abs_cond_Ropp,Rabs_pos_eq by (apply F2R_ge_0; simpl; lia).
      unfold F2R; cbn [Fnum Fexp]. rewrite Rmult_assoc,<-bpow_plus.
      apply Rle_trans with (bp 53 * bp (e+ -969))%R.
      - apply Rmult_le_compat_r; [apply bpow_ge_0|]. change (bp 53) with (IZR (2^53)). apply IZR_le; lia.
      - rewrite <- bpow_plus. apply bpow_le. lia. }
    pose proof (@S.Bldexp_correct 53 1024 PrimFloat.Hprec PrimFloat.Hmax S.mode_NE x (-969)) as C.
    assert (Rsmall : (Rabs (rnd (sc x (-969))) <= bp (-1022))%R).
    { rewrite <- round_NE_abs by exact valid64.
      apply round_le_generic; try typeclasses eauto; [apply generic_power64; lia|exact Small]. }
    rewrite Rlt_bool_true in C by (eapply Rle_lt_trans; [exact Rsmall|apply bpow_lt; lia]).
    destruct C as [Cr [Cf Cs]].
    assert (T : (bp (-1022) * bp (k+969) < bp (-1075))%R) by (rewrite <-bpow_plus; apply bpow_lt; lia).
    rewrite (scale_tiny64 (shiftB x (-969)) (k+969)); [rewrite Cs|exact Cf|].
    + symmetry. apply scale_tiny64; [reflexivity|].
      replace k with ((-969)+(k+969)) at 1 by lia. rewrite bpow_plus,<-Rmult_assoc,abs_power_product.
      eapply Rle_lt_trans; [|exact T]. apply Rmult_le_compat_r; [apply bpow_ge_0|exact Small].
    + rewrite abs_power_product,Cr. eapply Rle_lt_trans; [|exact T].
      apply Rmult_le_compat_r; [apply bpow_ge_0|exact Rsmall].
Qed.

Definition asB w := Binary.B2BSN _ _ (Bits.b64_of_bits (uint w)).
Definition scaled_word w a :=
  fpword (Bits.bits_of_b64 (Wasm_float.Float64.fmul (Bits.b64_of_bits (uint w)) (Bits.b64_of_bits (pow2bits a)))).
Lemma scale_word_spec w a :
  -1022 <= a <= 1023 -> asB (scaled_word w a) = shiftB (asB w) a.
Proof.
  intro A. pose proof (f64_scale_is_ldexp (Bits.b64_of_bits (uint w)) a A) as H.
  unfold prim_of_binary64 in H. rewrite PrimFloat.Prim2B_B2Prim in H. unfold asB at 1. unfold scaled_word,uint,fpword.
  rewrite Wasm_int.Int64.unsigned_repr.
  - unfold Bits.b64_of_bits at 1,Bits.bits_of_b64. rewrite Bits.binary_float_of_bits_of_binary_float. exact H.
  - pose proof (Bits.bits_of_binary_float_range 52 11 eq_refl eq_refl
      (Wasm_float.Float64.fmul (Bits.b64_of_bits (uint w)) (Bits.b64_of_bits (pow2bits a)))) as B.
    fold (Bits.bits_of_b64 (Wasm_float.Float64.fmul (Bits.b64_of_bits (uint w)) (Bits.b64_of_bits (pow2bits a)))) in B.
    change Wasm_int.Int64.max_unsigned with 18446744073709551615. unfold uint in B. lia.
Qed.
Definition limit64 (high:bool) := if high then 1023 else -1022.
Definition step64 (high:bool) := if high then 1023 else -969.
Definition exceeds (high:bool) k := if high then 1023 <? k else k <? -1022.
Fixpoint adjust64 (high:bool) (depth:nat) w k : i64*Z :=
  if exceeds high k then
    match depth with
    | O => (w,limit64 high)
    | Datatypes.S d => adjust64 high d (scaled_word w (step64 high)) (k-step64 high)
    end else (w,k).
Lemma adjust64_spec high d w k :
  let '(v,j) := adjust64 high d w k in
  shiftB (asB v) j = shiftB (asB w)
    (if high then Z.min k (1023+Z.of_nat d*1023) else Z.max k (-1022-Z.of_nat d*969)).
Proof.
  revert w k. induction d as [|d IH]; intros w k; unfold adjust64; fold adjust64; destruct high; unfold exceeds.
  all: match goal with |- context [(?a <? ?b)%Z] => destruct (Z.ltb_spec a b) end; cbn [limit64]; try (f_equal; lia).
  - specialize (IH (scaled_word w 1023) (k-1023)). destruct (adjust64 true d _ _) as [v j] eqn:E.
    rewrite IH,scale_word_spec by lia.
    replace (Z.min (k-1023) (1023+Z.of_nat d*1023)) with (Z.min k (1023+Z.of_nat (Datatypes.S d)*1023)-1023) by lia.
    apply scale_stage_up; lia.
  - specialize (IH (scaled_word w (-969)) (k- -969)). destruct (adjust64 false d _ _) as [v j] eqn:E.
    rewrite IH,scale_word_spec by lia.
    replace (Z.max (k- -969) (-1022-Z.of_nat d*969)) with (Z.max k (-1022-Z.of_nat (Datatypes.S d)*969)+969) by lia.
    apply scale_stage_down; lia.
Qed.
Lemma adjust64_bounds high d w k :
  let '(_,j) := adjust64 high d w k in
  if high then Z.min k 0 <= j <= 1023 else -1022 <= j <= Z.max k 0.
Proof.
  revert w k. induction d as [|d IH]; intros w k; cbn [adjust64]; destruct high; unfold exceeds;
    match goal with |- context [(?a <? ?b)%Z] => destruct (Z.ltb_spec a b) end; cbn [limit64 step64]; try lia.
  - specialize (IH (scaled_word w 1023) (k-1023)). destruct (adjust64 true d _ _); lia.
  - specialize (IH (scaled_word w (-969)) (k- -969)). destruct (adjust64 false d _ _); lia.
Qed.
Lemma scale_saturates x k : shiftB x (Z.min k 3069) = shiftB x k.
Proof.
  destruct (Z_le_gt_dec k 3069); [now rewrite Z.min_l by lia|rewrite Z.min_r by lia].
  destruct x as [s|s| |s m e H]; try reflexivity.
  pose (x := @S.B754_finite 53 1024 s m e H). fold x.
  assert (L : (bp (-1074) <= Rabs (S.B2R x))%R).
  { unfold x; cbn [S.B2R]. rewrite F2R_cond_Zopp,abs_cond_Ropp,Rabs_pos_eq by (apply F2R_ge_0; simpl; lia).
    exact (@S.bounded_ge_emin 53 1024 m e H). }
  assert (Scale : forall j, 3069 <= j -> shiftB x j = S.B754_infinity s).
  { intros j J. apply scale_large64. rewrite abs_power_product.
    apply Rle_trans with (bp (-1074)*bp j)%R.
    - rewrite <- bpow_plus. apply bpow_le; lia.
    - apply Rmult_le_compat_r; [apply bpow_ge_0|exact L]. }
  rewrite !Scale by lia. reflexivity.
Qed.

Lemma ld_result w n a v j v' j' :
  represents_primfloat a w ->
  adjust64 true 2 w (Uint63.to_Z n-2101) = (v,j) ->
  adjust64 false 2 v j = (v',j') ->
  -1022 <= j' <= 1023 /\
  prim_of_binary64 (Wasm_float.Float64.fmul (Bits.b64_of_bits (uint v')) (Bits.b64_of_bits (pow2bits j'))) =
    Corelib.Floats.PrimFloat.ldshiftexp a n.
Proof.
  intros R H L. set (k := Uint63.to_Z n-2101) in *.
  pose proof (adjust64_bounds true 2 w k) as Bh. rewrite H in Bh.
  pose proof (adjust64_bounds false 2 v j) as Bl. rewrite L in Bl.
  pose proof (Uint63.to_Z_bounded n) as B. assert (Bk : -2101 <= k) by (unfold k; lia).
  assert (Range : -1022 <= j' <= 1023) by (cbv iota in Bh,Bl; lia). split; [exact Range|].
  pose proof (adjust64_spec true 2 w k) as High. rewrite H in High.
  pose proof (adjust64_spec false 2 v j) as Low. rewrite L in Low.
  change (shiftB (asB v) j = shiftB (asB w) (Z.min k 3069)) in High.
  change (shiftB (asB v') j' = shiftB (asB v) (Z.max j (-2960))) in Low.
  rewrite Z.max_l in Low by (cbv iota in Bh; lia).
  apply PrimFloat.Prim2B_inj. rewrite f64_scale_is_ldexp by exact Range.
  rewrite PrimFloat.ldshiftexp_equiv. fold (asB v'). rewrite Low,High,scale_saturates.
  unfold represents_primfloat in R. rewrite <- R,PrimFloat.Prim2B_B2Prim. reflexivity.
Qed.
End FloatScaling.
Export FloatScaling.

From Stdlib Require Import List ZArith Lia Uint63 Relations.Relation_Operators.
From Stdlib Require Import Logic.EqdepFacts.
From Stdlib Require PString.
From CertiRocq Require Import LambdaANF.identifiers
  LambdaANF.term_util.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm_prims_spec
  CodegenWasm.LambdaANF_to_Wasm_primfloats.
From Wasm Require Import datatypes operations host opsem type_preservation properties.
From CertiRocq Require Import LambdaANF.term
  LambdaANF.eval
  CodegenWasm.LambdaANF_to_Wasm
  CodegenWasm.LambdaANF_to_Wasm_utils
  CodegenWasm.LambdaANF_to_Wasm_correct
  CodegenWasm.LambdaANF_to_Wasm_typing
  CodegenWasm.LambdaANF_to_Wasm_primints
  CodegenWasm.LambdaANF_to_Wasm_primints_correct.
From MetaRocq Require Import Common.Kernames.
From CertiRocq.CodegenWasm Require Import LambdaANF_to_Wasm_primops_correct.
Module FloatOperations.
Import ssreflect seq ListNotations.

Section Simulation.
Context `{ho : host}.
Variable cenv : ctor_env.
Variable fenv : fname_env.
Variable penv : LambdaANF.toplevel.prim_env.

Lemma float_box_preserves_inv s f m s' m' base budget z w v :
  INV fenv s f -> smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z -> min_available_memory s (f_inst f) (52+budget)%N ->
  store m base 0%N (serialise_num (VAL_float64 z)) 8 = Some m' ->
  supdate_glob (replace_memory s m') (f_inst f) glob_mem_ptr
    (VAL_num (VAL_int32 (N_to_i32 (base+8)))) = Some s' ->
  smem s' (f_inst f) = Some m' ->
  load_i64 m' base = Some (VAL_int64 w) -> represents_primfloat v w ->
  INV fenv s' f /\ min_available_memory s' (f_inst f) budget /\ s_funcs s = s_funcs s' /\
  repr_val_LambdaANF_Wasm cenv fenv penv (Vprim (existT _ AstCommon.primFloat v)) s' (f_inst f) (Val_ptr base) /\
  forall val wal, repr_val_LambdaANF_Wasm cenv fenv penv val s (f_inst f) wal ->
    repr_val_LambdaANF_Wasm cenv fenv penv val s' (f_inst f) wal.
Proof.
  intros I Hm Hg Hb M Hw Hu Hm' Hl Hv.
  destruct (box_preserves_inv cenv fenv penv s f m s' m' base budget (serialise_num (VAL_float64 z)) Logic.eq_refl
    I Hm Hg Hb M Hw Hu Hm') as [If [Ma [Fs [Bs [Al P]]]]].
  split; first exact If. split; first exact Ma. split; first exact Fs. split; last exact P.
  have Hptr := update_global_get_same _ _ _ _ _ Hu.
  eapply Rfloat_v with (gmp:=(base+8)%N) (m:=m'); eauto; lia.
Qed.
Lemma float_local_inv s f m hp i a :
  smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  local_arg cenv fenv penv s f (Vprim (existT _ AstCommon.primFloat a)) i ->
  exists addr w, lookup_N (f_locs f) i = Some (VAL_num (VAL_int32 (N_to_i32 addr))) /\
    (Z.of_N addr < Wasm_int.Int32.modulus)%Z /\
    load_i64 m addr = Some (VAL_int64 w) /\ represents_primfloat a w.
Proof.
  intros Hm Hg Hb [wal [Hi Hr]]. inversion Hr; subst.
  apply (f_equal (fun v => match v with Vprim (existT AstCommon.primFloat x) => Some x | _ => None end)) in H5.
  change (Some f0 = Some a) in H5. injection H5 as ->.
  destruct H4 as [w [Hw R]].
  exists addr,w. split; first exact Hi. split; last (split; [congruence|exact R]).
  match goal with Ha : (_ + 8 <= ?g)%N, H : sglob_val _ _ _ = Some (VAL_num (VAL_int32 (N_to_i32 ?g))) |- _ =>
    rewrite Hg in H; injection H as E; rewrite !Wasm_int.Int32.Z_mod_modulus_id in E; lia end.
Qed.
Local Notation "'FV' a" := (Vprim (existT _ AstCommon.primFloat a)) (at level 0).

Lemma float_binop_result hs s f m hp x y a b op h budget :
  INV fenv s f -> smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  min_available_memory s (f_inst f) (52+budget)%N ->
  local_arg cenv fenv penv s f (FV a) x -> local_arg cenv fenv penv s f (FV b) y ->
  (forall z t, option_map prim_of_binary64 (app_binop_f f64m op z t) =
     Some (h (prim_of_binary64 z) (prim_of_binary64 t))) ->
  expr_result cenv fenv penv hs s f (primfloat_binop glob_mem_ptr op x y) (FV (h a b)) budget.
Proof.
  intros I Hm Hg Hb M Hx Hy S.
  destruct (float_local_inv _ _ _ _ _ _ Hm Hg Hb Hx) as [ax [wx [Lx [Bx [Rx Vx]]]]].
  destruct (float_local_inv _ _ _ _ _ _ Hm Hg Hb Hy) as [ay [wy [Ly [By [Ry Vy]]]]].
  have J := I. destruct J as [_ [_ [_ [_ [_ [_ [[Hidx _] _]]]]]]].
  have Hspace := M m hp Hm Hg ltac:(lia).
  destruct (boxed_float_binop_reduce hs s f m hp x y ax ay wx wy op a b h
    ltac:(rewrite Hidx; reflexivity) Hm Hg Hb ltac:(lia) Lx Ly Bx By Rx Ry Vx Vy S)
    as [m' [sf [z [w [Hr [Hw [Hu [Hm' [Hl Hval]]]]]]]]].
  destruct (float_box_preserves_inv _ _ _ _ _ _ _ _ _ _ I Hm Hg Hb M Hw Hu Hm' Hl Hval)
    as [If [Ma [Fs [Rv P]]]]. exists sf,(Val_ptr hp). auto 8.
Qed.

Lemma float_unop_result hs s f m hp x a op h budget :
  INV fenv s f -> smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  min_available_memory s (f_inst f) (52+budget)%N ->
  local_arg cenv fenv penv s f (FV a) x ->
  (forall z, prim_of_binary64 (app_unop_f f64m op z) = h (prim_of_binary64 z)) ->
  expr_result cenv fenv penv hs s f (primfloat_unop glob_mem_ptr op x) (FV (h a)) budget.
Proof.
  intros I Hm Hg Hb M Hx S.
  destruct (float_local_inv _ _ _ _ _ _ Hm Hg Hb Hx) as [ax [wx [Lx [Bx [Rx Vx]]]]].
  have J := I. destruct J as [_ [_ [_ [_ [_ [_ [[Hidx _] _]]]]]]].
  have Hspace := M m hp Hm Hg ltac:(lia).
  destruct (boxed_float_unop_reduce hs s f m hp x ax wx op a h
    ltac:(rewrite Hidx; reflexivity) Hm Hg Hb ltac:(lia) Lx Bx Rx Vx S)
    as [m' [sf [z [w [Hr [Hw [Hu [Hm' [Hl Hval]]]]]]]]].
  destruct (float_box_preserves_inv _ _ _ _ _ _ _ _ _ _ I Hm Hg Hb M Hw Hu Hm' Hl Hval)
    as [If [Ma [Fs [Rv P]]]]. exists sf,(Val_ptr hp). auto 8.
Qed.

Lemma float_arithmetic_reduces pfs op :
  prim_funs_env_wellformed cenv penv pfs ->
  In op [PrimFloatadd;PrimFloatsub;PrimFloatmul;PrimFloatdiv;PrimFloatsqrt;PrimFloatabs;PrimFloatopp] ->
  operation_reduces cenv fenv penv pfs (WFloat op).
Proof.
  intros [_ W] Hin. apply (fixed_size_op_reduces cenv fenv penv); first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
    destruct xs as [|x [|y [|z tl]]]; try discriminate;
    injection Hemit as <-;
    repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end;
    cbn in S;
    repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end;
    cbn in S; subst v; split;
    try (intros; apply subval_or_eq_fun_not_prim; discriminate);
    first [eapply float_binop_result; [exact I|exact Hm|exact Hg|exact Hb|exact M|eassumption|eassumption|first [apply f64_add_correct|apply f64_sub_correct|apply f64_mul_correct|apply f64_div_correct]]
          |eapply float_unop_result; [exact I|exact Hm|exact Hg|exact Hb|exact M|eassumption|first [apply f64_sqrt_correct|apply f64_abs_correct|apply f64_neg_correct]]].
Qed.
Lemma float_boolean_result hs s f m hp x y a b op h budget v :
  INV fenv s f -> smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  min_available_memory s (f_inst f) (52+budget)%N ->
  local_arg cenv fenv penv s f (FV a) x -> local_arg cenv fenv penv s f (FV b) y ->
  (forall z t, app_relop_f f64m op z t = h (prim_of_binary64 z) (prim_of_binary64 t)) ->
  ctor_result cenv (if h a b then true_ord else false_ord) [] v ->
  expr_result cenv fenv penv hs s f (primfloat_boolean_comparison op x y) v budget /\
  (forall r ds fn, ~ subval_or_eq (Vfun r ds fn) v).
Proof.
  intros I Hm Hg Hb M Hx Hy S [tag [-> [Ho Har]]].
  destruct (float_local_inv _ _ _ _ _ _ Hm Hg Hb Hx) as [ax [wx [Lx [Bx [Rx Vx]]]]].
  destruct (float_local_inv _ _ _ _ _ _ Hm Hg Hb Hy) as [ay [wy [Ly [By [Ry Vy]]]]].
  have R := float_relop_expr hs s f m x y ax ay wx wy op a b h Hm Lx Ly Bx By Rx Ry Vx Vy S.
  set (test := load_local_f64 x ++ load_local_f64 y ++ [BI_relop T_f64 (Relop_f op)]) in *.
  set (branch := BI_if (BT_valtype (Some (T_num T_i32))) (unboxed_ord true_ord) (unboxed_ord false_ord)).
  set (ord := if h a b then true_ord else false_ord) in *.
  split.
  - exists s,(Val_unboxed (2*ord+1)%N). split.
    + change (reduce_trans (hs,s,f,map AI_basic (test ++ [branch]))
        (hs,s,f,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 (2*ord+1))))])).
      rewrite map_cat. eapply rt_trans. apply app_trans. exact R.
      have H := select_i32_reduce hs s f (h a b) (N_to_i32 (2*true_ord+1)) (N_to_i32 (2*false_ord+1)).
      unfold ord. destruct (h a b); exact H.
    + split; first exact I. split; first reflexivity. split.
      * intros mm k Hmem Hhp B. specialize (M _ _ Hmem Hhp B). lia.
      * split; first auto. eapply Rconstr_unboxed_v with (ord:=ord); try assumption; try lia.
        unfold ord. destruct (h a b); compute; intuition discriminate.
  - intros r ds fn Hsub. destruct (rt_then_t_or_eq _ _ _ _ Hsub) as [E|Ht]; first discriminate.
    destruct (subval_v_constr _ _ _ Ht) as [u [Hu Hin]]. inversion Hin.
Qed.

Lemma float_boolean_reduces pfs op :
  prim_funs_env_wellformed cenv penv pfs ->
  In op [PrimFloateqb;PrimFloatltb;PrimFloatleb] ->
  operation_reduces cenv fenv penv pfs (WFloat op).
Proof.
  intros [_ W] Hin. apply (fixed_size_op_reduces cenv fenv penv); first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct Hin as [<-|[<-|[<-|[]]]];
    destruct xs as [|x [|y [|z tl]]]; try discriminate; injection Hemit as <-;
    repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end;
    cbn in S;
    repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end;
    solve [eapply float_boolean_result; [exact I|exact Hm|exact Hg|exact Hb|exact M|eassumption|eassumption|
      first [apply f64_eq_correct|apply f64_lt_correct|apply f64_le_correct]|exact S]].
Qed.
Lemma float_of_uint63_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WFloat PrimFloatof_uint63).
Proof.
  intros [_ W]. apply (fixed_size_op_reduces cenv fenv penv); first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs as [|x [|y [|z tl]]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end. subst v.
  split; last (intros; apply subval_or_eq_fun_not_prim; discriminate).
  match goal with L : (local_arg cenv fenv penv) _ _ _ _ |- _ =>
    destruct (int_local_inv cenv fenv penv _ _ _ _ _ _ Hm Hg Hb L) as [addr [Hi [Ha Hn]]] end.
  have J := I. destruct J as [_ [_ [_ [_ [_ [_ [[Hidx _] _]]]]]]].
  have Space := M m hp Hm Hg ltac:(lia).
  destruct (boxed_float_of_uint63_reduce hs s f m hp x addr _ ltac:(rewrite Hidx; reflexivity)
    Hm Hg Hb ltac:(lia) Hi Ha Hn) as [m' [sf [z [w [Hr [Hw [Hu [Hm' [Hl Hval]]]]]]]]].
  destruct (float_box_preserves_inv _ _ _ _ _ _ _ _ _ _ I Hm Hg Hb M Hw Hu Hm' Hl Hval)
    as [If [Ma [Fs [Rv P]]]]. exists sf,(Val_ptr hp). auto 8.
Qed.
Definition comparison_ord a b :=
  match PrimFloat.compare a b with
  | PrimFloat.FEq => FEq_ord | PrimFloat.FLt => FLt_ord | PrimFloat.FGt => FGt_ord
  | PrimFloat.FNotComparable => FNotComparable_ord end.

Lemma float_compare_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WFloat PrimFloatcompare).
Proof.
  intros [_ W]. apply (fixed_size_op_reduces cenv fenv penv); first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs as [|x [|y [|z tl]]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end.
  match goal with L : (local_arg cenv fenv penv) _ _ (FV ?a) x, R : (local_arg cenv fenv penv) _ _ (FV ?b) y |- _ =>
    rename a into a0; rename b into b0; rename L into Hx; rename R into Hy end.
  destruct S as [tag [-> [Ho Har]]]. fold (comparison_ord a0 b0) in Ho.
  destruct (float_local_inv _ _ _ _ _ _ Hm Hg Hb Hx) as [ax [wx [Lx [Bx [Rx Vx]]]]].
  destruct (float_local_inv _ _ _ _ _ _ Hm Hg Hb Hy) as [ay [wy [Ly [By [Ry Vy]]]]].
  set (test := fun op => load_local_f64 x ++ load_local_f64 y ++ [BI_relop T_f64 (Relop_f op)]).
  have R := fun op h => float_relop_expr hs s f m x y ax ay wx wy op a0 b0 h Hm Lx Ly Bx By Rx Ry Vx Vy.
  have Rl := R ROF_lt prim_lt_tag (fun z t => proj1 (f64_compare_tests z t)).
  have Rg := R ROF_gt prim_gt_tag (fun z t => proj1 (proj2 (f64_compare_tests z t))).
  have Re := R ROF_eq prim_eq_tag (fun z t => proj2 (proj2 (f64_compare_tests z t))).
  set (choose := fun op yes no => test op ++ [BI_if (BT_valtype (Some (T_num T_i32))) yes no]).
  split.
  - exists s,(Val_unboxed (2*comparison_ord a0 b0+1)%N). split.
    + change (reduce_trans (hs,s,f,map AI_basic (choose ROF_lt (unboxed_ord FLt_ord)
        (choose ROF_gt (unboxed_ord FGt_ord) (choose ROF_eq (unboxed_ord FEq_ord) (unboxed_ord FNotComparable_ord)))))
        (hs,s,f,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 (2*comparison_ord a0 b0+1))))])).
      apply i32_if_expr with (c:=prim_lt_tag a0 b0); first exact Rl.
      unfold prim_lt_tag,prim_gt_tag,prim_eq_tag,comparison_ord in *.
      destruct (PrimFloat.compare a0 b0); cbn iota;
        try apply rt_refl; (apply i32_if_expr with (c:=true); [exact Rg|apply rt_refl]) ||
        (apply i32_if_expr with (c:=false); [exact Rg|];
         first [apply i32_if_expr with (c:=true); [exact Re|apply rt_refl]|
                apply i32_if_expr with (c:=false); [exact Re|apply rt_refl]]).
    + split; first exact I. split; first reflexivity. split.
      * intros mm k Hmem Hhp B. specialize (M _ _ Hmem Hhp B). lia.
      * split; first auto. eapply Rconstr_unboxed_v with (ord:=comparison_ord a0 b0); try assumption; try lia.
        unfold comparison_ord. destruct (PrimFloat.compare a0 b0); compute; intuition discriminate.
  - intros r ds fv Hsub. destruct (rt_then_t_or_eq _ _ _ _ Hsub) as [E|Ht]; first discriminate.
    destruct (subval_v_constr _ _ _ Ht) as [u [Hu Hin]]. inversion Hin.
Qed.
Lemma raw_word_load hs s f m x ad w :
  smem s (f_inst f) = Some m ->
  lookup_N (f_locs f) x = Some (VAL_num (VAL_int32 (N_to_i32 ad))) ->
  (Z.of_N ad < Wasm_int.Int32.modulus)%Z ->
  load_i64 m ad = Some (VAL_int64 w) ->
  reduce_trans (hs,s,f,map AI_basic (load_local_i64 x)) (hs,s,f,[AI_basic (BI_const_num (VAL_int64 w))]).
Proof.
  intros Hm Hi B Hw.
  unfold load_i64 in Hw. destruct (load m ad 0%N 8) as [bs|] eqn:E; try discriminate.
  eapply rt_trans with (y:=(hs,s,f,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 ad)));
    AI_basic (BI_load T_i64 None {|memarg_offset:=0%N; memarg_align:=2%N|})])).
  - apply rt_step. apply r_elimr with (es := [AI_basic (BI_local_get x)])
        (es' := [AI_basic (BI_const_num (VAL_int32 (N_to_i32 ad)))])
        (les := [AI_basic (BI_load T_i64 None {|memarg_offset:=0%N; memarg_align:=2%N|})]).
    apply r_local_get with (v:=VAL_num (VAL_int32 (N_to_i32 ad))). exact Hi.
  - assert (V : wasm_deserialise bs T_i64 = VAL_int64 w) by congruence.
    rewrite -V. apply rt_step. eapply r_load_success; first exact Hm.
    cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id; last lia. now rewrite N2Z.id.
Qed.
Local Notation run hs s f code v :=
  (reduce_trans (hs,s,f,map AI_basic code) (hs,s,f,[AI_basic (BI_const_num v)])).
Local Notation word z := (VAL_int64 (Wasm_int.Int64.repr z)).
Lemma raw_float_load hs s f m hp x a :
  smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z -> local_arg cenv fenv penv s f (FV a) x ->
  exists w, represents_primfloat a w /\ run hs s f (load_local_i64 x) (VAL_int64 w).
Proof.
  intros Hm Hg Hb Harg. destruct (float_local_inv _ _ _ _ _ _ Hm Hg Hb Harg)
    as [ad [w [Hi [B [Hw R]]]]]. exists w. split; first exact R. eapply raw_word_load; eassumption.
Qed.
Lemma float_fields_run hs s f x w :
  run hs s f (load_local_i64 x) (VAL_int64 w) ->
  run hs s f (f64_exponent_field x) (word (exponent64 w)) /\
  run hs s f (f64_mantissa_field x) (word (fraction64 w)).
Proof.
  intro H. split.
  - set (shift := load_local_i64 x ++ [BI_const_num (word 52)] ++ [BI_binop T_i64 (Binop_i (BOI_shr SX_U))]).
    set (q := (Wasm_int.Int64.unsigned w / 2^52)%Z).
    apply (eval_bin_code hs s f shift [BI_const_num (word f64_exp_mask)] T_i64 (Binop_i BOI_and)
      (word q) (word f64_exp_mask)); try reflexivity; try apply rt_refl.
    + apply (eval_bin_code hs s f (load_local_i64 x) [BI_const_num (word 52)] T_i64 (Binop_i (BOI_shr SX_U))
        (VAL_int64 w) (word 52)); try reflexivity; try assumption; try apply rt_refl.
      change (Some (word (Z.shiftr (Wasm_int.Int64.unsigned w) 52)) = Some (word q)).
      unfold q. rewrite Z.shiftr_div_pow2; [reflexivity|lia].
    + change (Some (word (Z.land (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr q)) (Z.ones 11))) =
        Some (word (exponent64 w))).
      rewrite Wasm_int.Int64.unsigned_repr.
      * rewrite Z.land_ones; [reflexivity|lia].
      * unfold q. pose proof (Wasm_int.Int64.unsigned_range w). change Wasm_int.Int64.modulus with (2^64)%Z in *.
        change Wasm_int.Int64.max_unsigned with 18446744073709551615%Z. lia.
  - apply (eval_bin_code hs s f (load_local_i64 x) [BI_const_num (word f64_mant_mask)] T_i64 (Binop_i BOI_and)
      (VAL_int64 w) (word f64_mant_mask)); try reflexivity; try assumption; try apply rt_refl.
    change (Some (word (Z.land (Wasm_int.Int64.unsigned w) (Z.ones 52))) = Some (word (fraction64 w))).
    rewrite Z.land_ones; [reflexivity|lia].
Qed.
Lemma word_eq_const hs s f code n k :
  (0 <= n < 2^64)%Z -> (0 <= k < 2^64)%Z ->
  run hs s f code (word n) ->
  run hs s f (code ++ [BI_const_num (word k);BI_relop T_i64 (Relop_i ROI_eq)])
    (VAL_int32 (wasm_bool (n =? k)%Z)).
Proof.
  intros Bn Bk Hr. rewrite map_cat. eapply rt_trans. apply app_trans. exact Hr.
  assert (E : app_relop (Relop_i ROI_eq) (word n) (word k) = (n =? k)%Z).
  { cbn. unfold Coqlib.proj_sumbool, Wasm_int.Int64.eq. cbn.
    rewrite !Wasm_int.Int64.Z_mod_modulus_id; try (change Wasm_int.Int64.modulus with (2^64)%Z; lia).
    destruct (Coqlib.zeq n k); [symmetry; apply Z.eqb_eq|symmetry; apply Z.eqb_neq]; assumption. }
  rewrite -E. apply rt_step. constructor. apply rs_relop; reflexivity.
Qed.

Lemma float_normfr_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WFloat PrimFloatnormfr_mantissa).
Proof.
  intros [_ W]. apply (fixed_size_op_reduces cenv fenv penv); first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs as [|x [|y [|z tl]]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end. subst v.
  split; last (intros; apply subval_or_eq_fun_not_prim; discriminate).
  match goal with L : (local_arg cenv fenv penv) _ _ (FV ?a) _ |- _ =>
    destruct (raw_float_load hs s f m hp x a Hm Hg Hb L) as [w [Rep R]] end.
  destruct (float_fields_run hs s f x w R) as [Re Rm].
  set (test := f64_exponent_field x ++ [BI_const_num (word 1022); BI_relop T_i64 (Relop_i ROI_eq)]).
  set (yes := f64_mantissa_field x ++ [BI_const_num (word f64_hidden_bit)] ++ [BI_binop T_i64 (Binop_i BOI_or)]).
  set (body := test ++ [BI_if (BT_valtype (Some (T_num T_i64))) yes [BI_const_num (word 0)]]).
  eapply (boxed_uint63_result cenv fenv penv hs s f m hp body); try eassumption.
  rewrite (normfr_mantissa_fields _ _ Rep).
  apply i64_if_expr with (c:=(exponent64 w =? 1022)%Z).
  - apply word_eq_const; [|lia|exact Re]. unfold exponent64.
    pose proof (Z.mod_pos_bound (Wasm_int.Int64.unsigned w / 2^52) 2048 ltac:(lia)). lia.
  - destruct (exponent64 w =? 1022)%Z; last apply rt_refl.
    apply (eval_bin_code hs s f (f64_mantissa_field x) [BI_const_num (word f64_hidden_bit)]
      T_i64 (Binop_i BOI_or) (word (fraction64 w)) (word f64_hidden_bit)); try reflexivity; try apply rt_refl; try assumption.
    set (a := fraction64 w). assert (Ba : (0 <= a < 2^52)%Z) by (unfold a,fraction64; apply Z.mod_pos_bound; lia).
    change (Some (word (Z.lor (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr a)) (2^52))) = Some (word (a+2^52))).
    rewrite Wasm_int.Int64.unsigned_repr; last (change Wasm_int.Int64.max_unsigned with 18446744073709551615%Z; lia).
    assert (Z.land a (2^52) = 0)%Z as N.
    { apply Z.bits_inj. intro j. rewrite Z.land_spec Z.bits_0. destruct (Z.eq_dec j 52) as [->|Hne].
      - replace a with (a mod 2^52)%Z at 1 by (apply Z.mod_small; lia).
        rewrite Z.mod_pow2_bits_high; [reflexivity|lia].
      - rewrite Z.pow2_bits_false; [apply Bool.andb_false_r|lia]. }
    rewrite (Z.add_nocarry_lxor _ _ N) (Z.lxor_lor _ _ N). reflexivity.
Qed.
Lemma word_zero_test hs s f code n :
  (0 <= n < 2^64)%Z -> run hs s f code (word n) ->
  run hs s f (code ++ [BI_testop T_i64 TO_eqz]) (VAL_int32 (wasm_bool (n =? 0)%Z)).
Proof.
  intros B R. rewrite map_cat. eapply rt_trans. apply app_trans. exact R.
  assert (E : app_testop_i i64m TO_eqz (Wasm_int.Int64.repr n) = (n =? 0)%Z).
  { cbn. unfold Coqlib.proj_sumbool,Wasm_int.Int64.eq. cbn.
    rewrite Wasm_int.Int64.Z_mod_modulus_id; last (change Wasm_int.Int64.modulus with (2^64)%Z; lia).
    destruct n; reflexivity. }
  rewrite -E. apply rt_step. constructor. apply rs_testop_i64.
Qed.
Lemma negative64_run hs s f x w :
  run hs s f (load_local_i64 x) (VAL_int64 w) ->
  run hs s f (f64_is_negative x) (VAL_int32 (wasm_bool (negative64 w))).
Proof.
  intro R. change (run hs s f (load_local_i64 x ++ [BI_const_num (word 0); BI_relop T_i64 (Relop_i (ROI_lt SX_S))])
    (VAL_int32 (wasm_bool (negative64 w)))). rewrite map_cat. eapply rt_trans. apply app_trans. exact R.
  assert (E : app_relop (Relop_i (ROI_lt SX_S)) (VAL_int64 w) (word 0) = negative64 w).
  { change ((match Coqlib.zlt (Wasm_int.Int64.signed w) 0 with left _ => true | right _ => false end) = negative64 w).
    unfold negative64,Wasm_int.Int64.signed. change Wasm_int.Int64.half_modulus with (2^63)%Z.
    change Wasm_int.Int64.modulus with (2^64)%Z.
    pose proof (Wasm_int.Int64.unsigned_range w) as B. change Wasm_int.Int64.modulus with (2^64)%Z in B.
    destruct (Coqlib.zlt _ _); destruct (Coqlib.zlt _ _); destruct (Z.leb_spec (2^63) (Wasm_int.Int64.unsigned w)); trivial; lia. }
  rewrite -E. apply rt_step. constructor. apply rs_relop; reflexivity.
Qed.
Definition class_ord cl :=
  match cl with
  | FloatClass.PNormal => PNormal_ord | FloatClass.NNormal => NNormal_ord
  | FloatClass.PSubn => PSubn_ord | FloatClass.NSubn => NSubn_ord
  | FloatClass.PInf => PInf_ord | FloatClass.NInf => NInf_ord
  | FloatClass.PZero => PZero_ord | FloatClass.NZero => NZero_ord | FloatClass.NaN => NaN_ord end.
Lemma float_classify_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WFloat PrimFloatclassify).
Proof.
  intros [_ W]. apply (fixed_size_op_reduces cenv fenv penv); first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs as [|x [|y [|z tl]]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end.
  match goal with L : (local_arg cenv fenv penv) _ _ (FV ?a) _ |- _ =>
    destruct (raw_float_load hs s f m hp x a Hm Hg Hb L) as [w [Rep R]] end.
  destruct S as [tag [-> [Ho Har]]]. rewrite (classify_fields _ _ Rep) in Ho. fold (class_ord (class_of_fields w)) in Ho.
  destruct (float_fields_run hs s f x w R) as [Re Rm].
  have Bm : (0 <= fraction64 w < 2^52)%Z by (unfold fraction64; apply Z.mod_pos_bound; lia).
  have Be : (0 <= exponent64 w < 2048)%Z by (unfold exponent64; apply Z.mod_pos_bound; lia).
  have Rmax := word_eq_const hs s f _ (exponent64 w) 2047%Z ltac:(lia) ltac:(lia) Re.
  have Rez := word_zero_test hs s f _ (exponent64 w) ltac:(lia) Re.
  have Rmz := word_zero_test hs s f _ (fraction64 w) ltac:(lia) Rm.
  have Rneg := negative64_run hs s f x w R.
  split.
  - exists s,(Val_unboxed (2*class_ord (class_of_fields w)+1)%N). split.
    + set (sel := fun code yes no => code ++ [BI_if (BT_valtype (Some (T_num T_i32))) yes no]).
      set (ifneg := fun neg pos => sel (f64_is_negative x) (unboxed_ord neg) (unboxed_ord pos)).
      set (mez := f64_mantissa_field x ++ [BI_testop T_i64 TO_eqz]).
      change (run hs s f (sel (f64_exponent_field x ++ [BI_const_num (word 2047);BI_relop T_i64 (Relop_i ROI_eq)])
        (sel mez (ifneg NInf_ord PInf_ord) (unboxed_ord NaN_ord))
        (sel (f64_exponent_field x ++ [BI_testop T_i64 TO_eqz])
          (sel mez (ifneg NZero_ord PZero_ord) (ifneg NSubn_ord PSubn_ord))
          (ifneg NNormal_ord PNormal_ord))) (VAL_int32 (N_to_i32 (2*class_ord (class_of_fields w)+1)))).
      unfold class_of_fields.
      destruct (exponent64 w =? 2047)%Z, (exponent64 w =? 0)%Z, (fraction64 w =? 0)%Z, (negative64 w);
        repeat first [apply rt_refl | apply i32_if_expr with (c:=true); [assumption|]
                     |apply i32_if_expr with (c:=false); [assumption|]].
    + split; first exact I. split; first reflexivity. split.
      * intros mm k Hmem Hhp B. specialize (M _ _ Hmem Hhp B). lia.
      * split; first auto. eapply Rconstr_unboxed_v with (ord:=class_ord (class_of_fields w)); try assumption; try lia.
        destruct (class_of_fields w); compute; intuition discriminate.
  - intros r ds fv Hsub. destruct (rt_then_t_or_eq _ _ _ _ Hsub) as [E|Ht]; first discriminate.
    destruct (subval_v_constr _ _ _ Ht) as [u [Hu Hin]]. inversion Hin.
Qed.
(** [frshiftexp] stores the raw significand and the uint63 exponent in
    separate boxes, then constructs a pair of pointers to those boxes. *)
Lemma frshiftexp_product_result hs s f m hp budget mant exp w v :
  INV fenv s f -> smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  min_available_memory s (f_inst f) (52+budget)%N ->
  represents_primfloat mant w ->
  sglob_val s (f_inst f) glob_tmp1 = Some (VAL_num (VAL_int64 w)) ->
  sglob_val s (f_inst f) glob_tmp2 = Some (VAL_num (word (Uint63.to_Z exp))) ->
  ctor_result cenv pair_ord [FV mant; Vprim (existT _ AstCommon.primInt exp)] v ->
  expr_result cenv fenv penv hs s f (make_product glob_mem_ptr glob_tmp1 glob_tmp2) v budget.
Proof.
  intros I Hm Hg Hb M R Hw He [tag [-> [Ho Ha]]].
  have Sp := M _ _ Hm Hg ltac:(lia).
  have J := I. destruct J as [_ [_ [_ [_ [_ [_ [Lin [_ [_ [_ [_ [_ [_ [Al _]]]]]]]]]]]]]].
  destruct Lin as [_ [mm [Hmm [sz [Hsz [_ Bound]]]]]]. assert (mm = m) by congruence. subst mm sz.
  have B := mem_length_upper_bound _ Bound.
  change ((max_mem_pages+1)*page_size)%N with 1966145536%N in B.
  have L : (Z.of_N hp+52 <= Z.of_N (mem_length m) < Wasm_int.Int32.modulus)%Z
    by (change Wasm_int.Int32.modulus with 4294967296%Z; lia).
  have [k Ek] := Al hp m Hm Hg ltac:(lia).
  have Ew := Wasm_int.Int64.repr_unsigned w.
  destruct (make_product_reduce cenv fenv penv glob_tmp1 glob_tmp2 hs s f m hp
    (Wasm_int.Int64.unsigned w) (Uint63.to_Z exp) ltac:(cbn; tauto) ltac:(cbn; tauto)
    I Hm Hg L ltac:(now rewrite Ew) He)
    as [sf [mf [Run [If [Mem [Ptr [W [N [Ord [P1 [P2 [F4 [F8 [Fs Len]]]]]]]]]]]]]].
  rewrite Ew in W.
  exists sf,(Val_ptr (hp+16)%N). split; first exact Run. split; first exact If. split; first exact Fs.
  split.
  - intros mm a Hmem Hptr Ba. rewrite Mem in Hmem. injection Hmem as <-.
    rewrite Ptr in Hptr. injection Hptr as E. rewrite !Wasm_int.Int32.Z_mod_modulus_id in E; lia.
  - split.
    + intros u z Hu. eapply val_relation_depends_on_mem_smaller_than_gmp_and_funcs with
        (m:=m) (m':=mf) (gmp:=hp) (gmp':=(hp+28)%N); eauto; lia.
    + eapply Rconstr_boxed_v with (v:=N_to_i32 pair_ord) (gmp:=(hp+28)%N) (m:=mf)
        (arity:=2) (ord:=pair_ord); try eassumption; try reflexivity; try lia.
      * exists (k+8)%N; lia.
      * eapply Rcons_l with (wal:=Val_ptr hp) (m:=mf) (gmp:=(hp+28)%N); try eassumption; try lia.
        -- replace (4+(hp+16))%N with (hp+20)%N by lia. exact P1.
        -- eapply Rfloat_v with (gmp:=(hp+28)%N) (m:=mf); eauto; lia.
        -- eapply Rcons_l with (wal:=Val_ptr (hp+8)%N) (m:=mf) (gmp:=(hp+28)%N); try eassumption; try lia.
           ++ replace (4+(4+(hp+16)))%N with (hp+24)%N by lia. exact P2.
           ++ eapply Rprim_v with (gmp:=(hp+28)%N) (m:=mf); eauto; try lia. exists (k+4)%N; lia.
           ++ apply Rnil_l.
Qed.
Lemma f64_rel_code hs s f ca cb a b op :
  run hs s f ca (VAL_float64 a) -> run hs s f cb (VAL_float64 b) ->
  run hs s f (ca ++ cb ++ [BI_relop T_f64 (Relop_f op)])
    (VAL_int32 (wasm_bool (app_relop_f f64m op a b))).
Proof.
  intros Ra Rb. rewrite !map_cat. eapply rt_trans. apply app_trans. exact Ra.
  set (va := AI_basic (BI_const_num (VAL_float64 a))).
  set (vb := AI_basic (BI_const_num (VAL_float64 b))).
  set (rel := AI_basic (BI_relop T_f64 (Relop_f op))).
  eapply rt_trans with (y:=(hs,s,f,[va;vb;rel])).
  - apply app_trans_const with (lconst:=[va]) (es:=map AI_basic cb ++ [rel])
        (es':=[vb;rel]); first reflexivity.
    apply app_trans with (es:=map AI_basic cb) (es':=[vb]) (les:=[rel]); exact Rb.
  - apply rt_step. constructor. apply rs_relop; reflexivity.
Qed.

Lemma neighbour_box hs s f m hp x w up budget :
  INV fenv s f -> smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  min_available_memory s (f_inst f) (52+budget)%N ->
  run hs s f (load_local_i64 x) (VAL_int64 w) ->
  run hs s f (load_local_f64 x) (VAL_float64 (Bits.b64_of_bits (Wasm_int.Int64.unsigned w))) ->
  forall result, represents_primfloat result (neighbour_word up w) ->
  expr_result cenv fenv penv hs s f ((if up then primfloat_next_up_instrs else primfloat_next_down_instrs) glob_mem_ptr x)
    (FV result) budget.
Proof.
  intros I Mem Ptr B M Ri Rf result Rep.
  set (u := Wasm_int.Int64.unsigned w) in *.
  set (fval := Bits.b64_of_bits u) in *.
  set (inf := if up then f64_pos_inf_bits else f64_neg_inf_bits).
  set (tiny := if up then f64_min_subn_bits else f64_neg_min_subn_bits).
  set (p := if up then BOI_add else BOI_sub).
  set (n := if up then BOI_sub else BOI_add).
  set (choose := fun t a b => t ++ [BI_if (BT_valtype (Some (T_num T_i64))) a b]).
  set (body := choose (f64_is_nan x) (load_local_i64 x)
    (choose (f64_bits_eq x inf) (load_local_i64 x)
    (choose (f64_is_zero x) [BI_const_num (word tiny)]
    (choose (f64_is_negative x) (f64_bits_step x n) (f64_bits_step x p))))).
  have Bu : (0 <= u < 2^64)%Z by apply Wasm_int.Int64.unsigned_range.
  have R : run hs s f body (VAL_int64 (neighbour_word up w)).
  { unfold body,neighbour_word. fold u fval inf tiny.
    apply i64_if_expr with (c:=app_relop_f f64m ROF_ne fval fval).
    - now apply f64_rel_code.
    - destruct (app_relop_f f64m ROF_ne fval fval); first exact Ri.
      apply i64_if_expr with (c:=(u =? inf)%Z).
      + apply word_eq_const; [exact Bu|by destruct up|]. now rewrite Wasm_int.Int64.repr_unsigned.
      + destruct (u =? inf)%Z; first exact Ri.
        apply i64_if_expr with (c:=app_relop_f f64m ROF_eq fval (Bits.b64_of_bits 0)).
        * apply f64_rel_code; first exact Rf. apply rt_step. constructor. apply rs_convert_success; reflexivity.
        * destruct (app_relop_f f64m ROF_eq fval (Bits.b64_of_bits 0)); first apply rt_refl.
          apply i64_if_expr with (c:=negative64 w); first now apply negative64_run.
          destruct (negative64 w),up; unfold f64_bits_step,n,p;
            eapply (eval_bin_code hs s f (load_local_i64 x) [BI_const_num (word 1)] T_i64
                _ (VAL_int64 w) (word 1)); try reflexivity; try apply rt_refl; exact Ri. }
  have J := I. destruct J as [_ [_ [_ [_ [_ [_ [[Hidx _] _]]]]]]].
  have Space := M m hp Mem Ptr ltac:(lia).
  set (z := VAL_int64 (neighbour_word up w)) in *.
  destruct (box_eight_bytes hs s f m hp body z T_i64 Logic.eq_refl Logic.eq_refl
    ltac:(rewrite Hidx; reflexivity) Mem Ptr B ltac:(lia) R)
    as [mf [sf [Hw [Hu [Hr Hm']]]]].
  destruct (box_preserves_inv cenv fenv penv s f m sf mf hp budget (serialise_num z) Logic.eq_refl
    I Mem Ptr B M Hw Hu Hm') as [If [Ma [Fs [Bs [Al P]]]]].
  exists sf,(Val_ptr hp). split; first (destruct up; exact Hr).
  split; first exact If. split; first exact Fs. split; first exact Ma. split; first exact P.
  eapply Rfloat_v with (gmp:=(hp+8)%N) (m:=mf);
    [eapply update_global_get_same; exact Hu|lia|lia|exact Al|exact Hm'|].
  exists (neighbour_word up w). split; last exact Rep.
  rewrite (store_load_i64 _ _ _ (serialise_num z) Logic.eq_refl Hw).
  f_equal. apply deserialise_serialise. reflexivity.
Qed.
Lemma float_neighbour_reduces pfs (up : bool) :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WFloat (if up then PrimFloatnext_up else PrimFloatnext_down)).
Proof.
  intros [_ W]. apply (fixed_size_op_reduces cenv fenv penv); first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct up; destruct xs as [|x [|y [|z tl]]]; try discriminate; injection Hemit as <-;
    repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end;
    cbn in S; repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end; subst v;
    split; try (intros; apply subval_or_eq_fun_not_prim; discriminate).
  all: match goal with L : (local_arg cenv fenv penv) _ _ (FV ?a) _ |- _ =>
    destruct (float_local_inv _ _ _ _ _ _ Hm Hg Hb L) as [ad [w [Hi [B [Hw R]]]]] end.
  all: first [apply (neighbour_box hs s f m hp x w true budget)|apply (neighbour_box hs s f m hp x w false budget)];
    try assumption; [eapply raw_word_load; eassumption | eapply float_operand_reduce; eassumption |
      first [exact (neighbour_word_correct true _ _ R)|exact (neighbour_word_correct false _ _ R)]].
Qed.
End Simulation.
End FloatOperations.
Export FloatOperations.

From Stdlib Require Import List ZArith Lia Uint63 Relations.Relation_Operators.
From compcert Require Floats.
From Wasm Require Import datatypes operations host opsem type_preservation properties.
From CertiRocq Require Import LambdaANF.term
  LambdaANF.eval
  LambdaANF.identifiers
  CodegenWasm.LambdaANF_to_Wasm
  CodegenWasm.LambdaANF_to_Wasm_utils
  CodegenWasm.LambdaANF_to_Wasm_correct
  CodegenWasm.LambdaANF_to_Wasm_prims_spec
  CodegenWasm.LambdaANF_to_Wasm_typing
  CodegenWasm.LambdaANF_to_Wasm_primints
  CodegenWasm.LambdaANF_to_Wasm_primfloats
  CodegenWasm.LambdaANF_to_Wasm_primints_correct
  CodegenWasm.LambdaANF_to_Wasm_primops_correct.
Module FloatExponents.
Import ssreflect seq ListNotations.
Local Notation "'FV' a" := (Vprim (existT _ AstCommon.primFloat a)) (at level 0).
Local Notation "'IV' a" := (Vprim (existT _ AstCommon.primInt a)) (at level 0).
Local Notation run hs s f code v :=
  (reduce_trans (hs,s,f,map AI_basic code) (hs,s,f,[AI_basic (BI_const_num v)])).
Local Notation word z := (VAL_int64 (fpword z)).
Local Notation get s f i w := (sglob_val s (f_inst f) i = Some (VAL_num (VAL_int64 w))).
Section Exponents.
Context `{ho : host}.
Variable cenv : ctor_env.
Variable fenv : fname_env.
Variable penv : LambdaANF.toplevel.prim_env.
Section Scratch.
Variable hs : host_state.
Variable origin : store_record.
Variable f : frame.
Variable m : meminst.
Variable hp : N.
Hypothesis B : (Z.of_N hp < Wasm_int.Int32.modulus)%Z.
Definition scratch_ok s :=
  INV fenv s f /\ smem s (f_inst f) = Some m /\
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) /\
  s_funcs origin = s_funcs s /\ values_preserved cenv fenv penv origin s f.
Definition exec s code (P : store_record -> Prop) :=
  exists t, reduce_trans (hs,s,f,map AI_basic code) (hs,t,f,[]) /\ scratch_ok t /\ P t.
Lemma seq_exec s c d (P Q : store_record -> Prop) :
  exec s c P -> (forall t, scratch_ok t -> P t -> exec t d Q) -> exec s (c++d) Q.
Proof.
  intros [t [R [O H]]] F. destruct (F t O H) as [v [Rd [Ov Hv]]].
  exists v. split; last auto. rewrite map_cat. eapply rt_trans; first (apply app_trans; exact R). exact Rd.
Qed.
Lemma if_exec s (b:bool) test yes no P :
  run hs s f test (VAL_int32 (wasm_bool b)) -> exec s (if b then yes else no) P ->
  exec s (test ++ [BI_if (BT_valtype None) yes no]) P.
Proof.
  intros Rt [t [R [O H]]]. exists t. split; last auto. rewrite map_cat.
  eapply rt_trans; first (apply app_trans; exact Rt).
  eapply rt_trans with (y:=(hs,s,f,[AI_basic (BI_block (BT_valtype None) (if b then yes else no))])).
  - destruct b; apply rt_step; apply r_simple; [apply rs_if_true; discriminate|apply rs_if_false; reflexivity].
  - eapply rt_trans with (y:=(hs,s,f,[AI_label 0 [] (map AI_basic (if b then yes else no))])).
    + apply rt_step. eapply r_block with (vs:=[]) (t1s:=[]) (t2s:=[]); reflexivity.
    + eapply rt_trans with (y:=(hs,t,f,[AI_label 0 [] []])).
      * have L := reduce_trans_label _ _ _ _ _ _ _ _ _ (LH_rec [] 0 [] (LH_base [] []) []) R.
        cbn in L. now rewrite cats0 in L.
      * apply rt_step. constructor. apply rs_label_const. reflexivity.
Qed.
Lemma set_exec s code w g :
  scratch_ok s -> List.In g [glob_tmp1;glob_tmp2;glob_tmp3;glob_tmp4] -> (g = glob_tmp1 \/ g = glob_tmp2) ->
  run hs s f code (VAL_int64 w) -> exec s (code++[BI_global_set g])
    (fun t => get t f g w /\ forall j u, j <> g -> get s f j u -> get t f j u).
Proof.
  intros [I [Mem [Ptr [Fs P]]]] G Tmp R. have W := I. do 15 (apply proj2 in W).
  have J := I. destruct J as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [ND _]]]]]]]]]]].
  destruct (scratch_write_preserves_values cenv fenv penv s f hp g (VAL_int64 w) I (W g G)
    ltac:(right; auto) ltac:(destruct Tmp as [->| ->]; discriminate) Ptr B) as [t [Hw [It [Ft Pt]]]].
  exists t. split; first (eapply expr_global_set_reduce; eassumption). split.
  - split; first (apply It; destruct Tmp as [->| ->]; discriminate). split.
    + rewrite -(update_global_preserves_memory _ _ _ _ _ Hw); exact Mem.
    + split; first (eapply update_global_get_other; [exact ND| |exact Ptr|exact Hw]; destruct Tmp as [->| ->]; discriminate).
      split; first congruence. intros u z Hu. apply Pt,P,Hu.
  - split; first exact (update_global_get_same _ _ _ _ _ Hw). intros. eapply update_global_get_other; eassumption.
Qed.
Definition set_pair ca cb := (ca++[BI_global_set glob_tmp1]) ++ (cb++[BI_global_set glob_tmp2]).
Definition temps a b t := get t f glob_tmp1 a /\ get t f glob_tmp2 b.
Lemma pair_exec s ca cb a b :
  scratch_ok s -> run hs s f ca (VAL_int64 a) ->
  (forall t, scratch_ok t -> get t f glob_tmp1 a -> run hs t f cb (VAL_int64 b)) ->
  exec s (set_pair ca cb) (temps a b).
Proof.
  intros O Ra Rb. apply (seq_exec _ _ _ _ _ (set_exec _ _ _ glob_tmp1 O ltac:(cbn; tauto) ltac:(auto) Ra)).
  intros t Ot [Ha _]. destruct (set_exec _ _ _ glob_tmp2 Ot ltac:(cbn; tauto) ltac:(auto) (Rb t Ot Ha))
    as [v [Run [Ov [Hb Pr]]]]. exists v. split; first exact Run. split; first exact Ov.
  split; last exact Hb. apply Pr; [discriminate|exact Ha].
Qed.
End Scratch.
Local Open Scope Z_scope.
Definition kc z := [BI_const_num (word z)].
Definition gc g := [BI_global_get g].
Definition ib op ca cb := ca ++ cb ++ [BI_binop T_i64 (Binop_i op)].
Definition ec ca := ib BOI_and (ib (BOI_shr SX_U) ca (kc 52)) (kc f64_exp_mask).
Lemma read_exp hs s f ca w :
  run hs s f ca (VAL_int64 w) -> run hs s f (ec ca) (word (exponent64 w)).
Proof.
  intro R. set (q := uint w / 2^52).
  apply (eval_bin_code hs s f _ _ T_i64 (Binop_i BOI_and) (word q) (word f64_exp_mask));
    try reflexivity; try apply rt_refl.
  - apply (eval_bin_code hs s f _ _ T_i64 (Binop_i (BOI_shr SX_U)) (VAL_int64 w) (word 52));
      try reflexivity; try apply rt_refl; try exact R.
    change (Some (word (Z.shiftr (uint w) 52)) = Some (word q)). unfold q. rewrite Z.shiftr_div_pow2; [reflexivity|lia].
  - change (Some (word (Z.land (uint (fpword q)) (Z.ones 11))) = Some (word (exponent64 w))).
    unfold uint,fpword. rewrite Wasm_int.Int64.unsigned_repr.
    + rewrite Z.land_ones; [reflexivity|lia].
    + unfold q,uint. have T := Wasm_int.Int64.unsigned_range w. change Wasm_int.Int64.modulus with (2^64) in T.
      change Wasm_int.Int64.max_unsigned with 18446744073709551615. lia.
Qed.
Lemma mask_run hs s f ca w k :
  0 <= k < 2^64 -> run hs s f ca (VAL_int64 w) ->
  run hs s f (ib BOI_and ca (kc k)) (word (Z.land (uint w) k)).
Proof.
  intros K R. eapply eval_bin_code; [exact R|apply rt_refl|reflexivity|].
  change (Some (word (Z.land (uint w) (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr k)))) = Some (word (Z.land (uint w) k))).
  rewrite Wasm_int.Int64.unsigned_repr; [reflexivity|change Wasm_int.Int64.max_unsigned with 18446744073709551615; lia].
Qed.
Lemma iadd_run hs s f ca cb a b :
  run hs s f ca (word a) -> run hs s f cb (word b) ->
  run hs s f (ib BOI_add ca cb) (word (a+b)).
Proof.
  intros Ra Rb. eapply eval_bin_code; [exact Ra|exact Rb|reflexivity|].
  change (Some (word (uint (fpword a)+uint (fpword b))) = Some (word (a+b))).
  do 2 f_equal. apply Wasm_int.Int64.eq_T_intval. unfold fpword,uint; cbn [Wasm_int.Int64.unsigned Wasm_int.Int64.repr Wasm_int.Int64.intval].
  rewrite !Wasm_int.Int64.Z_mod_modulus_eq. symmetry. apply Z.add_mod. discriminate.
Qed.
Lemma fraction_run hs s f ca w :
  run hs s f ca (VAL_int64 w) -> run hs s f (ib BOI_or (ib BOI_and ca (kc f64_sign_mant_mask)) (kc f64_half_exp_bits))
    (word (Z.lor (Z.land (uint w) f64_sign_mant_mask) f64_half_exp_bits)).
Proof.
  intro R. have H := mask_run hs s f ca w f64_sign_mant_mask ltac:(unfold f64_sign_mant_mask; lia) R.
  eapply eval_bin_code; [exact H|apply rt_refl|reflexivity|].
  set (v := Z.land (uint w) f64_sign_mant_mask).
  change (Some (word (Z.lor (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr v)) f64_half_exp_bits)) =
    Some (word (Z.lor v f64_half_exp_bits))).
  rewrite Wasm_int.Int64.unsigned_repr; first reflexivity.
  have B := Wasm_int.Int64.unsigned_range w. unfold v,uint.
  change Wasm_int.Int64.max_unsigned with 18446744073709551615.
  split; [apply Z.land_nonneg; right; unfold f64_sign_mant_mask; lia|].
  have L := Z.mod_pos_bound (Z.land (Wasm_int.Int64.unsigned w) f64_sign_mant_mask) (2^64) ltac:(lia).
  rewrite -Z.land_ones in L; last lia. rewrite -Z.land_assoc in L.
  change (Z.land f64_sign_mant_mask (Z.ones 64)) with f64_sign_mant_mask in L. lia.
Qed.
Local Transparent Floats.Float.to_bits Floats.Float.of_bits.
Lemma reinterpret_to_word hs s f c x :
  run hs s f c (VAL_float64 x) ->
  run hs s f (c++[BI_cvtop T_i64 CVO_reinterpret T_f64 None]) (word (Bits.bits_of_b64 x)).
Proof.
  intro R. eapply eval_cvt_code; [exact R|reflexivity|reflexivity|].
  change (Some (word (Memdata.decode_int (Memdata.encode_int 8 (Integers.Int64.unsigned (Floats.Float.to_bits x))))) =
    Some (word (Bits.bits_of_b64 x))).
  assert (Hb : 0 <= Bits.bits_of_b64 x < 2^64) by apply (Bits.bits_of_binary_float_range 52 11 eq_refl eq_refl).
  rewrite Memdata.decode_encode_int. unfold Floats.Float.to_bits.
  rewrite Integers.Int64.unsigned_repr; [rewrite Z.mod_small; [reflexivity|exact Hb]|change Integers.Int64.max_unsigned with 18446744073709551615; lia].
Qed.
Definition scale54code x := (load_local_f64 x ++ f64_const f64_two_pow_54_bits ++ [BI_binop T_f64 (Binop_f BOF_mul)])
  ++ [BI_cvtop T_i64 CVO_reinterpret T_f64 None].
Lemma scale54_run hs s f x w :
  run hs s f (load_local_f64 x) (VAL_float64 (Bits.b64_of_bits (uint w))) ->
  run hs s f (scale54code x) (VAL_int64 (scale54word w)).
Proof.
  intro R. apply reinterpret_to_word. eapply eval_bin_code with
    (vb:=VAL_float64 (Bits.b64_of_bits f64_two_pow_54_bits)); [exact R| |reflexivity|reflexivity].
  apply rt_step. constructor. apply rs_convert_success; reflexivity.
Qed.
Definition when_ test yes no := test++[BI_if (BT_valtype None) yes no].
Definition fr_final :=
  (ib BOI_add (ib BOI_add (ec (gc glob_tmp1)) (kc frshiftexp_bias)) (gc glob_tmp2) ++ [BI_global_set glob_tmp2]) ++
  (ib BOI_or (ib BOI_and (gc glob_tmp1) (kc f64_sign_mant_mask)) (kc f64_half_exp_bits) ++ [BI_global_set glob_tmp1]).
Definition fr_prefix x :=
  let e := ec (load_local_i64 x) in
  let copy := set_pair (load_local_i64 x) (kc 0) in
  when_ (e ++ [BI_const_num (word f64_exp_mask);BI_relop T_i64 (Relop_i ROI_eq)]) copy
    (when_ (ib BOI_and (load_local_i64 x) (kc f64_abs_mask) ++ [BI_testop T_i64 TO_eqz]) copy
      (when_ (e++[BI_testop T_i64 TO_eqz]) (set_pair (scale54code x) (kc (-54))) copy ++ fr_final)).
Lemma fr_prefix_run hs s f m hp x w :
  scratch_ok s f m hp s -> (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  run hs s f (load_local_i64 x) (VAL_int64 w) ->
  run hs s f (load_local_f64 x) (VAL_float64 (Bits.b64_of_bits (uint w))) ->
  exec hs s f m hp s (fr_prefix x) (temps f (fst (frexp_words w)) (fpword (snd (frexp_words w)))).
Proof.
  intros O B Ri Rf. have Re := read_exp hs s f _ _ Ri.
  have Be : 0 <= exponent64 w < 2^64 by (unfold exponent64; pose proof (Z.mod_pos_bound (uint w/2^52) 2048 ltac:(lia)); unfold uint in *; lia).
  have Ra := mask_run hs s f _ _ f64_abs_mask ltac:(unfold f64_abs_mask; lia) Ri.
  have Ba : 0 <= Z.land (uint w) f64_abs_mask < 2^64.
  { change f64_abs_mask with (Z.ones 63). rewrite Z.land_ones; last lia.
    pose proof (Z.mod_pos_bound (uint w) (2^63) ltac:(lia)); lia. }
  have Copy : exec hs s f m hp s (set_pair (load_local_i64 x) (kc 0)) (temps f w (fpword 0)).
  { apply pair_exec; try assumption. intros. apply rt_refl. }
  unfold fr_prefix,frexp_words. apply if_exec with (b:=(exponent64 w =? 2047)).
  - apply word_eq_const; [exact Be|lia|exact Re].
  - destruct (exponent64 w =? 2047); first exact Copy.
    apply if_exec with (b:=(Z.land (uint w) f64_abs_mask =? 0)); first now apply word_zero_test.
    destruct (Z.land (uint w) f64_abs_mask =? 0); first exact Copy.
    set (sub := exponent64 w =? 0). set (tword := if sub then scale54word w else w).
    set (dz := if sub then -54 else 0).
    eapply seq_exec with (P:=temps f tword (fpword dz)).
    + apply if_exec with (b:=sub); first now apply word_zero_test.
      unfold tword,dz. destruct sub; last exact Copy. apply pair_exec; try assumption.
      * now apply scale54_run.
      * intros. apply rt_refl.
    + intros t Ot [Ha Hb]. unfold fr_final.
      set (value := exponent64 tword + 1079 + dz).
      have Rc : run hs t f (ib BOI_add (ib BOI_add (ec (gc glob_tmp1)) (kc frshiftexp_bias)) (gc glob_tmp2)) (word value).
      { apply iadd_run; last (apply rt_step; now apply r_global_get'). apply iadd_run; last apply rt_refl.
        apply read_exp. apply rt_step. now apply r_global_get'. }
      eapply seq_exec. eapply set_exec with (g:=glob_tmp2); [exact B|exact Ot|cbn; tauto|auto|exact Rc].
      intros t' Ot' [He Keep]. have Ht := Keep glob_tmp1 tword ltac:(discriminate) Ha.
      have Rg : run hs t' f (gc glob_tmp1) (VAL_int64 tword) by (apply rt_step; now apply r_global_get').
      destruct (set_exec hs s f m hp B t' _ _ glob_tmp1 Ot' ltac:(cbn; tauto) ltac:(auto)
        (fraction_run hs t' f _ _ Rg)) as [t'' [Run [O' [Hv Keep']]]].
      exists t''. split; first exact Run. split; first exact O'. split; first exact Hv.
      exact (Keep' glob_tmp2 _ ltac:(discriminate) He).
Qed.
Lemma float_frshiftexp_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WFloat PrimFloatfrshiftexp).
Proof.
  intros [_ W]. apply fixed_size_op_reduces; first reflexivity.
  intros hs s f m hp xs vs v code budget I Mem Ptr B M A Emit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs as [|x [|y [|z tl]]]; try discriminate. injection Emit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end.
  match goal with H : local_arg _ _ _ _ _ (FV ?a) _ |- _ => rename a into a0; rename H into Ax end.
  destruct (PrimFloat.frshiftexp a0) as [mant exp] eqn:Pair.
  destruct (float_local_inv cenv fenv penv _ _ _ _ _ _ Mem Ptr B Ax) as [ad [w [L [Bd [Load R]]]]].
  have O : scratch_ok s f m hp s by (split; [exact I|]; split; [exact Mem|]; split; [exact Ptr|]; split; [reflexivity|intros u z H; exact H]).
  destruct (fr_prefix_run hs s f m hp x w O B (raw_word_load hs s f m x ad w Mem L Bd Load)
      (float_operand_reduce hs s f m x ad w Mem L Bd Load)) as [t [Prefix [[It [Mt [Pt [Ft Vt]]]] [Tm Te]]]].
  have [Rm Ee] := frexp_words_correct _ _ _ _ R Pair.
  have Ma : min_available_memory t (f_inst f) (52+budget)%N.
  { intros mm a Hm Hp Ba. rewrite Mt in Hm. injection Hm as <-. rewrite Pt in Hp.
    injection Hp as E. rewrite !Wasm_int.Int32.Z_mod_modulus_id in E; try lia.
    assert (a = hp) by lia. subst a. apply (M m hp Mem Ptr Ba). }
  rewrite -Ee in Te.
  destruct (frshiftexp_product_result cenv fenv penv hs t f m hp budget mant exp _ v It Mt Pt B Ma Rm Tm Te S)
    as [sf [wal [Prod [If [Fs [Ms [Pres Val]]]]]]].
  split.
  - exists sf,wal. split.
    + change (reduce_trans (hs,s,f,map AI_basic (fr_prefix x ++ make_product glob_mem_ptr glob_tmp1 glob_tmp2))
        (hs,sf,f,[AI_basic (BI_const_num (VAL_int32 (wasm_value_to_i32 wal)))])).
      rewrite map_cat. eapply rt_trans; first (apply app_trans; exact Prefix). exact Prod.
    + split; first exact If. split; first congruence. split; first exact Ms. split; last exact Val.
      intros u z H. apply Pres,Vt,H.
  - destruct S as [tag [-> _]]. intros r ds fv Hsub. destruct (rt_then_t_or_eq _ _ _ _ Hsub) as [E|Ht]; first discriminate.
    destruct (subval_v_constr _ _ _ Ht) as [u [Hu Hin]]. cbn in Hin.
    destruct Hin as [<-|[<-|[]]]; exact (subval_or_eq_fun_not_prim (Vfun r ds fv) _ ltac:(discriminate) Hu).
Qed.
Definition reinterpretF c := c++[BI_cvtop T_f64 CVO_reinterpret T_i64 None].
Lemma reinterpret_from_word hs s f c w :
  run hs s f c (VAL_int64 w) -> run hs s f (reinterpretF c) (VAL_float64 (Bits.b64_of_bits (uint w))).
Proof.
  intro R. eapply eval_cvt_code; [exact R|reflexivity|reflexivity|].
  change (Some (VAL_float64 (Floats.Float.of_bits (Integers.Int64.repr (Memdata.decode_int (Memdata.encode_int 8 (uint w)))))) =
    Some (VAL_float64 (Bits.b64_of_bits (uint w)))).
  rewrite Memdata.decode_encode_int. have B := Wasm_int.Int64.unsigned_range w.
  change (0 <= uint w < 2^64) in B. rewrite Z.mod_small; last exact B.
  unfold Floats.Float.of_bits. rewrite Integers.Int64.unsigned_repr; [reflexivity|change Integers.Int64.max_unsigned with 18446744073709551615; lia].
Qed.
Lemma isub_run hs s f ca cb a b :
  run hs s f ca (word a) -> run hs s f cb (word b) ->
  run hs s f (ib BOI_sub ca cb) (word (a-b)).
Proof.
  intros Ra Rb. eapply eval_bin_code; [exact Ra|exact Rb|reflexivity|].
  change (Some (word (uint (fpword a)-uint (fpword b))) = Some (word (a-b))).
  do 2 f_equal. apply Wasm_int.Int64.eq_T_intval. unfold fpword,uint; cbn [Wasm_int.Int64.unsigned Wasm_int.Int64.repr Wasm_int.Int64.intval].
  rewrite !Wasm_int.Int64.Z_mod_modulus_eq. symmetry. apply Zminus_mod.
Qed.
Definition ldtest (hi:bool) := if hi then ROI_gt SX_S else ROI_lt SX_S.
Lemma scale_test hs s f hi k :
  -2^63 <= k < 2^63 -> get s f glob_tmp2 (fpword k) ->
  run hs s f (gc glob_tmp2 ++ [BI_const_num (word (limit64 hi)); BI_relop T_i64 (Relop_i (ldtest hi))])
    (VAL_int32 (wasm_bool (exceeds hi k))).
Proof.
  intros B G. rewrite map_cat. eapply rt_trans. apply app_trans.
  apply rt_step. apply r_global_get'. exact G.
  assert (E : app_relop (Relop_i (ldtest hi)) (word k) (word (limit64 hi)) = exceeds hi k).
  { have K : Wasm_int.Int64.signed (fpword k) = k by (apply Wasm_int.Int64.signed_repr; exact B || (change (-9223372036854775808 <= k <= 9223372036854775807); lia)).
    destruct hi.
    - change ((match Coqlib.zlt 1023 (Wasm_int.Int64.signed (fpword k)) with left _ => true | right _ => false end) = (1023 <? k)).
      rewrite K. destruct (Coqlib.zlt 1023 k), (Z.ltb_spec 1023 k); try reflexivity; lia.
    - change ((match Coqlib.zlt (Wasm_int.Int64.signed (fpword k)) (-1022) with left _ => true | right _ => false end) = (k <? -1022)).
      rewrite K. destruct (Coqlib.zlt k (-1022)), (Z.ltb_spec k (-1022)); try reflexivity; lia. }
  rewrite -E. apply rt_step. constructor. apply rs_relop; reflexivity.
Qed.
Definition multcode ca cb := ca ++ cb ++ [BI_binop T_f64 (Binop_f BOF_mul)].
Definition scaling_code k := multcode (reinterpretF (gc glob_tmp1)) (f64_const (pow2bits k)) ++
  [BI_cvtop T_i64 CVO_reinterpret T_f64 None].
Lemma scaling_run hs s f w k :
  -1022 <= k <= 1023 -> get s f glob_tmp1 w ->
  run hs s f (scaling_code k) (VAL_int64 (scaled_word w k)).
Proof.
  intros K G. apply reinterpret_to_word. eapply eval_bin_code with
    (va:=VAL_float64 (Bits.b64_of_bits (uint w))) (vb:=VAL_float64 (Bits.b64_of_bits (pow2bits k)));
    try reflexivity.
  - apply reinterpret_from_word. apply rt_step. now apply r_global_get'.
  - have Eq : uint (fpword (pow2bits k)) = pow2bits k by
      (apply Wasm_int.Int64.unsigned_repr; unfold pow2bits; change Wasm_int.Int64.max_unsigned with 18446744073709551615; lia).
    rewrite -{2}Eq. apply (reinterpret_from_word hs s f (kc (pow2bits k))). apply rt_refl.
Qed.
Definition adjcode hi := ldshiftexp_adjust glob_tmp1 glob_tmp2 (ldtest hi) (limit64 hi)
  (pow2bits (step64 hi)) (-step64 hi).
Lemma adjust_run hs origin f m hp hi d :
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  forall s w k, scratch_ok origin f m hp s -> temps f w (fpword k) s -> -2^63 <= k < 2^63 ->
  exec hs origin f m hp s (adjcode hi d)
    (let '(r,j) := adjust64 hi d w k in temps f r (fpword j)).
Proof.
  intro B. induction d as [|d IH]; intros s w k O [G1 G2] K.
  all: unfold adjcode; cbn [ldshiftexp_adjust adjust64]; fold (adjcode hi d) || idtac.
  all: apply (if_exec hs origin f m hp s (exceeds hi k)
      (gc glob_tmp2 ++ [BI_const_num (word (limit64 hi)); BI_relop T_i64 (Relop_i (ldtest hi))]));
    first exact (scale_test hs s f hi k K G2).
  all: destruct (exceeds hi k) eqn:Test; try (exists s; split; [apply rt_refl|split; [exact O|split; assumption]]).
  - destruct (set_exec hs origin f m hp B s (kc (limit64 hi)) _ glob_tmp2 O ltac:(cbn; tauto) ltac:(auto) ltac:(apply rt_refl))
      as [t [R [Ot [Gt Keep]]]]. exists t. split; first exact R. split; first exact Ot.
    split; last exact Gt. exact (Keep glob_tmp1 _ ltac:(discriminate) G1).
  - eapply seq_exec with (P:=temps f (scaled_word w (step64 hi)) (fpword (k-step64 hi))).
    + set (c1 := scaling_code (step64 hi)).
      set (c2 := ib BOI_add (gc glob_tmp2) (kc (-step64 hi))).
      change (exec hs origin f m hp s ((c1++[BI_global_set glob_tmp1])++(c2++[BI_global_set glob_tmp2]))
        (temps f (scaled_word w (step64 hi)) (fpword (k-step64 hi)))).
      eapply seq_exec. eapply set_exec with (g:=glob_tmp1); [exact B|exact O|cbn; tauto|auto|].
      * exact (scaling_run hs s f w (step64 hi) ltac:(destruct hi; cbn; lia) G1).
      * intros t Ot [Ha Keep]. have T := Keep glob_tmp2 _ ltac:(discriminate) G2.
        have Rc : run hs t f c2 (word (k-step64 hi)).
        { apply iadd_run; last apply rt_refl. apply rt_step. now apply r_global_get'. }
        destruct (set_exec hs origin f m hp B t c2 _ glob_tmp2 Ot ltac:(cbn; tauto) ltac:(auto) Rc)
          as [v [Run [Ov [Hv Pr]]]]. exists v. split; first exact Run. split; first exact Ov.
        split; last exact Hv. exact (Pr glob_tmp1 _ ltac:(discriminate) Ha).
    + intros t Ot T. apply IH; try assumption. destruct hi; unfold exceeds,step64 in *; apply Z.ltb_lt in Test; lia.
Qed.
Definition power_code := ib BOI_shl (ib BOI_add (gc glob_tmp2) (kc f64_exp_bias)) (kc 52).
Definition ld_final := multcode (reinterpretF (gc glob_tmp1)) (reinterpretF power_code).
Lemma ld_final_run hs s f w k :
  -1022 <= k <= 1023 -> temps f w (fpword k) s ->
  run hs s f ld_final (VAL_float64 (Wasm_float.Float64.fmul (Bits.b64_of_bits (uint w)) (Bits.b64_of_bits (pow2bits k)))).
Proof.
  intros K [G1 G2]. have C : run hs s f (ib BOI_add (gc glob_tmp2) (kc f64_exp_bias)) (word (k+1023)).
  { apply iadd_run; last apply rt_refl. apply rt_step. now apply r_global_get'. }
  have R : run hs s f power_code (word (pow2bits k)).
  { eapply eval_bin_code with (va:=word (k+1023)) (vb:=word 52); [exact C|apply rt_refl|reflexivity|].
    change (Some (word (Z.shiftl (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr (k+1023))) 52)) = Some (word (pow2bits k))).
    rewrite Wasm_int.Int64.unsigned_repr; last (change Wasm_int.Int64.max_unsigned with 18446744073709551615; lia).
    rewrite Z.shiftl_mul_pow2; [reflexivity|lia]. }
  have P := reinterpret_from_word hs s f power_code _ R.
  have E : uint (fpword (pow2bits k)) = pow2bits k by
    (apply Wasm_int.Int64.unsigned_repr; unfold pow2bits; change Wasm_int.Int64.max_unsigned with 18446744073709551615; lia).
  rewrite E in P. eapply eval_bin_code with (vb:=VAL_float64 (Bits.b64_of_bits (pow2bits k)))
     (va:=VAL_float64 (Bits.b64_of_bits (uint w))); [|exact P|reflexivity|reflexivity].
  apply reinterpret_from_word. apply rt_step. now apply r_global_get'.
Qed.
Lemma float_ldshiftexp_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WFloat PrimFloatldshiftexp).
Proof.
  intros [_ W]. apply fixed_size_op_reduces; first reflexivity.
  intros hs s f m hp xs vs v code budget I Mem Ptr B M A Emit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs as [|x [|y [|z tl]]]; try discriminate. injection Emit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end. subst v.
  match goal with H : local_arg _ _ _ _ _ (FV ?a) _, J : local_arg _ _ _ _ _ (IV ?n) _ |- _ =>
    rename a into a0; rename H into Ax; rename n into n0; rename J into Ay end.
  split; last (intros; apply subval_or_eq_fun_not_prim; discriminate).
  destruct (float_local_inv cenv fenv penv _ _ _ _ _ _ Mem Ptr B Ax) as [ad [w [L [Bd [Load R]]]]].
  have O : scratch_ok s f m hp s by (split; [exact I|]; split; [exact Mem|]; split; [exact Ptr|]; split; [reflexivity|intros u z H; exact H]).
  set (init := set_pair (load_local_i64 x) (ib BOI_sub (load_local_i64 y) (kc float_shift))).
  set (k := Uint63.to_Z n0-2101).
  have Start : exec hs s f m hp s init (temps f w (fpword k)).
  { apply pair_exec; [exact B|exact O|exact (raw_word_load hs s f m x ad w Mem L Bd Load)|].
    intros t [It [Mt [Pt [Ft Vt]]]] _. apply isub_run; last apply rt_refl.
    apply (int_local_expr cenv fenv penv hs t f m hp y n0 Mt Pt B).
    destruct Ay as [wy [Ly Vy]]. exists wy. split; [exact Ly|now apply Vt]. }
  destruct (adjust64 true 2 w k) as [w1 k1] eqn:H1.
  destruct (adjust64 false 2 w1 k1) as [w2 k2] eqn:H2.
  have [Range Spec] := ld_result _ _ _ _ _ _ _ R H1 H2.
  have Bn := Uint63.to_Z_bounded n0. change Uint63.wB with (2^63) in Bn.
  have D := adjust64_bounds true 2 w k. rewrite H1 in D.
  have Prefix : exec hs s f m hp s (init ++ adjcode true 2 ++ adjcode false 2) (temps f w2 (fpword k2)).
  { eapply seq_exec; first exact Start. intros t Ot T.
    have Hi := adjust_run hs s f m hp true 2 B t w k Ot T ltac:(unfold k; lia). rewrite H1 in Hi.
    eapply seq_exec; first exact Hi. intros t' Ot' T'.
    have Lo := adjust_run hs s f m hp false 2 B t' w1 k1 Ot' T' ltac:(cbn beta iota in D; unfold k in D; lia).
    now rewrite H2 in Lo. }
  destruct Prefix as [t [Prefix [[It [Mt [Pt [Ft Vt]]]] T]]].
  have Rf := ld_final_run hs t f w2 k2 Range T.
  have Ma : min_available_memory t (f_inst f) (52+budget)%N.
  { intros mm a Hm Hp Ba. rewrite Mt in Hm. injection Hm as <-. rewrite Pt in Hp.
    injection Hp as E. rewrite !Wasm_int.Int32.Z_mod_modulus_id in E; try lia.
    assert (a = hp) by lia. subst a. apply (M m hp Mem Ptr Ba). }
  have J := It. destruct J as [_ [_ [_ [_ [_ [_ [[Hidx _] _]]]]]]].
  have Sp := Ma _ _ Mt Pt ltac:(lia).
  destruct (float_box_expr hs t f m hp ld_final _ ltac:(rewrite Hidx; reflexivity) Mt Pt B ltac:(lia) Rf)
    as [mf [sf [Hw [Hu [Box [Mf [v [Loadv Rep]]]]]]]]. rewrite Spec in Rep.
  destruct (float_box_preserves_inv cenv fenv penv t f m sf mf hp budget _ v _ It Mt Pt B Ma Hw Hu Mf Loadv Rep)
    as [If [Ms [Fs [V P]]]].
  exists sf,(Val_ptr hp). split.
  - set (endcode := box_result glob_mem_ptr T_f64 ld_final).
    change (reduce_trans (hs,s,f,map AI_basic ((init ++ adjcode true 2 ++ adjcode false 2) ++ endcode))
      (hs,sf,f,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 hp)))])).
    rewrite map_cat. eapply rt_trans; first (apply app_trans; exact Prefix). exact Box.
  - split; first exact If. split; first congruence. split; first exact Ms. split; last exact V.
    intros u z H. apply P,Vt,H.
Qed.

Theorem float_operation_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  forall op, operation_reduces cenv fenv penv pfs (WFloat op).
Proof.
  intros W op. destruct op; first
    [solve [apply float_arithmetic_reduces; [exact W|cbn; tauto]]
    |solve [apply float_boolean_reduces; [exact W|cbn; tauto]]
    |apply (float_neighbour_reduces cenv fenv penv pfs true W)
    |apply (float_neighbour_reduces cenv fenv penv pfs false W)
    |eauto using float_ldshiftexp_reduces,float_frshiftexp_reduces,float_of_uint63_reduces,
        float_normfr_reduces,float_compare_reduces,float_classify_reduces].
Qed.
End Exponents.
End FloatExponents.
Export FloatExponents.
