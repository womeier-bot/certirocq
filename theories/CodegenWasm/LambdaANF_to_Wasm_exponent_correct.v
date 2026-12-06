From Stdlib Require Import List ZArith Lia Uint63 Relations.Relation_Operators.
From compcert Require Floats.
From Wasm Require Import datatypes operations host opsem type_preservation properties.
From CertiRocq Require Import LambdaANF.term LambdaANF.eval LambdaANF.identifiers
  CodegenWasm.LambdaANF_to_Wasm CodegenWasm.LambdaANF_to_Wasm_utils
  CodegenWasm.LambdaANF_to_Wasm_correct CodegenWasm.LambdaANF_to_Wasm_prims_spec
  CodegenWasm.LambdaANF_to_Wasm_typing
  CodegenWasm.LambdaANF_to_Wasm_primints CodegenWasm.LambdaANF_to_Wasm_primfloats
  CodegenWasm.LambdaANF_to_Wasm_primints_correct CodegenWasm.LambdaANF_to_Wasm_primstrings_correct
  CodegenWasm.LambdaANF_to_Wasm_primfloats_correct CodegenWasm.LambdaANF_to_Wasm_float_expr
  CodegenWasm.LambdaANF_to_Wasm_float_fields CodegenWasm.LambdaANF_to_Wasm_float_scale
  CodegenWasm.LambdaANF_to_Wasm_primops_correct.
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
  destruct (string_allocator_write cenv fenv penv s f hp g (VAL_int64 w) I (W g G)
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
