From Stdlib Require Import List ZArith Lia Uint63 Relations.Relation_Operators.
From Stdlib Require PString.
From Wasm Require Import datatypes operations host opsem type_preservation properties.
From CertiRocq Require Import LambdaANF.term LambdaANF.eval LambdaANF.identifiers
  CodegenWasm.LambdaANF_to_Wasm CodegenWasm.LambdaANF_to_Wasm_utils
  CodegenWasm.LambdaANF_to_Wasm_correct CodegenWasm.LambdaANF_to_Wasm_prims_spec
  CodegenWasm.LambdaANF_to_Wasm_primints CodegenWasm.LambdaANF_to_Wasm_primints_correct
  CodegenWasm.LambdaANF_to_Wasm_primops_correct CodegenWasm.LambdaANF_to_Wasm_primstrings_correct
  CodegenWasm.LambdaANF_to_Wasm_float_expr CodegenWasm.LambdaANF_to_Wasm_stringops_correct.
Import ssreflect seq ListNotations.
Local Open Scope N_scope.
Local Notation word z := (VAL_int64 (Wasm_int.Int64.repr z)).
Local Notation run hs s f code v :=
  (reduce_trans (hs,s,f,map AI_basic code) (hs,s,f,[AI_basic (BI_const_num v)])).
Local Notation "'SV' a" := (Vprim (existT _ AstCommon.primString a)) (at level 0).
Section Compare.
Context `{ho : host}.
Variable cenv : ctor_env.
Variable fenv : fname_env.
Variable penv : LambdaANF.toplevel.prim_env.
Local Notation arg := (local_arg cenv fenv penv).
Definition eq64 := BI_relop T_i64 (Relop_i ROI_eq).
Definition ne64 := BI_relop T_i64 (Relop_i ROI_ne).
Definition lt64 := BI_relop T_i64 (Relop_i (ROI_lt SX_U)).
Definition global64 g := [BI_global_get g].
Definition at_end := global64 glob_tmp3 ++ global64 glob_tmp1 ++ [eq64].
Definition read_ch x := PrimStrings.read_byte glob_tmp3 x.
Definition different x y := read_ch x ++ read_ch y ++ [ne64].
Definition advance := (global64 glob_tmp3 ++ [BI_const_num (word 1)] ++ [BI_binop T_i64 (Binop_i BOI_add)]) ++ [BI_global_set glob_tmp3].
Definition loop_body x y := at_end ++ [BI_br_if 1] ++ different x y ++ [BI_br_if 1] ++ advance ++ [BI_br 0].
Definition loop_code x y := BI_loop (BT_valtype None) (loop_body x y).
Definition compare_loop x y := BI_block (BT_valtype None) [loop_code x y].

Lemma eq_ne_expr hs s f ca cb a b :
  (0 <= a < 2^64)%Z -> (0 <= b < 2^64)%Z ->
  run hs s f ca (word a) -> run hs s f cb (word b) ->
  forall flag : bool, run hs s f (ca ++ cb ++ [if flag then eq64 else ne64])
    (VAL_int32 (wasm_bool (if flag then (a =? b)%Z else negb (a =? b)%Z))).
Proof.
  intros Ba Bb Ra Rb flag. rewrite !map_cat. eapply rt_trans. apply app_trans. exact Ra.
  set (rel := AI_basic (if flag then eq64 else ne64)).
  set (va := AI_basic (BI_const_num (word a))). set (vb := AI_basic (BI_const_num (word b))).
  eapply rt_trans with (y:=(hs,s,f,[va;vb;rel])).
  - apply app_trans_const with (lconst:=[va]) (es:=map AI_basic cb ++ [rel]) (es':=[vb;rel]); first reflexivity.
    apply app_trans with (es:=map AI_basic cb) (es':=[vb]) (les:=[rel]). exact Rb.
  - assert (E : app_relop (Relop_i ROI_eq) (word a) (word b) = (a =? b)%Z).
    { cbn. unfold Coqlib.proj_sumbool,Wasm_int.Int64.eq. cbn. rewrite !Wasm_int.Int64.Z_mod_modulus_id;
        try (change Wasm_int.Int64.modulus with (2^64)%Z; lia).
      destruct (Coqlib.zeq a b); [symmetry; apply Z.eqb_eq|symmetry; apply Z.eqb_neq]; assumption. }
    rewrite -E. destruct flag; apply rt_step; apply r_simple; apply rs_relop; reflexivity.
Qed.

Lemma read_ch_expr hs s f m hp x str i :
  smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  sglob_val s (f_inst f) glob_tmp3 = Some (VAL_num (word (Uint63.to_Z i))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z -> hp <= mem_length m ->
  arg s f (SV str) x -> (Uint63.to_Z i < Uint63.to_Z (PrimString.length str))%Z ->
  run hs s f (read_ch x) (word (Uint63.to_Z (PrimString.get str i))).
Proof.
  intros Hm Hg Hit Hb Hspace Ax Bi. destruct (string_local_inv cenv fenv penv _ _ _ _ _ _ Hm Hg Hb Ax)
    as [ad [Hx [Ba Sx]]]. have Bj := Uint63.to_Z_bounded i. have Bound := proj1 Sx.
  set (n := Uint63.to_Z i) in *. set (rd := BI_load T_i64 (Some (Tp_i8,SX_U)) {|memarg_offset:=0; memarg_align:=0|}).
  set (off := data_code x ++ (global64 glob_tmp3 ++ [narrow]) ++ [BI_binop T_i32 (Binop_i BOI_add)]).
  change (run hs s f (off ++ [rd]) (word (Uint63.to_Z (PrimString.get str i)))).
  rewrite map_cat. eapply rt_trans with (y:=(hs,s,f,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 (ad+8+Z.to_N n))));AI_basic rd])).
  - apply app_trans with (es:=map AI_basic off) (es':=[AI_basic (BI_const_num (VAL_int32 (N_to_i32 (ad+8+Z.to_N n))))]) (les:=[AI_basic rd]).
    apply (add_i32_expr _ _ _ _ _ (ad+8) (Z.to_N n)); try lia.
    + exact (string_data_expr hs s f m hp x str ad Hm Hx Ba Sx).
    + unfold N_to_i32. rewrite Z2N.id; last lia. apply wrap_expr.
      * change Uint63.wB with (2^63)%Z in Bj; lia.
      * apply rt_step. now apply r_global_get'.
  - apply rt_step. exact (related_string_load8 _ _ _ _ _ _ _ _ Sx Hm Hspace Hb Bi).
Qed.

Lemma under_label hs s s' f arity cont es es' :
  reduce_trans (hs,s,f,es) (hs,s',f,es') ->
  reduce_trans (hs,s,f,[AI_label arity cont es]) (hs,s',f,[AI_label arity cont es']).
Proof.
  intro H. have R := reduce_trans_label _ _ _ _ _ _ _ _ _ (LH_rec [] arity cont (LH_base [] []) []) H.
  cbn in R. by rewrite !cats0 in R.
Qed.
Lemma br_if_expr hs s f test i b :
  run hs s f test (VAL_int32 (wasm_bool b)) ->
  reduce_trans (hs,s,f,map AI_basic (test ++ [BI_br_if i])) (hs,s,f,if b then [AI_basic (BI_br i)] else []).
Proof.
  intro H. rewrite map_cat. eapply rt_trans. apply app_trans. exact H.
  destruct b; apply rt_step; apply r_simple; [apply rs_br_if_true; discriminate|apply rs_br_if_false; reflexivity].
Qed.
Definition scan_state (origin s : store_record) fr m hp (limit index : Z) :=
  INV fenv s fr /\ values_preserved cenv fenv penv origin s fr /\ s_funcs origin = s_funcs s /\
  smem s (f_inst fr) = Some m /\
  sglob_val s (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) /\
  sglob_val s (f_inst fr) glob_tmp1 = Some (VAL_num (word limit)) /\
  sglob_val s (f_inst fr) glob_tmp3 = Some (VAL_num (word index)).
Lemma scan_increment hs origin s fr m hp lim i :
  scan_state origin s fr m hp lim i ->
  (0 <= i < 2^63)%Z -> (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  exists s', reduce_trans (hs,s,fr,map AI_basic advance) (hs,s',fr,[]) /\
    scan_state origin s' fr m hp lim (i+1).
Proof.
  intros [I [P [Fs [Hm [Hg [Hlim Hidx]]]]]] Bi Hb.
  have J := I. do 15 (apply proj2 in J).
  destruct (string_allocator_write cenv fenv penv s fr hp glob_tmp3 (word (i+1)) I
    (J glob_tmp3 ltac:(cbn; tauto)) ltac:(right; split; [cbn; tauto|reflexivity]) ltac:(discriminate) Hg Hb)
    as [sf [Hw [If [Fs' P']]]]. specialize (If ltac:(discriminate)).
  exists sf. split.
  - unfold advance. eapply expr_global_set_reduce; last exact Hw.
    eapply (proj1 (addsub_i64_expr hs s fr (global64 glob_tmp3) [BI_const_num (word 1)] i 1
      ltac:(lia) ltac:(lia) ltac:(apply rt_step; now apply r_global_get') ltac:(apply rt_refl))).
  - have J' := I. destruct J' as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [ND _]]]]]]]]]]].
    split; first exact If. split; first (intros u w Hu; apply P',P; exact Hu). split; first congruence.
    split; first (rewrite -(update_global_preserves_memory _ _ _ _ _ Hw); exact Hm).
    split; first (exact (update_global_get_other glob_mem_ptr glob_tmp3 _ _ _ _ _ ND ltac:(discriminate) Hg Hw)).
    split; first (exact (update_global_get_other glob_tmp1 glob_tmp3 _ _ _ _ _ ND ltac:(discriminate) Hlim Hw)).
    exact (update_global_get_same _ _ _ _ _ Hw).
Qed.
Lemma scan_tests hs origin s fr m hp x y a b lim i :
  scan_state origin s fr m hp lim i ->
  arg origin fr (SV a) x -> arg origin fr (SV b) y ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z -> hp <= mem_length m ->
  lim = Z.min (Uint63.to_Z (PrimString.length a)) (Uint63.to_Z (PrimString.length b)) ->
  (0 <= i <= lim)%Z ->
  run hs s fr at_end (VAL_int32 (wasm_bool (i =? lim)%Z)) /\
  ((i < lim)%Z -> run hs s fr (different x y)
    (VAL_int32 (wasm_bool (negb ((Uint63.to_Z (PrimString.get a (Uint63.of_Z i))) =?
      (Uint63.to_Z (PrimString.get b (Uint63.of_Z i))))%Z)))).
Proof.
  intros [I [P [Fs [Hm [Hg [Hlim Hidx]]]]]] [wx [Lx Vx]] [wy [Ly Vy]] Hb Hroom -> Bi.
  have Ba := Uint63.to_Z_bounded (PrimString.length a). have Bb := Uint63.to_Z_bounded (PrimString.length b).
  change Uint63.wB with (2^63)%Z in Ba,Bb. split.
  - exact (eq_ne_expr hs s fr (global64 glob_tmp3) (global64 glob_tmp1) i (Z.min (Uint63.to_Z (PrimString.length a)) (Uint63.to_Z (PrimString.length b)))
      ltac:(lia) ltac:(lia) ltac:(apply rt_step; now apply r_global_get') ltac:(apply rt_step; now apply r_global_get') true).
  - intro B. assert (E : Uint63.to_Z (Uint63.of_Z i) = i).
    { rewrite Uint63.of_Z_spec Z.mod_small; [reflexivity|change Uint63.wB with (2^63)%Z; lia]. }
    have Rx := read_ch_expr hs s fr m hp x a (Uint63.of_Z i) Hm Hg ltac:(now rewrite E) Hb Hroom
      ltac:(exists wx; auto) ltac:(rewrite E; lia).
    have Ry := read_ch_expr hs s fr m hp y b (Uint63.of_Z i) Hm Hg ltac:(now rewrite E) Hb Hroom
      ltac:(exists wy; auto) ltac:(rewrite E; lia).
    exact (eq_ne_expr hs s fr _ _ (Uint63.to_Z (PrimString.get a (Uint63.of_Z i))) (Uint63.to_Z (PrimString.get b (Uint63.of_Z i)))
      ltac:(pose proof (valid_char_bound _ (PString.get_char63_valid a (Uint63.of_Z i))); lia)
      ltac:(pose proof (valid_char_bound _ (PString.get_char63_valid b (Uint63.of_Z i))); lia)
      Rx Ry false).
Qed.
Definition scan_cfg (hs : host_state) (s : store_record) (fr : frame) x y :=
  (hs,s,fr,[AI_label 0 [] [AI_basic (loop_code x y)]]).
Lemma loop_enter hs s fr x y :
  reduce_trans (scan_cfg hs s fr x y)
    (hs,s,fr,[AI_label 0 [] [AI_label 0 [AI_basic (loop_code x y)] (map AI_basic (loop_body x y))]]).
Proof.
  apply under_label. apply rt_step. eapply r_loop with (vs:=[]) (t1s:=[]) (t2s:=[]); reflexivity.
Qed.
Lemma scan_exit hs s fr x y rest :
  reduce_trans (hs,s,fr,[AI_label 0 [] [AI_label 0 [AI_basic (loop_code x y)] (AI_basic (BI_br 1)::rest)]])
    (hs,s,fr,[]).
Proof.
  apply rt_step. apply r_simple. apply rs_br with (i:=1%nat) (vs:=[])
    (lh:=LH_rec [] 0 [AI_basic (loop_code x y)] (LH_base [] rest) []); reflexivity.
Qed.
Lemma scan_continue hs s fr x y :
  reduce_trans (hs,s,fr,[AI_label 0 [] [AI_label 0 [AI_basic (loop_code x y)] [AI_basic (BI_br 0)]]])
    (scan_cfg hs s fr x y).
Proof.
  apply under_label. apply rt_step. apply r_simple. apply rs_br with (i:=0%nat) (vs:=[]) (lh:=LH_base [] []); reflexivity.
Qed.
Definition scan_rest x y := (different x y ++ [BI_br_if 1]) ++ advance ++ [BI_br 0].
Lemma scan_head hs s fr x y b :
  run hs s fr at_end (VAL_int32 (wasm_bool b)) ->
  reduce_trans (scan_cfg hs s fr x y)
    (hs,s,fr,[AI_label 0 [] [AI_label 0 [AI_basic (loop_code x y)]
      ((if b then [AI_basic (BI_br 1)] else []) ++ map AI_basic (scan_rest x y))]]).
Proof.
  intro H. eapply rt_trans; first exact (loop_enter hs s fr x y).
  apply under_label. apply under_label.
  change (reduce_trans (hs,s,fr,map AI_basic ((at_end ++ [BI_br_if 1]) ++ scan_rest x y))
    (hs,s,fr,(if b then [AI_basic (BI_br 1)] else []) ++ map AI_basic (scan_rest x y))).
  rewrite map_cat. apply app_trans. exact (br_if_expr hs s fr at_end 1 b H).
Qed.
Lemma scan_data hs s fr x y b :
  run hs s fr (different x y) (VAL_int32 (wasm_bool b)) ->
  reduce_trans (hs,s,fr,[AI_label 0 [] [AI_label 0 [AI_basic (loop_code x y)] (map AI_basic (scan_rest x y))]])
    (hs,s,fr,[AI_label 0 [] [AI_label 0 [AI_basic (loop_code x y)]
      ((if b then [AI_basic (BI_br 1)] else []) ++ map AI_basic (advance ++ [BI_br 0]))]]).
Proof.
  intro H. apply under_label. apply under_label. unfold scan_rest.
  rewrite (map_cat AI_basic (different x y ++ [BI_br_if 1]) _).
  apply app_trans. exact (br_if_expr hs s fr (different x y) 1 b H).
Qed.
Lemma scan_forward hs s sf fr x y :
  reduce_trans (hs,s,fr,map AI_basic advance) (hs,sf,fr,[]) ->
  reduce_trans (hs,s,fr,[AI_label 0 [] [AI_label 0 [AI_basic (loop_code x y)] (map AI_basic (advance ++ [BI_br 0]))]])
    (scan_cfg hs sf fr x y).
Proof.
  intro H. eapply rt_trans; last exact (scan_continue hs sf fr x y).
  apply under_label. apply under_label. rewrite map_cat.
  apply app_trans with (es:=map AI_basic advance) (es':=[]) (les:=[AI_basic (BI_br 0)]). exact H.
Qed.

Lemma scan_to hs origin fr m hp x y a b lim stop fuel :
  arg origin fr (SV a) x -> arg origin fr (SV b) y ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z -> hp <= mem_length m ->
  lim = Z.min (Uint63.to_Z (PrimString.length a)) (Uint63.to_Z (PrimString.length b)) ->
  (0 <= stop <= lim)%Z ->
  (forall j, (0 <= j < stop)%Z -> PrimString.get a (Uint63.of_Z j) = PrimString.get b (Uint63.of_Z j)) ->
  (stop = lim \/ PrimString.get a (Uint63.of_Z stop) <> PrimString.get b (Uint63.of_Z stop)) ->
  forall s i, i = (stop - Z.of_nat fuel)%Z -> (0 <= i)%Z -> scan_state origin s fr m hp lim i ->
  exists sf, reduce_trans (scan_cfg hs s fr x y) (hs,sf,fr,[]) /\ scan_state origin sf fr m hp lim stop.
Proof.
  intros Ax Ay Hb Hroom Elim Bstop Hprefix Hhalt. induction fuel as [|k IH]; intros s i Ei Bi St.
  - assert (i = stop) as E by lia. clear Ei. subst i.
    destruct (scan_tests hs origin s fr m hp x y a b lim stop St Ax Ay Hb Hroom Elim ltac:(lia)) as [He Hd].
    exists s. split; last exact St. destruct (Z.eq_dec stop lim) as [->|Hne].
    + rewrite Z.eqb_refl in He. eapply rt_trans; first exact (scan_head hs s fr x y true He). apply scan_exit.
    + rewrite (proj2 (Z.eqb_neq _ _) Hne) in He. specialize (Hd ltac:(lia)).
      destruct Hhalt as [E|D]; first contradiction.
      assert (B : Uint63.to_Z (PrimString.get a (Uint63.of_Z stop)) <> Uint63.to_Z (PrimString.get b (Uint63.of_Z stop))).
      { intro E. apply D,Uint63.to_Z_inj,E. }
      rewrite (proj2 (Z.eqb_neq _ _) B) in Hd.
      eapply rt_trans; first exact (scan_head hs s fr x y false He).
      eapply rt_trans; first exact (scan_data hs s fr x y true Hd). apply scan_exit.
  - destruct (scan_tests hs origin s fr m hp x y a b lim i St Ax Ay Hb Hroom Elim ltac:(lia)) as [He Hd].
    rewrite (proj2 (Z.eqb_neq i lim) ltac:(lia)) in He. specialize (Hd ltac:(lia)).
    rewrite (Hprefix i ltac:(lia)) Z.eqb_refl in Hd.
    have B := Uint63.to_Z_bounded (PrimString.length a). change Uint63.wB with (2^63)%Z in B.
    destruct (scan_increment hs origin s fr m hp lim i St ltac:(lia) Hb) as [su [Hinc Su]].
    destruct (IH su (i+1)%Z ltac:(lia) ltac:(lia) Su) as [sf [Hr Sf]]. exists sf. split; last exact Sf.
    eapply rt_trans; first exact (scan_head hs s fr x y false He).
    eapply rt_trans; first exact (scan_data hs s fr x y false Hd).
    eapply rt_trans; first exact (scan_forward hs s su fr x y Hinc). exact Hr.
Qed.
Definition cmp_ord (c:comparison) : N := match c with Eq => 0 | Lt => 1 | Gt => 2 end.
Lemma cmp_result_expr hs s fr ca cb a b :
  (0 <= a < 2^64)%Z -> (0 <= b < 2^64)%Z ->
  run hs s fr ca (word a) -> run hs s fr cb (word b) ->
  run hs s fr (PrimStrings.cmp_result ca cb) (VAL_int32 (N_to_i32 (2*cmp_ord (Z.compare a b)+1))).
Proof.
  intros Ba Bb Ra Rb.
  set (test := fun op => ca ++ cb ++ [BI_relop T_i64 (Relop_i op)]).
  set (const := fun z => [BI_const_num (VAL_int32 (N_to_i32 z))]).
  set (choose := fun op yes no => test op ++ [BI_if (BT_valtype (Some (T_num T_i32))) yes no]).
  change (run hs s fr (ca ++ cb ++ [BI_relop T_i64 (Relop_i ROI_eq);
    BI_if (BT_valtype (Some (T_num T_i32))) (const 1) (ca ++ cb ++ [BI_relop T_i64 (Relop_i (ROI_lt SX_U));
    BI_if (BT_valtype (Some (T_num T_i32))) (const 3) (const 5)])]) (VAL_int32 (N_to_i32 (2*cmp_ord (Z.compare a b)+1)))).
  replace (ca ++ cb ++ _) with (choose ROI_eq (const 1) (choose (ROI_lt SX_U) (const 3) (const 5)))
    by (unfold choose,test; rewrite -!catA; reflexivity).
  apply i32_if_expr with (c:=(a =? b)%Z); first exact (eq_ne_expr hs s fr ca cb a b Ba Bb Ra Rb true).
  destruct (Z.eqb_spec a b) as [->|Hne]; [rewrite Z.compare_refl; apply rt_refl|].
  apply i32_if_expr with (c:=(a <? b)%Z); first now apply unsigned_lt_expr.
  destruct (Z.ltb_spec a b); [rewrite (proj2 (Z.compare_lt_iff a b) ltac:(lia))|rewrite (proj2 (Z.compare_gt_iff a b) ltac:(lia))]; apply rt_refl.
Qed.

Lemma comparison_index a b :
  let la := Uint63.to_Z (PrimString.length a) in let lb := Uint63.to_Z (PrimString.length b) in
  let lim := Z.min la lb in
  exists i, (0 <= i <= lim)%Z /\
    (forall j, (0 <= j < i)%Z -> PrimString.get a (Uint63.of_Z j) = PrimString.get b (Uint63.of_Z j)) /\
    (i = lim \/ PrimString.get a (Uint63.of_Z i) <> PrimString.get b (Uint63.of_Z i)) /\
    PrimString.compare a b = (if Z.eqb i lim then Z.compare la lb else
      Z.compare (Uint63.to_Z (PrimString.get a (Uint63.of_Z i))) (Uint63.to_Z (PrimString.get b (Uint63.of_Z i)))).
Proof.
  intros la lb lim. destruct (proj1 (PString.compare_spec a b _) Logic.eq_refl) as [i [Ba [Bb [Hprefix Hc]]]].
  have Bi := Uint63.to_Z_bounded i. exists (Uint63.to_Z i). split; [unfold lim,la,lb; lia|]. split.
  - intros j Bj. apply Hprefix. rewrite Uint63.of_Z_spec Z.mod_small; lia.
  - rewrite Uint63.of_to_Z. destruct (i =? PrimString.length a)%uint63 eqn:Ea;
      destruct (i =? PrimString.length b)%uint63 eqn:Eb;
      first [apply (proj1 (Uint63.eqb_spec _ _)) in Ea|apply (proj1 (Uint63.eqb_false_spec _ _)) in Ea];
      first [apply (proj1 (Uint63.eqb_spec _ _)) in Eb|apply (proj1 (Uint63.eqb_false_spec _ _)) in Eb].
    + rewrite (proj2 (Z.eqb_eq (Uint63.to_Z i) lim) ltac:(unfold lim,la,lb; lia)). split; [left; unfold lim,la,lb; lia|].
      rewrite Hc. symmetry. apply Z.compare_eq_iff. unfold la,lb. congruence.
    + assert (B : Uint63.to_Z i <> lb) by (intro H; apply Eb,Uint63.to_Z_inj,H).
      rewrite (proj2 (Z.eqb_eq (Uint63.to_Z i) lim) ltac:(unfold lim,la,lb in *; lia)).
      split; [left; unfold lim,la,lb; lia|]. rewrite Hc. symmetry. apply Z.compare_lt_iff. unfold la,lb in *. lia.
    + assert (B : Uint63.to_Z i <> la) by (intro H; apply Ea,Uint63.to_Z_inj,H).
      rewrite (proj2 (Z.eqb_eq (Uint63.to_Z i) lim) ltac:(unfold lim,la,lb in *; lia)).
      split; [left; unfold lim,la,lb; lia|]. rewrite Hc. symmetry. apply Z.compare_gt_iff. unfold la,lb in *. lia.
    + assert (A : Uint63.to_Z i <> la) by (intro H; apply Ea,Uint63.to_Z_inj,H).
      assert (B : Uint63.to_Z i <> lb) by (intro H; apply Eb,Uint63.to_Z_inj,H).
      rewrite (proj2 (Z.eqb_neq (Uint63.to_Z i) lim) ltac:(unfold lim,la,lb in *; lia)).
      rewrite Uint63.compare_spec in Hc. destruct (Z.compare_spec (Uint63.to_Z (PrimString.get a i))
        (Uint63.to_Z (PrimString.get b i))) as [Hsame|Hlt|Hgt]; try contradiction; split; try assumption;
        right; intro E; [rewrite E in Hlt|rewrite E in Hgt]; lia.
Qed.

Definition setup_code x y :=
  (PrimStrings.min64 (length_code x) (length_code y) ++ [BI_global_set glob_tmp1]) ++
  [BI_const_num (word 0); BI_global_set glob_tmp3].
Lemma scan_setup hs s fr m hp x y a b :
  INV fenv s fr -> smem s (f_inst fr) = Some m ->
  sglob_val s (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z -> arg s fr (SV a) x -> arg s fr (SV b) y ->
  let lim := Z.min (Uint63.to_Z (PrimString.length a)) (Uint63.to_Z (PrimString.length b)) in
  exists s', reduce_trans (hs,s,fr,map AI_basic (setup_code x y)) (hs,s',fr,[]) /\
    scan_state s s' fr m hp lim 0.
Proof.
  intros I Hm Hg Hb Ax Ay lim. have Rl := string_length_expr cenv fenv penv hs s fr m hp x a Hm Hg Hb Ax.
  have Rr := string_length_expr cenv fenv penv hs s fr m hp y b Hm Hg Hb Ay.
  have Ba := Uint63.to_Z_bounded (PrimString.length a). have Bb := Uint63.to_Z_bounded (PrimString.length b).
  change Uint63.wB with (2^63)%Z in Ba,Bb.
  have R := min64_expr hs s fr _ _ (Uint63.to_Z (PrimString.length a)) (Uint63.to_Z (PrimString.length b)) ltac:(lia) ltac:(lia) Rl Rr.
  have W := I. do 15 (apply proj2 in W).
  have J := I. destruct J as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [ND _]]]]]]]]]]].
  destruct (string_allocator_write cenv fenv penv s fr hp glob_tmp1 (word lim) I
    (W glob_tmp1 ltac:(cbn; tauto)) ltac:(right; split; [cbn; tauto|reflexivity]) ltac:(discriminate) Hg Hb)
    as [s1 [Hw1 [I1 [Fs1 P1]]]]. specialize (I1 ltac:(discriminate)).
  have Hg1 := update_global_get_other glob_mem_ptr glob_tmp1 _ _ _ _ _ ND ltac:(discriminate) Hg Hw1.
  have Hlim := update_global_get_same _ _ _ _ _ Hw1.
  have W1 := I1. do 15 (apply proj2 in W1).
  destruct (string_allocator_write cenv fenv penv s1 fr hp glob_tmp3 (word 0) I1
    (W1 glob_tmp3 ltac:(cbn; tauto)) ltac:(right; split; [cbn; tauto|reflexivity]) ltac:(discriminate) Hg1 Hb)
    as [sf [Hw2 [If [Fs2 P2]]]]. specialize (If ltac:(discriminate)).
  exists sf. split.
  - unfold setup_code. rewrite map_cat. eapply rt_trans. apply app_trans.
    eapply expr_global_set_reduce; [exact R|exact Hw1]. apply rt_step. now apply r_global_set'.
  - split; first exact If. split; first (intros u w Hu; auto). split; first congruence. split.
    + rewrite -(update_global_preserves_memory _ _ _ _ _ Hw2) -(update_global_preserves_memory _ _ _ _ _ Hw1). exact Hm.
    + split; first exact (update_global_get_other glob_mem_ptr glob_tmp3 _ _ _ _ _ ND ltac:(discriminate) Hg1 Hw2).
      split; first exact (update_global_get_other glob_tmp1 glob_tmp3 _ _ _ _ _ ND ltac:(discriminate) Hlim Hw2).
      exact (update_global_get_same _ _ _ _ _ Hw2).
Qed.
Definition result_code x y := at_end ++ [BI_if (BT_valtype (Some (T_num T_i32)))
  (PrimStrings.cmp_result (length_code x) (length_code y)) (PrimStrings.cmp_result (read_ch x) (read_ch y))].
Lemma compare_expr hs s fr m hp x y a b :
  INV fenv s fr -> smem s (f_inst fr) = Some m ->
  sglob_val s (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z -> arg s fr (SV a) x -> arg s fr (SV b) y ->
  exists sf, reduce_trans (hs,s,fr,map AI_basic (PrimStrings.compare_strings glob_tmp1 glob_tmp3 x y))
    (hs,sf,fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 (2*cmp_ord (PrimString.compare a b)+1))))]) /\
    INV fenv sf fr /\ values_preserved cenv fenv penv s sf fr /\ s_funcs s = s_funcs sf.
Proof.
  intros I Hm Hg Hb Ax Ay. set (la := Uint63.to_Z (PrimString.length a)). set (lb := Uint63.to_Z (PrimString.length b)).
  set (lim := Z.min la lb). destruct (comparison_index a b) as [stop [Bs [Hp [Hhalt Hcmp]]]].
  fold la lb lim in Bs,Hhalt,Hcmp.
  have Ba := Uint63.to_Z_bounded (PrimString.length a). have Bb := Uint63.to_Z_bounded (PrimString.length b).
  fold la in Ba; fold lb in Bb. change Uint63.wB with (2^63)%Z in Ba,Bb.
  have J := I. destruct J as [_ [_ [_ [_ [_ [_ [_ [Room _]]]]]]]].
  have Space := Room hp m Hm Hg ltac:(lia).
  destruct (scan_setup hs s fr m hp x y a b I Hm Hg Hb Ax Ay) as [si [Rsetup St]].
  destruct (scan_to hs s fr m hp x y a b lim stop (Z.to_nat stop) Ax Ay Hb ltac:(lia)
    Logic.eq_refl Bs Hp Hhalt si 0%Z ltac:(lia) ltac:(lia) St) as [sf [Rloop Sf]].
  destruct Sf as [If [P [Fs [Hm' [Hg' [Hl Hidx]]]]]].
  assert (Ax' : arg sf fr (SV a) x) by (destruct Ax as [w [L V]]; exists w; auto).
  assert (Ay' : arg sf fr (SV b) y) by (destruct Ay as [w [L V]]; exists w; auto).
  have Rend := eq_ne_expr hs sf fr (global64 glob_tmp3) (global64 glob_tmp1) stop lim
      ltac:(unfold lim in *; lia) ltac:(unfold lim in *; lia)
      ltac:(apply rt_step; now apply r_global_get') ltac:(apply rt_step; now apply r_global_get') true.
  exists sf. split; last auto. change (reduce_trans
    (hs,s,fr,map AI_basic (setup_code x y ++ [compare_loop x y] ++ result_code x y))
    (hs,sf,fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 (2*cmp_ord (PrimString.compare a b)+1))))])).
  rewrite (map_cat AI_basic (setup_code x y) _) (map_cat AI_basic [compare_loop x y] _).
  eapply rt_trans; first (apply app_trans; exact Rsetup).
  eapply rt_trans with (y:=(hs,sf,fr,map AI_basic (result_code x y))).
  - apply app_trans with (es:=map AI_basic [compare_loop x y]) (es':=[]) (les:=map AI_basic (result_code x y)).
    eapply rt_trans; last exact Rloop. apply rt_step. eapply r_block with (vs:=[]) (t1s:=[]) (t2s:=[]); reflexivity.
  - rewrite Hcmp. apply i32_if_expr with (c:=(stop =? lim)%Z); first exact Rend.
    destruct (Z.eqb_spec stop lim) as [E|E].
    + apply cmp_result_expr; [lia|lia| |]; eapply string_length_expr; eassumption.
    + set (i := Uint63.of_Z stop). assert (Ei : Uint63.to_Z i = stop).
      { unfold i. rewrite Uint63.of_Z_spec Z.mod_small; [reflexivity|unfold lim in *; change Uint63.wB with (2^63)%Z; lia]. }
      have Ra := read_ch_expr hs sf fr m hp x a i Hm' Hg' ltac:(now rewrite Ei) Hb ltac:(lia) Ax'
        ltac:(rewrite Ei; fold la; unfold lim in *; lia).
      have Rb := read_ch_expr hs sf fr m hp y b i Hm' Hg' ltac:(now rewrite Ei) Hb ltac:(lia) Ay'
        ltac:(rewrite Ei; fold lb; unfold lim in *; lia).
      apply cmp_result_expr; [| |exact Ra|exact Rb]; fold i;
        first [pose proof (valid_char_bound _ (PString.get_char63_valid a i)); lia|
               pose proof (valid_char_bound _ (PString.get_char63_valid b i)); lia].
Qed.
Lemma string_compare_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WString PrimStrings.Compare).
Proof.
  apply dynamic_string_op_reduces; first reflexivity.
  intros hs s f m hp xs vs v code I Hm Hg Hb A Hemit S.
  destruct xs as [|x [|y [|z tl]]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end.
  match goal with Hx : arg _ _ (SV ?a) x, Hy : arg _ _ (SV ?b) y |- _ =>
    rename a into a0; rename b into b0; rename Hx into Ax; rename Hy into Ay end.
  destruct S as [tag [-> [Ho Har]]].
  destruct (compare_expr hs s f m hp x y a0 b0 I Hm Hg Hb Ax Ay) as [sf [Hr [If [P Fs]]]].
  left. split.
  - exists sf,(Val_unboxed (2*cmp_ord (PrimString.compare a0 b0)+1)). split; first exact Hr.
    split; first exact If. split; first exact Fs. split.
    + destruct If as [_ [_ [_ [_ [_ [_ [_ [Room _]]]]]]]]. intros mm k Hmem Hhp B.
      have Space := Room k mm Hmem Hhp B. lia.
    + split; first exact P. eapply Rconstr_unboxed_v with (ord:=cmp_ord (PrimString.compare a0 b0)); try assumption; try lia;
        destruct (PrimString.compare a0 b0); try exact Ho; compute; intuition discriminate.
  - intros r ds fv Hsub. destruct (rt_then_t_or_eq _ _ _ _ Hsub) as [E|Ht]; first discriminate.
    destruct (subval_v_constr _ _ _ Ht) as [u [Hu Hin]]. inversion Hin.
Qed.

Theorem string_operation_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  forall op, operation_reduces cenv fenv penv pfs (WString op).
Proof.
  intros Hwf op. destruct op; eauto using string_max_length_reduces,string_length_reduces,
    string_get_reduces,string_make_reduces,string_sub_reduces,string_cat_reduces,string_compare_reduces.
Qed.
End Compare.
