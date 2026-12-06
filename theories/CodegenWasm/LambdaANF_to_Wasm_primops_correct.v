From Stdlib Require Import List ZArith Lia Uint63 Relations.Relation_Operators.
From Stdlib Require Import Logic.EqdepFacts.
From Stdlib Require PString.
From CertiRocq Require Import LambdaANF.identifiers LambdaANF.term_util.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm_prims_spec
  CodegenWasm.LambdaANF_to_Wasm_primfloats.
From Wasm Require Import datatypes operations host opsem type_preservation properties.
From CertiRocq Require Import LambdaANF.term LambdaANF.eval
  CodegenWasm.LambdaANF_to_Wasm CodegenWasm.LambdaANF_to_Wasm_utils
  CodegenWasm.LambdaANF_to_Wasm_correct CodegenWasm.LambdaANF_to_Wasm_typing
  CodegenWasm.LambdaANF_to_Wasm_primints CodegenWasm.LambdaANF_to_Wasm_primints_correct
  CodegenWasm.LambdaANF_to_Wasm_primfloats_correct CodegenWasm.LambdaANF_to_Wasm_primstrings_correct
  CodegenWasm.LambdaANF_to_Wasm_float_expr CodegenWasm.LambdaANF_to_Wasm_float_add.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm_float_fields.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm_float_neighbours.
From MetaRocq Require Import Common.Kernames.
Import ssreflect seq ListNotations.

Section Simulation.
Context `{ho : host}.
Variable cenv : ctor_env.
Variable fenv : fname_env.
Variable penv : LambdaANF.toplevel.prim_env.

Lemma integer_operation_reduces pfs op :
  primint_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WInt op).
Proof.
  intros Hwf lenv hs s f fds fn x ix p name str b arity ys e vs rho v xs code grow mem mem'
    Hfn Hprim Hlookup Hinj Hdis Hfds Hlocals Hx Henv Hargs Hemit Hreserve I Hmem Hvs Hv.
  assert (Hint : KernameMap.find name primop_map = Some op).
  { unfold lookup_primitive in Hlookup.
    destruct (KernameMap.find name primop_map) eqn:Ei; first congruence.
    destruct (KernameMap.find name LambdaANF_to_Wasm_primfloats.primfloat_map); first discriminate.
    destruct (KernameMap.find name PrimStrings.string_map); discriminate. }
  have R := emitted_int_repr _ _ _ _ _ Hargs Hemit.
  have G := call_grow_mem_if_necessary_correct _ _ _ Hreserve.
  have J := I. destruct J as [_ [_ [_ [Hw [_ [Hmut _]]]]]].
  destruct (i32_glob_implies_i32_val _ _ _ (gmp_i32_glob cenv fenv penv) Hw Hmut) as [g Hg].
  destruct (i32_exists_N g) as [hp [-> Hb]].
  destruct (memory_grow_reduce cenv fenv penv hs s f 52%N mem grow hp mem'
    ltac:(unfold page_size; lia) Hmem G I Hg Hb)
    as [[sm [Hgrow [Hfs [P [Im Hspace]]]]] | Hoom].
  - left.
    assert (M : min_available_memory sm (f_inst f) (52+mem')%N).
    { intros m a Hm Ha Hbound. destruct (Hspace m Hm) as [Hhp Hsize].
      rewrite Hhp in Ha. injection Ha as E. rewrite !Wasm_int.Int32.Z_mod_modulus_id in E; lia. }
    assert (Env : rel_env_LambdaANF_Wasm cenv fenv penv (lenv:=lenv) (Eprim x p ys e) rho sm f fds).
    { destruct Henv as [Hfun [Hdefs Hvars]]. split; first exact Hfun. split.
      - intros y Hy. destruct (Hdefs y Hy) as [i [Hr Hval]]. exists i. auto.
      - intros y Hy Hd. destruct (Hvars y Hy Hd) as [v' [w [Hr [Hloc Hval]]]]. exists v',w. auto. }
    destruct (preallocated_int_reduces cenv fenv penv pfs Hwf lenv hs sm f fds fn x ix p
      name str b arity op ys e vs rho v code mem' Hfn Hprim Hint Hinj Hdis Hfds Hlocals Hx
      Env R Im M Hvs Hv)
      as [sf [ff [Hrun [If [Hi [Hfs' [M' [Env' [P' Hres]]]]]]]]].
    exists sf,ff. split.
    + rewrite map_cat. eapply rt_trans. apply app_trans. exact Hgrow. exact Hrun.
    + split; first exact If. split; first exact Hi. split; first congruence.
      split; first exact M'. split; first exact Env'. split; last exact Hres. auto.
  - right. intros k lh.
    destruct (lholed_tail _ lh (map AI_basic grow) (map AI_basic (code ++ [BI_local_set ix]))) as [j [l E]].
    destruct (Hoom j l) as [sf [j' [l' [Hr Hpost]]]]. exists sf,j',l'. split; last exact Hpost.
    rewrite map_cat E. exact Hr.
Qed.
Lemma box_preserves_inv s f m s' m' base budget bs :
  length bs = 8%nat ->
  INV fenv s f -> smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z ->
  min_available_memory s (f_inst f) (52+budget)%N ->
  store m base 0%N bs 8 = Some m' ->
  supdate_glob (replace_memory s m') (f_inst f) glob_mem_ptr
    (VAL_num (VAL_int32 (N_to_i32 (base+8)))) = Some s' ->
  smem s' (f_inst f) = Some m' ->
  INV fenv s' f /\ min_available_memory s' (f_inst f) budget /\
  s_funcs s = s_funcs s' /\
  (Z.of_N (base+8) < Wasm_int.Int32.modulus)%Z /\ (exists n, base = 2*n)%N /\
  forall val wal, repr_val_LambdaANF_Wasm cenv fenv penv val s (f_inst f) wal ->
    repr_val_LambdaANF_Wasm cenv fenv penv val s' (f_inst f) wal.
Proof.
  intros Hbs I Hm Hg Hb Hav Hw Hu Hm'.
  pose proof (Hav _ _ Hm Hg ltac:(lia)) as Hspace.
  pose proof (store_length m m' base 0%N bs ltac:(now rewrite Hbs)) as Hsize.
  have J := I. destruct J as [_ [_ [_ [_ [_ [_ [Hlin [_ [_ [_ [_ [_ [_ [Hal _]]]]]]]]]]]]]].
  destruct Hlin as [Hidx [mm [Hmm [sz [Hsz [Hmax Hbound]]]]]].
  assert (mm = m) by congruence. subst mm sz.
  have [n Hn] := Hal base m Hm Hg ltac:(lia).
  have Hsmall := mem_length_upper_bound _ Hbound.
  change ((max_mem_pages + 1) * page_size)%N with 1966145536%N in Hsmall.
  assert (Hstop : (Z.of_N (base+8) < Wasm_int.Int32.modulus)%Z)
    by (change Wasm_int.Int32.modulus with 4294967296%Z; lia).
  assert (U : forall a, VAL_int32 (N_to_i32 (base+8)) = VAL_int32 (N_to_i32 a) ->
            (-1 < Z.of_N a < Wasm_int.Int32.modulus)%Z -> a = (base+8)%N).
  { intros a E B. injection E as E. rewrite !Wasm_int.Int32.Z_mod_modulus_id in E; lia. }
  have Hptr := update_global_get_same _ _ _ _ _ Hu.
  assert (Im : INV fenv (replace_memory s m') f).
  { eapply update_mem_preserves_INV with (m:=m) (m':=m') (vd:=m'); try eassumption; try reflexivity.
    - lia.
    - eapply store_lim_max in Hw. congruence.
    - exists (mem_size m). split; last assumption. unfold mem_size. now rewrite Hsize. }
  split.
  - eapply (update_global_preserves_INV cenv fenv penv) with (m:=m') (num:=VAL_int32 (N_to_i32 (base+8))); try exact Hu; try exact Im.
    + left. split; [exact (gmp_i32_glob cenv fenv penv)|reflexivity].
    + discriminate.
    + rewrite (update_global_preserves_memory _ _ _ _ _ Hu). exact Hm'.
    + intros _ a [E B]. rewrite (U a E B). lia.
    + intros _ a [E B]. rewrite (U a E B). exists (n+4)%N. lia.
  - split.
    + intros mm a Hmem2 Hpa B. rewrite Hptr in Hpa. injection Hpa as E.
      rewrite !Wasm_int.Int32.Z_mod_modulus_id in E; try lia. assert (mm = m') by congruence. subst. lia.
    + have Hfs := update_global_preserves_funcs _ _ _ _ _ Hu.
      change (s_funcs s = s_funcs s') in Hfs. split; first exact Hfs. split; first exact Hstop. split.
      * now exists n.
      * intros val wal Hval. eapply val_relation_depends_on_mem_smaller_than_gmp_and_funcs with
          (m:=m) (m':=m') (gmp:=base) (gmp':=(base+8)%N); try eassumption; try lia.
        -- change Wasm_int.Int32.modulus with 4294967296%Z. lia.
        -- change Wasm_int.Int32.modulus with 4294967296%Z. lia.
        -- intros a Ha. destruct (enough_space_to_load m a ltac:(lia)) as [u Hr]. rewrite Hr. symmetry.
           eapply load_store_load_i32'; [| | |exact Hw]; auto.
        -- intros a Ha. destruct (enough_space_to_load_i64 m a ltac:(lia)) as [u Hr]. rewrite Hr. symmetry.
           eapply load_store_load_i64'; [| | |exact Hw]; auto.
  Unshelve. all: assumption.
Qed.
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
  destruct (box_preserves_inv s f m s' m' base budget (serialise_num (VAL_float64 z)) Logic.eq_refl
    I Hm Hg Hb M Hw Hu Hm') as [If [Ma [Fs [Bs [Al P]]]]].
  split; first exact If. split; first exact Ma. split; first exact Fs. split; last exact P.
  have Hptr := update_global_get_same _ _ _ _ _ Hu.
  eapply Rfloat_v with (gmp:=(base+8)%N) (m:=m'); eauto; lia.
Qed.
Lemma prim_result_local lenv f x ix s s' p ys e rho fds v wal :
  @repr_var lenv x ix -> map_injective lenv -> (N.to_nat ix < length (f_locs f))%nat ->
  rel_env_LambdaANF_Wasm cenv fenv penv (lenv:=lenv) (Eprim x p ys e) rho s f fds ->
  (forall r ds fn, ~ subval_or_eq (Vfun r ds fn) v) ->
  (forall u w, repr_val_LambdaANF_Wasm cenv fenv penv u s (f_inst f) w ->
               repr_val_LambdaANF_Wasm cenv fenv penv u s' (f_inst f) w) ->
  repr_val_LambdaANF_Wasm cenv fenv penv v s' (f_inst f) wal ->
  let w := VAL_num (VAL_int32 (wasm_value_to_i32 wal)) in
  let f' := Build_frame (set_nth w (f_locs f) (N.to_nat ix) w) (f_inst f) in
  rel_env_LambdaANF_Wasm cenv fenv penv (lenv:=lenv) e (M.set x v rho) s' f' fds.
Proof.
  intros Hx Hinj Hb [Hf [Hdefs Hvars]] Hnof P Hv w ff. split.
  - intros a fn u ds r Hget Hsub. destruct (var_dec a x) as [->|Hne].
    + rewrite M.gss in Hget. injection Hget as <-. contradiction (Hnof r ds fn Hsub).
    + rewrite M.gso in Hget; eauto.
  - split.
    + intros fn Hin. destruct (Hdefs fn Hin) as [i [Hr Hu]]. exists i. auto.
    + intros a Hfree Hnon. destruct (var_dec a x) as [->|Hne].
      * exists v,wal. rewrite M.gss. split; first reflexivity. split; last exact Hv.
        exists ix. split; first exact Hx. unfold ff,lookup_N. cbn.
        destruct (nth_error (f_locs f) (N.to_nat ix)) eqn:E.
        -- eapply set_nth_nth_error_same; exact E.
        -- apply nth_error_None in E. lia.
      * destruct (Hvars a ltac:(apply Free_Eprim2; auto) Hnon) as [u [wu [Hr [[i [Hi Hloc]] Hu]]]].
        exists u,wu. rewrite M.gso; last assumption. split; first exact Hr. split; last now apply P.
        exists i. split; first exact Hi. unfold ff,lookup_N. cbn.
        rewrite set_nth_nth_error_other; [exact Hloc| |exact Hb].
        intro E. assert (i = ix) by lia. subst i. apply Hne. eapply repr_var_inj; eassumption.
Qed.
Definition local_arg s f (v : val) (i : localidx) :=
  exists w, lookup_N (f_locs f) i = Some (VAL_num (VAL_int32 (wasm_value_to_i32 w))) /\
            repr_val_LambdaANF_Wasm cenv fenv penv v s (f_inst f) w.

Lemma prim_locals_related s f lenv rho x p ys xs e fds vs :
  domains_disjoint lenv fenv ->
  (forall a, (exists res, find_def a fds = Some res) <-> (exists i, M.get a fenv = Some i)) ->
  rel_env_LambdaANF_Wasm cenv fenv penv (lenv:=lenv) (Eprim x p ys e) rho s f fds ->
  List.Forall2 (@repr_var lenv) ys xs -> get_list ys rho = Some vs ->
  List.Forall2 (local_arg s f) vs xs.
Proof.
  intros [Hd _] Hfds [_ [_ Hvars]] Hargs.
  assert (Hone : forall a i u, In a ys -> @repr_var lenv a i -> M.get a rho = Some u -> local_arg s f u i).
  { intros a i u Hin Hr Hu.
    assert (Hnone : find_def a fds = None).
    { destruct (find_def a fds) as [r|] eqn:E; last reflexivity.
      destruct (proj1 (Hfds a) (ex_intro _ r E)) as [j Hj].
      inversion Hr as [y i' Hloc]; subst. apply Hd in Hloc. rewrite Hloc in Hj. discriminate. }
    destruct (Hvars a (Free_Eprim1 _ _ _ _ _ Hin) Hnone) as [v [w [Hv [[j [Hj Hloc]] Hval]]]].
    assert (j = i) by (eapply repr_var_det; eassumption). assert (v = u) by congruence.
    subst j v. exists w. auto. }
  clear Hvars. revert vs Hone. induction Hargs as [|a i tl il Hr Htl IH]; intros vs Hone Hv.
  - injection Hv as <-. constructor.
  - cbn in Hv. destruct (M.get a rho) as [u|] eqn:Hu; try discriminate.
    destruct (get_list tl rho) as [us|] eqn:Et; try discriminate. injection Hv as <-. constructor.
    + apply (Hone a); auto. now left.
    + apply IH; last reflexivity. intros. eapply Hone; eauto. now right.
Qed.
Definition expr_result hs s f code v budget :=
  exists sf wal,
    reduce_trans (hs,s,f,map AI_basic code)
      (hs,sf,f,[AI_basic (BI_const_num (VAL_int32 (wasm_value_to_i32 wal)))]) /\
    INV fenv sf f /\ s_funcs s = s_funcs sf /\ min_available_memory sf (f_inst f) budget /\
    (forall u w, repr_val_LambdaANF_Wasm cenv fenv penv u s (f_inst f) w ->
                 repr_val_LambdaANF_Wasm cenv fenv penv u sf (f_inst f) w) /\
    repr_val_LambdaANF_Wasm cenv fenv penv v sf (f_inst f) wal.

(** Uniform lifting of an operand-stack computation to the simulation of
    the complete [Eprim], including reservation and the local assignment. *)
Lemma fixed_size_op_reduces pfs op :
  (forall mem, primitive_reservation op mem = call_grow_mem_if_necessary mem 52%N) ->
  (forall hs s f m base xs vs v code budget,
    INV fenv s f -> smem s (f_inst f) = Some m ->
    sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
    (Z.of_N base < Wasm_int.Int32.modulus)%Z ->
    min_available_memory s (f_inst f) (52+budget)%N ->
    List.Forall2 (local_arg s f) vs xs -> emit_primitive op xs = compM.Ret code ->
    (exists p fn name str b arity,
      M.get p pfs = Some fn /\ M.get p penv = Some (Pipeline_utils.mk_primitive name str b arity) /\
      lookup_primitive name = Some op /\ fn vs = Some v) ->
    expr_result hs s f code v budget /\ (forall r ds fn, ~ subval_or_eq (Vfun r ds fn) v)) ->
  operation_reduces cenv fenv penv pfs op.
Proof.
  intros Hreserve Hcore lenv hs s f fds fn x ix p name str b arity ys e vs rho v xs code grow mem mem'
    Hfn Hprim Hlookup Hinj Hdis Hfds Hlocals Hx Henv Hargs Hemit Hg I Hmem Hvs Hv.
  rewrite Hreserve in Hg. have G := call_grow_mem_if_necessary_correct _ _ _ Hg.
  have J := I. destruct J as [_ [_ [_ [Hw [_ [Hmut _]]]]]].
  destruct (i32_glob_implies_i32_val _ _ _ (gmp_i32_glob cenv fenv penv) Hw Hmut) as [g Hget].
  destruct (i32_exists_N g) as [hp [-> Hb]].
  destruct (memory_grow_reduce cenv fenv penv hs s f 52%N mem grow hp mem'
    ltac:(unfold page_size; lia) Hmem G I Hget Hb)
    as [[sm [Hgrow [Hfs [P [Im Hspace]]]]] | Hoom].
  - left. have J := Im. destruct J as [_ [_ [_ [_ [_ [_ [[Hidx [m [Hm Hsz]]] _]]]]]]].
    destruct (Hspace m Hm) as [Hhp Hsize].
    assert (M : min_available_memory sm (f_inst f) (52+mem')%N).
    { intros mm a Hmm Ha B. destruct (Hspace mm Hmm) as [Hhp' Hsize'].
      rewrite Hhp' in Ha. injection Ha as E. rewrite !Wasm_int.Int32.Z_mod_modulus_id in E; lia. }
    pose proof (prim_locals_related s f lenv rho x p ys xs e fds vs Hdis Hfds Henv Hargs Hvs) as A.
    assert (A' : List.Forall2 (local_arg sm f) vs xs).
    { clear - A P. induction A as [|u i us indices [w [Hl Hr]] _ IH]; constructor; auto. exists w. auto. }
    destruct (Hcore hs sm f m hp xs vs v code mem' Im Hm Hhp ltac:(lia) M A' Hemit
      ltac:(exists p,fn,name,str,b,arity; auto)) as [[sf [wal [Hrun [If [Fs [Ma [Pr Rv]]]]]]] Hnof].
    set (w := VAL_num (VAL_int32 (wasm_value_to_i32 wal))).
    set (ff := Build_frame (set_nth w (f_locs f) (N.to_nat ix) w) (f_inst f)).
    assert (Pr' : forall u w, repr_val_LambdaANF_Wasm cenv fenv penv u s (f_inst f) w ->
                              repr_val_LambdaANF_Wasm cenv fenv penv u sf (f_inst f) w) by auto.
    exists sf,ff. split.
    + rewrite !map_cat. eapply rt_trans. apply app_trans. exact Hgrow.
      eapply rt_trans with (y:=(hs,sf,f,[AI_basic (BI_const_num (VAL_int32 (wasm_value_to_i32 wal)));AI_basic (BI_local_set ix)])).
      * apply app_trans with (es:=map AI_basic code) (es':=[AI_basic (BI_const_num (VAL_int32 (wasm_value_to_i32 wal)))]) (les:=[AI_basic (BI_local_set ix)]). exact Hrun.
      * apply rt_step. eapply r_local_set' with (f':=ff) (vd:=w); [reflexivity| |reflexivity].
        exact (ssrbool.introT ssrnat.leP (Hlocals _ _ Hx)).
    + split; first (exact (update_local_preserves_INV cenv fenv penv sf f ff (N.to_nat ix)
        (wasm_value_to_i32 wal) If (Hlocals _ _ Hx) Logic.eq_refl)).
      split; first reflexivity. split; first congruence. split; first exact Ma. split.
      * exact (prim_result_local lenv f x ix s sf p ys e rho fds v wal Hx Hinj
                (Hlocals _ _ Hx) Henv Hnof Pr' Rv).
      * split; first auto. exists wal. auto.
  - right. intros k lh.
    destruct (lholed_tail _ lh (map AI_basic grow) (map AI_basic (code ++ [BI_local_set ix]))) as [j [l E]].
    destruct (Hoom j l) as [sf [j' [l' [Hr Hpost]]]]. exists sf,j',l'. split; last exact Hpost.
    rewrite map_cat E. exact Hr.
Qed.
Lemma float_local_inv s f m hp i a :
  smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  local_arg s f (Vprim (existT _ AstCommon.primFloat a)) i ->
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
  local_arg s f (FV a) x -> local_arg s f (FV b) y ->
  (forall z t, option_map prim_of_binary64 (app_binop_f f64m op z t) =
     Some (h (prim_of_binary64 z) (prim_of_binary64 t))) ->
  expr_result hs s f (primfloat_binop glob_mem_ptr op x y) (FV (h a b)) budget.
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
  local_arg s f (FV a) x ->
  (forall z, prim_of_binary64 (app_unop_f f64m op z) = h (prim_of_binary64 z)) ->
  expr_result hs s f (primfloat_unop glob_mem_ptr op x) (FV (h a)) budget.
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
  intros [_ W] Hin. apply fixed_size_op_reduces; first reflexivity.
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
  local_arg s f (FV a) x -> local_arg s f (FV b) y ->
  (forall z t, app_relop_f f64m op z t = h (prim_of_binary64 z) (prim_of_binary64 t)) ->
  ctor_result cenv (if h a b then true_ord else false_ord) [] v ->
  expr_result hs s f (primfloat_boolean_comparison op x y) v budget /\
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
  intros [_ W] Hin. apply fixed_size_op_reduces; first reflexivity.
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
Lemma int_local_inv s f m hp i n :
  smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  local_arg s f (Vprim (existT _ AstCommon.primInt n)) i ->
  exists addr, lookup_N (f_locs f) i = Some (VAL_num (VAL_int32 (N_to_i32 addr))) /\
    (Z.of_N addr < Wasm_int.Int32.modulus)%Z /\
    load_i64 m addr = Some (VAL_int64 (Wasm_int.Int64.repr (Uint63.to_Z n))).
Proof.
  intros Hm Hg Hb [wal [Hi Hr]]. inversion Hr; subst.
  match goal with H : Vprim _ = Vprim _ |- _ =>
    apply (f_equal (fun v => match v with Vprim (existT AstCommon.primInt x) => Some x | _ => None end)) in H;
    cbn in H; injection H as -> end.
  exists addr. split; first exact Hi. split; last congruence.
  match goal with Ha : (_ + 8 <= ?g)%N, H : sglob_val _ _ _ = Some (VAL_num (VAL_int32 (N_to_i32 ?g))) |- _ =>
    rewrite Hg in H; injection H as E; rewrite !Wasm_int.Int32.Z_mod_modulus_id in E; lia end.
Qed.

Lemma float_of_uint63_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WFloat PrimFloatof_uint63).
Proof.
  intros [_ W]. apply fixed_size_op_reduces; first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs as [|x [|y [|z tl]]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end. subst v.
  split; last (intros; apply subval_or_eq_fun_not_prim; discriminate).
  match goal with L : local_arg _ _ _ _ |- _ =>
    destruct (int_local_inv _ _ _ _ _ _ Hm Hg Hb L) as [addr [Hi [Ha Hn]]] end.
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
  intros [_ W]. apply fixed_size_op_reduces; first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs as [|x [|y [|z tl]]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end.
  match goal with L : local_arg _ _ (FV ?a) x, R : local_arg _ _ (FV ?b) y |- _ =>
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
Lemma boxed_uint63_result hs s f m hp code n budget :
  INV fenv s f -> smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  min_available_memory s (f_inst f) (52+budget)%N ->
  reduce_trans (hs,s,f,map AI_basic code)
    (hs,s,f,[AI_basic (BI_const_num (VAL_int64 (Wasm_int.Int64.repr (Uint63.to_Z n))))]) ->
  expr_result hs s f (box_result glob_mem_ptr T_i64 code) (Vprim (existT _ AstCommon.primInt n)) budget.
Proof.
  intros I Hm Hg Hb M Hcode. have J := I. destruct J as [_ [_ [_ [_ [_ [_ [[Hidx _] _]]]]]]].
  have Space := M m hp Hm Hg ltac:(lia).
  set (z := VAL_int64 (Wasm_int.Int64.repr (Uint63.to_Z n))) in *.
  destruct (box_eight_bytes hs s f m hp code z T_i64 Logic.eq_refl Logic.eq_refl
    ltac:(rewrite Hidx; reflexivity) Hm Hg Hb ltac:(lia) Hcode)
    as [m' [sf [Hw [Hu [Hr Hm']]]]].
  destruct (box_preserves_inv s f m sf m' hp budget (serialise_num z) Logic.eq_refl
    I Hm Hg Hb M Hw Hu Hm') as [If [Ma [Fs [Bs [Al P]]]]].
  exists sf,(Val_ptr hp). split; first exact Hr. split; first exact If. split; first exact Fs.
  split; first exact Ma. split; first exact P. eapply Rprim_v with (gmp:=(hp+8)%N) (m:=m');
    [eapply update_global_get_same; exact Hu|lia|lia|exact Al|exact Hm'|].
  rewrite (store_load_i64 _ _ _ (serialise_num z) Logic.eq_refl Hw).
  f_equal. apply deserialise_serialise. reflexivity.
Qed.

Lemma string_max_length_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WString PrimStrings.MaxLength).
Proof.
  intros [_ W]. apply fixed_size_op_reduces; first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs; try discriminate. injection Hemit as <-. inversion A; subst. cbn in S. subst v.
  split; last (intros; apply subval_or_eq_fun_not_prim; discriminate).
  eapply (boxed_uint63_result hs s f m hp PrimStrings.maxlen PrimString.max_length budget);
    try assumption. apply rt_refl.
Qed.
Local Notation "'SV' a" := (Vprim (existT _ AstCommon.primString a)) (at level 0).
Lemma string_local_inv s f m hp i str :
  smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  local_arg s f (SV str) i ->
  exists addr, lookup_N (f_locs f) i = Some (VAL_num (VAL_int32 (N_to_i32 addr))) /\
    (Z.of_N addr < Wasm_int.Int32.modulus)%Z /\ string_in_memory str m addr hp.
Proof.
  intros Hm Hg Hb [wal [Hi Hr]]. inversion Hr; subst.
  match goal with H : Vprim _ = Vprim _ |- _ =>
    apply (f_equal (fun v => match v with Vprim (existT AstCommon.primString x) => Some x | _ => None end)) in H;
    cbn in H; injection H as -> end.
  match goal with Ha : (_ + 8 <= ?g)%N, H : sglob_val _ _ _ = Some (VAL_num (VAL_int32 (N_to_i32 ?g))) |- _ =>
    rewrite Hg in H; injection H as E; rewrite !Wasm_int.Int32.Z_mod_modulus_id in E; try lia;
    assert (g = hp) by lia; subst g end.
  exists addr. split; first exact Hi. split; [lia|congruence].
Qed.

Definition length_code i :=
  [BI_local_get i; BI_load T_i32 None {| memarg_offset:=4%N; memarg_align:=2%N |};
   BI_cvtop T_i64 CVO_extend T_i32 (Some SX_U)].
Lemma string_length_expr hs s f m hp i str :
  smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z -> local_arg s f (SV str) i ->
  reduce_trans (hs,s,f,map AI_basic (length_code i))
    (hs,s,f,[AI_basic (BI_const_num (VAL_int64 (Wasm_int.Int64.repr (Uint63.to_Z (PrimString.length str)))))]).
Proof.
  intros Hm Hg Hb Harg.
  destruct (string_local_inv _ _ _ _ _ _ Hm Hg Hb Harg) as [addr [Hi [Ha [Hend [_ [Hl _]]]]]].
  set (n := Uint63.to_Z (PrimString.length str)) in *. have B := Uint63.to_Z_bounded (PrimString.length str).
  fold n in B.
  set (arg := {|memarg_offset:=4%N; memarg_align:=2%N|}).
  apply (eval_cvt_code hs s f [BI_local_get i; BI_load T_i32 None arg] (VAL_int32 (N_to_i32 (Z.to_N n)))
    (VAL_int64 (Wasm_int.Int64.repr n)) T_i64 CVO_extend T_i32 (Some SX_U)); try reflexivity.
  - unfold load_i32 in Hl. destruct (load m (addr+4)%N 0%N 4) as [bs|] eqn:E; try discriminate.
    assert (V : wasm_deserialise bs T_i32 = VAL_int32 (N_to_i32 (Z.to_N n))) by congruence.
    eapply rt_trans with (y:=(hs,s,f,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)));AI_basic (BI_load T_i32 None arg)])).
    + apply rt_step. apply r_elimr with (es:=[AI_basic (BI_local_get i)]) (es':=[AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)))]) (les:=[AI_basic (BI_load T_i32 None arg)]).
      apply r_local_get with (v:=VAL_num (VAL_int32 (N_to_i32 addr))). exact Hi.
    + rewrite -V. apply rt_step. eapply r_load_success; first exact Hm.
      cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id; last lia. rewrite N2Z.id.
      unfold load in E |- *. replace (addr+4+0)%N with (addr+4)%N in E by lia.
      replace (addr+4+(0+4))%N with (addr+(4+4))%N in E by lia. exact E.
  - change (Some (VAL_int64 (Wasm_int.Int64.repr (Wasm_int.Int32.unsigned (N_to_i32 (Z.to_N n))))) =
            Some (VAL_int64 (Wasm_int.Int64.repr n))).
    unfold N_to_i32. rewrite Z2N.id; last lia.
    change (addr+8+Z.to_N n <= hp)%N in Hend.
    rewrite Wasm_int.Int32.unsigned_repr; [reflexivity|unfold Wasm_int.Int32.max_unsigned; lia].
Qed.

Lemma string_length_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WString PrimStrings.Length).
Proof.
  intros [_ W]. apply fixed_size_op_reduces; first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs as [|x [|y tl]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end. subst v.
  split; last (intros; apply subval_or_eq_fun_not_prim; discriminate).
  eapply (boxed_uint63_result hs s f m hp (length_code x)); try eassumption.
  eapply string_length_expr; eassumption.
Qed.
Lemma int_local_expr hs s f m hp i n :
  smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  local_arg s f (Vprim (existT _ AstCommon.primInt n)) i ->
  reduce_trans (hs,s,f,map AI_basic (load_local_i64 i))
    (hs,s,f,[AI_basic (BI_const_num (VAL_int64 (Wasm_int.Int64.repr (Uint63.to_Z n))))]).
Proof.
  intros Hm Hg Hb Harg.
  destruct (int_local_inv _ _ _ _ _ _ Hm Hg Hb Harg) as [addr [Hi [Ha Hn]]].
  unfold load_i64 in Hn. destruct (load m addr 0%N 8) as [bs|] eqn:E; try discriminate.
  eapply rt_trans with (y:=(hs,s,f,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)));
    AI_basic (BI_load T_i64 None {|memarg_offset:=0%N; memarg_align:=2%N|})])).
  - apply rt_step. apply r_elimr with (es := [AI_basic (BI_local_get i)])
        (es' := [AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)))])
        (les := [AI_basic (BI_load T_i64 None {|memarg_offset:=0%N; memarg_align:=2%N|})]).
    apply r_local_get with (v:=VAL_num (VAL_int32 (N_to_i32 addr))). exact Hi.
  - assert (V : wasm_deserialise bs T_i64 = VAL_int64 (Wasm_int.Int64.repr (Uint63.to_Z n))) by congruence.
    rewrite -V. apply rt_step. eapply r_load_success; first exact Hm.
    cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id; last lia. now rewrite N2Z.id.
Qed.

Definition data_code i := [BI_local_get i; BI_load T_i32 None {| memarg_offset:=0%N; memarg_align:=2%N |}].
Lemma string_data_expr hs s f m hp i str addr :
  smem s (f_inst f) = Some m ->
  lookup_N (f_locs f) i = Some (VAL_num (VAL_int32 (N_to_i32 addr))) ->
  (Z.of_N addr < Wasm_int.Int32.modulus)%Z -> string_in_memory str m addr hp ->
  reduce_trans (hs,s,f,map AI_basic (data_code i))
    (hs,s,f,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 (addr+8))))]).
Proof.
  intros Hm Hi Ha [_ [Hp _]]. unfold load_i32 in Hp. destruct (load m addr 0%N 4) as [bs|] eqn:E; try discriminate.
  eapply rt_trans with (y:=(hs,s,f,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)));
    AI_basic (BI_load T_i32 None {|memarg_offset:=0%N; memarg_align:=2%N|})])).
  - apply rt_step. apply r_elimr with (es := [AI_basic (BI_local_get i)])
        (es' := [AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)))])
        (les := [AI_basic (BI_load T_i32 None {|memarg_offset:=0%N; memarg_align:=2%N|})]).
    apply r_local_get with (v:=VAL_num (VAL_int32 (N_to_i32 addr))). exact Hi.
  - assert (V : wasm_deserialise bs T_i32 = VAL_int32 (N_to_i32 (addr+8))) by congruence.
    rewrite -V. apply rt_step. eapply r_load_success; first exact Hm.
    cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id; last lia. now rewrite N2Z.id.
Qed.
Definition string_get_code x i :=
  let narrow := BI_cvtop T_i32 CVO_wrap T_i64 None in
  let offset := data_code x ++ (load_local_i64 i ++ [narrow]) ++ [BI_binop T_i32 (Binop_i BOI_add)] in
  let yes := offset ++ [BI_load T_i64 (Some (Tp_i8,SX_U)) {|memarg_offset:=0%N; memarg_align:=0%N|}] in
  (load_local_i64 i ++ length_code x ++ [BI_relop T_i64 (Relop_i (ROI_lt SX_U))]) ++
  [BI_if (BT_valtype (Some (T_num T_i64))) yes [BI_const_num (VAL_int64 (Wasm_int.Int64.repr 0))]].

Lemma string_get_expr hs s f m hp x i str n :
  smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z -> (hp <= mem_length m)%N ->
  local_arg s f (SV str) x -> local_arg s f (Vprim (existT _ AstCommon.primInt n)) i ->
  reduce_trans (hs,s,f,map AI_basic (string_get_code x i))
    (hs,s,f,[AI_basic (BI_const_num (VAL_int64 (Wasm_int.Int64.repr (Uint63.to_Z (PrimString.get str n)))))]).
Proof.
  intros Hm Hg Hb Hspace Hx Hi.
  have Rn := int_local_expr hs s f m hp i n Hm Hg Hb Hi.
  have Rlen := string_length_expr hs s f m hp x str Hm Hg Hb Hx.
  destruct (string_local_inv _ _ _ _ _ _ Hm Hg Hb Hx) as [addr [Hx' [Ha Rstr]]].
  have Rdata := string_data_expr hs s f m hp x str addr Hm Hx' Ha Rstr.
  set (j := Uint63.to_Z n) in *. set (l := Uint63.to_Z (PrimString.length str)) in *.
  have Bj := Uint63.to_Z_bounded n. have Bl := Uint63.to_Z_bounded (PrimString.length str).
  fold j in Bj. fold l in Bl. change Uint63.wB with (2^63)%Z in Bj,Bl.
  unfold string_get_code. apply i64_if_expr with (c:=(j <? l)%Z).
  - apply unsigned_lt_expr; [lia|lia|exact Rn|exact Rlen].
  - destruct (Z.ltb_spec j l) as [Hin|Hout].
    2: { rewrite (PString.get_spec_not_in_bounds _ _ Hout). apply rt_refl. }
    pose proof (proj1 Rstr) as Hend. change (addr+8+Z.to_N l <= hp)%N in Hend.
    have Hbyte := related_string_load8 str hs s f m addr hp n Rstr Hm Hspace Hb Hin.
    set (load8 := BI_load T_i64 (Some (Tp_i8,SX_U)) {|memarg_offset:=0%N; memarg_align:=0%N|}).
    set (narrow := BI_cvtop T_i32 CVO_wrap T_i64 None).
    set (add := BI_binop T_i32 (Binop_i BOI_add)).
    set (off := data_code x ++ (load_local_i64 i ++ [narrow]) ++ [add]).
    change (reduce_trans (hs,s,f,map AI_basic (off ++ [load8]))
      (hs,s,f,[AI_basic (BI_const_num (VAL_int64 (Wasm_int.Int64.repr (Uint63.to_Z (PrimString.get str n)))))])).
    rewrite (map_cat AI_basic off [load8]).
    eapply rt_trans with (y:=(hs,s,f,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 (addr+8+Z.to_N j))));AI_basic load8])).
    + apply app_trans with (es:=map AI_basic off) (es':=[AI_basic (BI_const_num (VAL_int32 (N_to_i32 (addr+8+Z.to_N j))))]) (les:=[AI_basic load8]).
      apply (eval_bin_code hs s f (data_code x) (load_local_i64 i ++ [narrow]) T_i32 (Binop_i BOI_add)
        (VAL_int32 (N_to_i32 (addr+8))) (VAL_int32 (N_to_i32 (Z.to_N j)))); try reflexivity.
      * exact Rdata.
      * apply (eval_cvt_code hs s f (load_local_i64 i) (VAL_int64 (Wasm_int.Int64.repr j))
          (VAL_int32 (N_to_i32 (Z.to_N j))) T_i32 CVO_wrap T_i64 None); try reflexivity; first exact Rn.
        change (Some (VAL_int32 (Wasm_int.Int32.repr (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr j)))) =
                Some (VAL_int32 (N_to_i32 (Z.to_N j)))).
        rewrite Wasm_int.Int64.unsigned_repr; last (change Wasm_int.Int64.max_unsigned with 18446744073709551615%Z; lia).
        unfold N_to_i32. rewrite Z2N.id; [reflexivity|lia].
      * change (Some (VAL_int32 (Wasm_int.Int32.iadd (N_to_i32 (addr+8)) (N_to_i32 (Z.to_N j)))) =
          Some (VAL_int32 (N_to_i32 (addr+8+Z.to_N j)))).
        unfold N_to_i32 at 3. rewrite N2Z.inj_add. unfold Wasm_int.Int32.iadd, Wasm_int.Int32.add, N_to_i32.
        rewrite !Wasm_int.Int32.unsigned_repr; [reflexivity|unfold Wasm_int.Int32.max_unsigned; lia|unfold Wasm_int.Int32.max_unsigned; lia].
    + apply rt_step. exact Hbyte.
Qed.
Lemma string_get_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WString PrimStrings.Get).
Proof.
  intros [_ W]. apply fixed_size_op_reduces; first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs as [|x [|i [|y tl]]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end. subst v.
  split; last (intros; apply subval_or_eq_fun_not_prim; discriminate).
  eapply (boxed_uint63_result hs s f m hp (string_get_code x i)); try eassumption.
  have Space := M m hp Hm Hg ltac:(lia). eapply string_get_expr; try eassumption; lia.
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
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z -> local_arg s f (FV a) x ->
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
  intros [_ W]. apply fixed_size_op_reduces; first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs as [|x [|y [|z tl]]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end. subst v.
  split; last (intros; apply subval_or_eq_fun_not_prim; discriminate).
  match goal with L : local_arg _ _ (FV ?a) _ |- _ =>
    destruct (raw_float_load hs s f m hp x a Hm Hg Hb L) as [w [Rep R]] end.
  destruct (float_fields_run hs s f x w R) as [Re Rm].
  set (test := f64_exponent_field x ++ [BI_const_num (word 1022); BI_relop T_i64 (Relop_i ROI_eq)]).
  set (yes := f64_mantissa_field x ++ [BI_const_num (word f64_hidden_bit)] ++ [BI_binop T_i64 (Binop_i BOI_or)]).
  set (body := test ++ [BI_if (BT_valtype (Some (T_num T_i64))) yes [BI_const_num (word 0)]]).
  eapply (boxed_uint63_result hs s f m hp body); try eassumption.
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
  intros [_ W]. apply fixed_size_op_reduces; first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs as [|x [|y [|z tl]]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end.
  match goal with L : local_arg _ _ (FV ?a) _ |- _ =>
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
  expr_result hs s f (make_product glob_mem_ptr glob_tmp1 glob_tmp2) v budget.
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
  expr_result hs s f ((if up then primfloat_next_up_instrs else primfloat_next_down_instrs) glob_mem_ptr x)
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
  destruct (box_preserves_inv s f m sf mf hp budget (serialise_num z) Logic.eq_refl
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
  intros [_ W]. apply fixed_size_op_reduces; first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct up; destruct xs as [|x [|y [|z tl]]]; try discriminate; injection Hemit as <-;
    repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end;
    cbn in S; repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end; subst v;
    split; try (intros; apply subval_or_eq_fun_not_prim; discriminate).
  all: match goal with L : local_arg _ _ (FV ?a) _ |- _ =>
    destruct (float_local_inv _ _ _ _ _ _ Hm Hg Hb L) as [ad [w [Hi [B [Hw R]]]]] end.
  all: first [apply (neighbour_box hs s f m hp x w true budget)|apply (neighbour_box hs s f m hp x w false budget)];
    try assumption; [eapply raw_word_load; eassumption | eapply float_operand_reduce; eassumption |
      first [exact (neighbour_word_correct true _ _ R)|exact (neighbour_word_correct false _ _ R)]].
Qed.
End Simulation.
