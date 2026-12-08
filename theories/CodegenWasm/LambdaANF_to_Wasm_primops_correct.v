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
Import ListNotations.

Section StackInstructions.
Context `{ho : host}.
Local Open Scope N_scope.
Local Notation run hs sr fr code val :=
  (reduce_trans (hs,sr,fr,map AI_basic code) (hs,sr,fr,[AI_basic (BI_const_num val)])).
Lemma eval_bin_code hs sr fr a b t op va vb vr :
  run hs sr fr a va -> run hs sr fr b vb ->
  binop_typecheck va vb t op = true ->
  app_binop op va vb = Some vr ->
  run hs sr fr (a ++ b ++ [BI_binop t op]) vr.
Proof.
  intros Ha Hb Htype Hr. rewrite !map_app.
  eapply rt_trans. apply app_trans. exact Ha.
  eapply rt_trans with (y := (hs,sr,fr,[AI_basic (BI_const_num va); AI_basic (BI_const_num vb); AI_basic (BI_binop t op)])).
  - apply app_trans_const with (lconst := [AI_basic (BI_const_num va)])
      (es := map AI_basic b ++ [AI_basic (BI_binop t op)]) (es' := [AI_basic (BI_const_num vb); AI_basic (BI_binop t op)]); [reflexivity|].
    apply app_trans with (es := map AI_basic b) (es' := [AI_basic (BI_const_num vb)]) (les := [AI_basic (BI_binop t op)]). exact Hb.
  - apply rt_step. constructor. now apply rs_binop_success.
Qed.
Lemma eval_cvt_code hs sr fr a va vr t2 op t1 sx :
  run hs sr fr a va -> typeof_num va = t1 -> cvtop_valid t2 op t1 sx = true ->
  eval_cvt t2 op sx va = Some vr ->
  run hs sr fr (a ++ [BI_cvtop t2 op t1 sx]) vr.
Proof.
  intros Ha Ht Hv Hr. rewrite map_app.
  eapply rt_trans. apply app_trans. exact Ha.
  apply rt_step. constructor. now apply rs_convert_success.
Qed.
Lemma expr_global_set_reduce hs sr sr' fr code val idx :
  run hs sr fr code val ->
  supdate_glob sr (f_inst fr) idx (VAL_num val) = Some sr' ->
  reduce_trans (hs,sr,fr,map AI_basic (code ++ [BI_global_set idx])) (hs,sr',fr,[]).
Proof.
  intros He Hw. rewrite map_app. eapply rt_trans. apply app_trans. exact He.
  apply rt_step. now apply r_global_set'.
Qed.

Definition replace_memory (s : store_record) (m : meminst) :=
  upd_s_mem s (seq.set_nth m (s_mems s) 0 m).

Lemma box_eight_bytes hs sr fr m base code z t :
  length (serialise_num z) = 8%nat -> tnum_length t = 8%N ->
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z ->
  base+8 <= mem_length m ->
  run hs sr fr code z ->
  exists m' s',
    store m base 0 (serialise_num z) 8 = Some m' /\
    supdate_glob (replace_memory sr m') (f_inst fr) glob_mem_ptr
      (VAL_num (VAL_int32 (N_to_i32 (base+8)))) = Some s' /\
    reduce_trans (hs,sr,fr,map AI_basic (box_result glob_mem_ptr t code))
      (hs,s',fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))]) /\
    smem s' (f_inst fr) = Some m'.
Proof.
  intros Hz Ht Hi Hm Hg Hb Hspace Hcode.
  destruct (store m base 0 (serialise_num z) 8) as [m'|] eqn:Hw.
  2: { exfalso. apply (enough_space_to_store m base 0 (serialise_num z)); rewrite Hz; [lia|exact Hw]. }
  set (s1 := replace_memory sr m').
  assert (Hg1 : sglob_val s1 (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base)))) by exact Hg.
  assert (Hm1 : smem s1 (f_inst fr) = Some m').
  { unfold smem,s1,replace_memory. rewrite Hi. cbn. now destruct (s_mems sr). }
  assert (Hstore : smem_store sr (f_inst fr) (Wasm_int.N_of_uint i32m (N_to_i32 base))
    0 z t = Some s1).
  { replace (Wasm_int.N_of_uint i32m (N_to_i32 base)) with base by
      (cbn; rewrite Wasm_int.Int32.Z_mod_modulus_id by lia; now rewrite N2Z.id).
    unfold smem_store. unfold smem in Hm. rewrite Hi in Hm |- *. rewrite Hm.
    rewrite Ht. change (match store m base 0 (serialise_num z) 8 with
      | Some m'' => Some (replace_memory sr m'') | None => None end = Some s1). now rewrite Hw. }
  set (p := AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))).
  set (hp := AI_basic (BI_global_get glob_mem_ptr)).
  set (put := AI_basic (BI_store t None {|memarg_offset:=0; memarg_align:=2|})).
  set (vz := AI_basic (BI_const_num z)).
  set (eight := AI_basic (BI_const_num (VAL_int32 (N_to_i32 8)))).
  set (bump := AI_basic (BI_binop T_i32 (Binop_i BOI_add))).
  set (setp := AI_basic (BI_global_set glob_mem_ptr)).
  assert (Hadd : Wasm_int.Int32.iadd (N_to_i32 base) (N_to_i32 8) = N_to_i32 (base+8)).
  { unfold N_to_i32 at 3. rewrite N2Z.inj_add. unfold Wasm_int.Int32.iadd,Wasm_int.Int32.add. cbn.
    now rewrite Wasm_int.Int32.Z_mod_modulus_id by lia. }
  assert (W : exists s', supdate_glob s1 (f_inst fr) glob_mem_ptr
      (VAL_num (VAL_int32 (N_to_i32 (base+8)))) = Some s').
  { unfold sglob_val, sglob in Hg1. unfold supdate_glob. destruct (sglob_ind s1 (f_inst fr) glob_mem_ptr); try discriminate.
    cbn [option_bind]. unfold supdate_glob_s. destruct (lookup_N (s_globals s1) g);
      [eexists; reflexivity|discriminate]. }
  destruct W as [s' W]. exists m',s'. split; [reflexivity|]. split; [exact W|]. split.
  2: { rewrite <- (update_global_preserves_memory _ _ _ _ _ W). exact Hm1. }
  unfold box_result. rewrite map_cons, !map_app.
  set (tail := [put;hp;hp;eight;bump;setp]).
  eapply rt_trans with (y:=(hs,sr,fr,[p] ++ map AI_basic code ++ tail)).
  { apply rt_step. apply r_elimr with (es:=[hp]) (es':=[p]) (les:=map AI_basic code ++ tail). now apply r_global_get'. }
  eapply rt_trans with (y:=(hs,sr,fr,[p;vz] ++ tail)).
  { apply app_trans_const with (lconst:=[p]) (es:=map AI_basic code ++ tail) (es':=[vz] ++ tail); [reflexivity|].
    apply app_trans with (es:=map AI_basic code) (es':=[vz]) (les:=tail). exact Hcode. }
  eapply rt_trans with (y:=(hs,s1,fr,[hp;hp;eight;bump;setp])).
  { apply rt_step. apply r_elimr with (es:=[p;vz;put]) (es':=[]) (les:=[hp;hp;eight;bump;setp]).
    now apply r_store_success. }
  eapply rt_trans with (y:=(hs,s1,fr,[p;hp;eight;bump;setp])).
  { apply rt_step. apply r_elimr with (es:=[hp]) (es':=[p]) (les:=[hp;eight;bump;setp]). now apply r_global_get'. }
  apply app_trans_const with (lconst:=[p]) (es:=[hp;eight;bump;setp]) (es':=[]); [reflexivity|].
  eapply rt_trans with (y:=(hs,s1,fr,[p;eight;bump;setp])).
  { apply rt_step. apply r_elimr with (es:=[hp]) (es':=[p]) (les:=[eight;bump;setp]). now apply r_global_get'. }
  eapply rt_trans with (y:=(hs,s1,fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 (base+8))));setp])).
  { apply rt_step. apply r_elimr with (es:=[p;eight;bump]) (es':=[AI_basic (BI_const_num (VAL_int32 (N_to_i32 (base+8))))]) (les:=[setp]).
    rewrite <- Hadd. constructor. apply rs_binop_success; reflexivity. }
  apply rt_step. now apply r_global_set'.
Qed.
Lemma i32_if_expr hs s f (c : bool) test yes no value :
  run hs s f test (VAL_int32 (wasm_bool c)) ->
  run hs s f (if c then yes else no) (VAL_int32 value) ->
  run hs s f (test ++ [BI_if (BT_valtype (Some (T_num T_i32))) yes no]) (VAL_int32 value).
Proof.
  intros Htest Hbranch. rewrite map_app. eapply rt_trans. apply app_trans. exact Htest.
  eapply rt_trans with (y:=(hs,s,f,[AI_basic (BI_block (BT_valtype (Some (T_num T_i32))) (if c then yes else no))])).
  - destruct c; apply rt_step; apply r_simple; [apply rs_if_true; discriminate|apply rs_if_false; reflexivity].
  - eapply rt_trans with (y:=(hs,s,f,[AI_label 1 [] (map AI_basic (if c then yes else no))])).
    + apply rt_step. eapply r_block with (vs:=[]) (t1s:=[]) (t2s:=[T_num T_i32]); reflexivity.
    + eapply rt_trans with (y:=(hs,s,f,[AI_label 1 [] [AI_basic (BI_const_num (VAL_int32 value))]])).
      * pose proof (reduce_trans_label _ _ _ _ _ _ _ _ _
          (LH_rec [] 1 [] (LH_base [] []) []) Hbranch) as Hlabel.
        cbn in Hlabel. rewrite seq.cats0 in Hlabel. exact Hlabel.
      * apply rt_step. constructor. apply rs_label_const. reflexivity.
Qed.
Lemma i64_if_expr hs s f (c : bool) test yes no value :
  run hs s f test (VAL_int32 (wasm_bool c)) ->
  run hs s f (if c then yes else no) (VAL_int64 value) ->
  run hs s f (test ++ [BI_if (BT_valtype (Some (T_num T_i64))) yes no]) (VAL_int64 value).
Proof.
  intros Htest Hbranch. rewrite map_app. eapply rt_trans. apply app_trans. exact Htest.
  eapply rt_trans with (y:=(hs,s,f,[AI_basic (BI_block (BT_valtype (Some (T_num T_i64))) (if c then yes else no))])).
  - destruct c; apply rt_step; apply r_simple; [apply rs_if_true; discriminate|apply rs_if_false; reflexivity].
  - eapply rt_trans with (y:=(hs,s,f,[AI_label 1 [] (map AI_basic (if c then yes else no))])).
    + apply rt_step. eapply r_block with (vs:=[]) (t1s:=[]) (t2s:=[T_num T_i64]); reflexivity.
    + eapply rt_trans with (y:=(hs,s,f,[AI_label 1 [] [AI_basic (BI_const_num (VAL_int64 value))]])).
      * pose proof (reduce_trans_label _ _ _ _ _ _ _ _ _
          (LH_rec [] 1 [] (LH_base [] []) []) Hbranch) as Hlabel.
        cbn in Hlabel. rewrite seq.cats0 in Hlabel. exact Hlabel.
      * apply rt_step. constructor. apply rs_label_const. reflexivity.
Qed.
Lemma unsigned_lt_expr hs sr fr ca cb a b :
  (0 <= a < 2^64)%Z -> (0 <= b < 2^64)%Z ->
  run hs sr fr ca (VAL_int64 (Wasm_int.Int64.repr a)) ->
  run hs sr fr cb (VAL_int64 (Wasm_int.Int64.repr b)) ->
  run hs sr fr (ca ++ cb ++ [BI_relop T_i64 (Relop_i (ROI_lt SX_U))])
    (VAL_int32 (wasm_bool (Z.ltb a b))).
Proof.
  intros Ba Bb Ha Hb. rewrite !map_app.
  eapply rt_trans. apply app_trans. exact Ha.
  set (rel := AI_basic (BI_relop T_i64 (Relop_i (ROI_lt SX_U)))).
  set (va := AI_basic (BI_const_num (VAL_int64 (Wasm_int.Int64.repr a)))).
  set (vb := AI_basic (BI_const_num (VAL_int64 (Wasm_int.Int64.repr b)))).
  eapply rt_trans with (y:=(hs,sr,fr,[va;vb;rel])).
  - apply app_trans_const with (lconst:=[va]) (es:=map AI_basic cb ++ [rel])
        (es':=[vb;rel]); [reflexivity|]. apply app_trans with (es:=map AI_basic cb) (es':=[vb]) (les:=[rel]). exact Hb.
  - assert (E : app_relop (Relop_i (ROI_lt SX_U)) (VAL_int64 (Wasm_int.Int64.repr a))
       (VAL_int64 (Wasm_int.Int64.repr b)) = Z.ltb a b).
    { change ((if Coqlib.zlt (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr a)) (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr b))
               then true else false) = Z.ltb a b).
      rewrite !Wasm_int.Int64.unsigned_repr by (change Wasm_int.Int64.max_unsigned with 18446744073709551615%Z; lia).
      destruct (Coqlib.zlt a b); [symmetry; apply Z.ltb_lt|symmetry; apply Z.ltb_ge]; lia. }
    rewrite <- E. apply rt_step. constructor. apply rs_relop; reflexivity.
Qed.
End StackInstructions.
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

End Simulation.
