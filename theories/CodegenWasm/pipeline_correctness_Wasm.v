(** * End-to-end specification of the linear-memory Wasm backend

    The endpoint is the module produced immediately before binary printing
    in [compile_Wasm]. The result is communicated through globals, not the
    Wasm operand stack. Like [LambdaANF_Wasm_related], the specification
    permits the allocator to signal exhaustion. *)

From Stdlib Require Import List ZArith Uint63 ssreflect ssrbool.
From MetaRocq.Erasure Require Import EProgram.
From MetaRocq.Erasure Require Import EWellformed.
From CertiRocq Require Import LambdaANF.term LambdaANF.eval LambdaANF.bounds
  LambdaANF.identifiers LambdaANF.toplevel
  Compiler.pipeline_correctness Compiler.erasure_inductives
  CodegenWasm.toplevel_theorem CodegenWasm.LambdaANF_to_Wasm_primints_correct.
From MetaRocq.Utils Require Import utils.
From CertiRocq Require Import Common.Common Common.compM Common.Pipeline_utils
  Compiler.metarocq_pipeline Compiler.pipeline Compiler.erasure_values
  Codegen.pipeline_correctness_C
  CodegenWasm.LambdaANF_to_Wasm CodegenWasm.LambdaANF_to_Wasm_utils
  CodegenWasm.LambdaANF_to_Wasm_correct
  CodegenWasm.LambdaANF_to_Wasm_instantiation CodegenWasm.toplevel.
From Wasm Require Import datatypes numerics operations host opsem.
From MetaRocq.ErasurePlugin Require Import Erasure.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common anf_convert_env anf_cenv.
From CertiRocq.CodegenWasm Require Import LambdaANF_to_Wasm_restrictions constructor_checks fuel_to_bstep.
From Stdlib Require Import Lia.
Import ListNotations.

(** The verified frontend registers no primitive functions. Its fuel semantics
    still evaluates primitive literals, but has no evaluation rule for a
    primitive call. Thus we can instantiate the older cost semantics with
    an empty function map, independently of the constructor environment. *)
Lemma wasm_no_primitive_calls cenv penv :
  prim_funs_env_returns_no_funvalues (M.empty _) /\
  prim_funs_env_wellformed cenv penv (M.empty _).
Proof.
  split; red; intros;
    match goal with
    | H : M.get _ (M.empty _) = Some _ |- _ => rewrite M.gempty in H; discriminate
    end.
Qed.

Section Layout.
  Context `{ho : host}.
  Context (Σ : Ast.Env.global_env) (sr : store_record) (inst : moduleinst).

  (** Unlike a C block, a Wasm block starts with its constructor ordinal;
      its first field starts four bytes later. Primitive integers are boxed. *)
  Inductive wasm_layout : Ast.term -> Wasm_int.Int32.int -> Prop :=
  | layout_singleton ind u params a w :
      data_inductive Σ ind #|params| ->
      ctor_arities Σ ind = [1%nat] ->
      wasm_layout a w ->
      wasm_layout (Ast.mkApps (Ast.tConstruct ind 0 u) (params ++ [a])) w
  | layout_immediate ind c u params :
      data_inductive Σ ind #|params| ->
      nth_error (ctor_arities Σ ind) c = Some 0%nat ->
      wasm_layout (Ast.mkApps (Ast.tConstruct ind c u) params)
        (Wasm_int.Int32.repr (2 * constants_before Σ ind c + 1)%Z)
  | layout_fields ind c u params args addr m ws :
      data_inductive Σ ind #|params| ->
      ctor_arities Σ ind <> [1%nat] ->
      nth_error (ctor_arities Σ ind) c = Some #|args| -> args <> [] ->
      smem sr inst = Some m ->
      load_i32 m addr = Some (VAL_int32 (Wasm_int.Int32.repr (blocks_before Σ ind c))) ->
      (forall i w, nth_error ws i = Some w ->
         load_i32 m (addr + 4 + 4 * N.of_nat i)%N = Some (VAL_int32 w)) ->
      Forall2 wasm_layout args ws ->
      wasm_layout (Ast.mkApps (Ast.tConstruct ind c u) (params ++ args)) (N_to_i32 addr)
  | layout_int n m addr :
      smem sr inst = Some m ->
      load_i64 m addr = Some (VAL_int64 (Wasm_int.Int64.repr (Uint63.to_Z n))) ->
      wasm_layout (Ast.tInt n) (N_to_i32 addr)
  | layout_function v m addr ord idx ty fn :
      ~ data_value Σ v -> template_prim v = None ->
      smem sr inst = Some m ->
      load_i32 m addr = Some (VAL_int32 ord) ->
      load_i32 m (addr + 4)%N = Some (VAL_int32 (N_to_i32 idx)) ->
      nth_error (s_funcs sr) (N.to_nat idx) = Some (FC_func_native ty inst fn) ->
      wasm_layout v (N_to_i32 addr).
End Layout.

Section ValueProof.
  Context `{ho : host}.
  Context (ce : ctor_env) (fe : fname_env) (pe : prim_env) (sr : store_record) (inst : moduleinst).
  Local Notation represents := (fun v w => repr_val_LambdaANF_Wasm ce fe pe v sr inst w).

  Lemma wasm_fields_words vs addr m :
    smem sr inst = Some m ->
    repr_val_constr_args_LambdaANF_Wasm ce fe pe vs sr inst addr ->
    exists ws, Forall2 represents vs ws /\
      forall i w, nth_error ws i = Some w ->
        load_i32 m (addr + 4 * N.of_nat i)%N = Some (VAL_int32 (wasm_value_to_i32 w)).
  Proof.
    intros hm hf. remember sr as s. remember inst as ins.
    induction hf; subst.
    - exists []. split; [constructor|]. intros [] ?; discriminate.
    - assert (m0 = m) by congruence. subst m0.
      destruct (IHhf eq_refl eq_refl hm) as (ws & hrs & hloads).
      exists (wal :: ws). split; [constructor; assumption|].
      intros [|i] w hi; simpl in hi.
      + injection hi as <-. replace (addr + 4 * N.of_nat 0)%N with addr by lia. assumption.
      + rewrite -(hloads _ _ hi). f_equal. lia.
  Qed.
Lemma wasm_vrel_layout {efl : EEnvFlags} (p : Ast.Env.program) Σe :
  (forall kn sh, erased_shape Σe kn = Some sh -> template_shape p.1 kn = Some sh) ->
  wf_glob Σe ->
  cenv_extends (top_cenv default_ctor_tag default_ind_tag (inductive_env_east Σe)) ce ->
  forall v t, vrel p.1 (form_unboxed p.1) (headed head_fun) v t ->
  forall v_tgt w,
    obs_val (top_tgm default_ctor_tag default_ind_tag (inductive_env_east Σe)) t v_tgt ->
    represents v_tgt w ->
    wasm_layout p.1 sr inst v (wasm_value_to_i32 w).
Proof.
  intros hshape hwfg hext.
  apply (vrel_ind' p.1 (form_unboxed p.1) (headed head_fun) (fun v t => forall v_tgt w,
    obs_val (top_tgm default_ctor_tag default_ind_tag (inductive_env_east Σe)) t v_tgt ->
    represents v_tgt w -> wasm_layout p.1 sr inst v (wasm_value_to_i32 w))).
  - (* A constructor of a data type *)
    intros ind c u params args ts t hd ha hargs IH hf v_tgt w hobs hrepr.
    have hlen := Forall2_length hargs.
    destruct hf as [[h1 ->] | [hn1 ->]];
      change (ind_arities p.1 ind) with (ctor_arities p.1 ind) in *.
    + (* Unboxed: the C value is that of the argument *)
      rewrite h1 in ha.
      destruct args as [|a [|]]; cbn in hlen; try discriminate.
      destruct c as [|[|c]]; cbn in ha; try discriminate.
      inversion IH as [|? ? ? ? hP _]; subst.
      apply layout_singleton; [exact hd|exact h1|exact (hP v_tgt w hobs hrepr)].
    + (* A constant or a block *)
      inversion hobs as [? ? ? tag vs htag hvs| ? ? ? ? ? ? hfun| ? ? ? ? ? ? ? hfun|]; subst;
        [|destruct hfun..].
      have hlenv := Forall2_length hvs.
      (* Its arity and its ordinal in the constructor table *)
      destruct (convert_env_ctor _ _ _ _ _ _ (wf_env_inductive _ hwfg) htag)
        as (pack & ity & k & info & hpack & hity & hk & hinfo & harity & hord).
      apply hext in hinfo.
      destruct (lookup_env_east_inductive _ _ _ hwfg hpack) as (mdecl & hlook & ->).
      rewrite /AstCommon.ibodies_itypPack nth_error_map in hity.
      destruct (nth_error (EAst.ind_bodies mdecl) (inductive_ind ind)) as [b|] eqn:hb;
        [|discriminate].
      injection hity as <-. rewrite ityp_arities_ibody in hk hord.
      have harities : ctor_arities p.1 ind = map EAst.cstr_nargs (EAst.ind_ctors b).
      { rewrite (ctor_arities_erased _ _ _ _ hshape hlook) hb. reflexivity. }
      rewrite harities in ha. rewrite ha in hk. injection hk as <-.
      inversion hrepr; subst.
      * destruct args; [|cbn in hlen, hlenv; lia]. rewrite app_nil_r.
        match goal with H : get_ctor_ord _ _ = _ |- _ => rewrite /get_ctor_ord hinfo in H; injection H as <- end.
        have hl := layout_immediate p.1 sr inst ind c u params hd ltac:(now rewrite harities).
        move: hl. cbn [wasm_value_to_i32 wasm_value_to_u32]. rewrite hord /constants_before harities /ordinal_after. cbn [length Nat.eqb]. intros hl. unfold wasm_value_to_i32, wasm_value_to_u32. rewrite Nat.eqb_refl. match goal with |- wasm_layout _ _ _ _ (Wasm_int.Int32.repr ?a) => match type of hl with wasm_layout _ _ _ _ (Wasm_int.Int32.repr ?b) => replace a with b by lia; exact hl end end.
      * match goal with H : get_ctor_ord _ _ = _ |- _ => rewrite /get_ctor_ord hinfo in H; injection H as <- end.
        unfold get_ctor_arity in H4. rewrite hinfo in H4. destruct info; cbn in H4, harity, hord. injection H4 as <-.
        have hne : #|args| <> 0 by lia.
        match goal with F : repr_val_constr_args_LambdaANF_Wasm _ _ _ _ _ _ _, HM : smem _ _ = Some _ |- _ =>
          destruct (wasm_fields_words _ _ _ HM F) as (ws & hrs & hloads) end.
        eapply layout_fields with (ws := map wasm_value_to_i32 ws); try eassumption.
        -- now rewrite harities.
        -- intros ->. exact (hne eq_refl).
        -- match goal with H : load_i32 _ _ = _ |- _ => rewrite H end.
           rewrite /nat_to_i32 hord /blocks_before harities /ordinal_after.
           have -> : Nat.eqb #|args| 0 = false by apply Nat.eqb_neq.
           cbn [term.ctor_ordinal]. repeat f_equal; lia.
        -- intros i w hi. rewrite nth_error_map in hi.
           destruct (nth_error ws i) eqn:hw; [|discriminate]. injection hi as <-.
           cbn [wasm_value_to_u32]. replace (addr + 4 + 4 * N.of_nat i)%N with (4 + addr + 4 * N.of_nat i)%N by lia. exact (hloads _ _ hw).
        -- clear -IH hvs hrs.
           induction IH as [|a t0 args ts hP _ IHl] in vs, ws, hvs, hrs |- *.
           ++ inversion hvs; subst. inversion hrs; subst. constructor.
           ++ inversion hvs; subst. inversion hrs; subst. constructor; eauto.
  - intros v p0 hp va w hobs hr. rewrite (obs_val_prim_inv _ _ p0 _ hobs eq_refl) in hr.
    inversion hr; subst. destruct v; cbn in hp; try discriminate.
    have -> : i = n by exact (f_equal (fun o : option primitive_value => match o with Some (existT AstCommon.primInt x) => x | _ => i end) hp). eapply layout_int; eassumption.
  - intros v t hnd hnp ho' va w hobs hr.
    destruct (obs_val_headed_fun _ _ _ hobs ho') as (clo & rho & fds & f & vs & -> & _).
    inversion hr; subst.
    match goal with F : repr_val_constr_args_LambdaANF_Wasm _ _ _ (_ :: _) _ _ _ |- _ => inversion F; subst end.
    match goal with F : repr_val_LambdaANF_Wasm _ _ _ (Vfun _ _ _) _ _ _ |- _ => inversion F; subst end.
    assert (m0 = m) by congruence. subst m0.
    eapply layout_function with (addr := addr); try eassumption.
    match goal with H : load_i32 _ (4 + _)%N = _ |- _ => rewrite N.add_comm; exact H end.
Qed.
End ValueProof.

Section Specification.
  Context `{ho : host}.
  Context (o : Options) (p : Ast.Env.program)
    (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
    (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o)).

  Lemma wasm_compile_inv md log :
    Pipeline_utils.prims o = [] ->
    run_pipeline _ _ o p (fun _ => pipeline_Wasm o p hwt hmap) =
      (compM.Ret md, log) ->
    exists w r w' w'',
      runState (CertiRocq_pipeline next_id [] false o p hwt hmap) o w =
        (compM.Ret r, w') /\
      runState (compile_LambdaANF_to_Wasm [] r) o w' = (compM.Ret md, w'').
  Proof.
    intros hprims hcomp. unfold run_pipeline in hcomp.
    destruct (runState (pipeline_Wasm o p hwt hmap) o _) as [res cinfo] eqn:hrun.
    injection hcomp as -> _. unfold pipeline_Wasm, register_prims in hrun.
    cbv beta iota zeta delta [Monad.bind Monad.ret compM.MonadErrorT compM.MonadState
      compM.ask compM.get compM.put Pipeline_utils.ret compM.runState compM.compM
      compM.errorT Pipeline_utils.get_options] in hrun.
    rewrite hprims in hrun. cbn [pick_prim_ident] in hrun.
    destruct (CertiRocq_pipeline next_id [] false o p hwt hmap) as [rcp] eqn:hcp.
    cbv beta iota zeta in hrun.
    destruct (rcp o (Build_CompInfo [] [] [])) as [[|r] w'] eqn:h1;
      [cbv beta iota zeta in hrun; discriminate|].
    cbv beta iota zeta in hrun.
    destruct (compile_LambdaANF_to_Wasm [] r) as [rcg] eqn:hcg.
    exists (Build_CompInfo [] [] []), r, w', cinfo. split; [exact h1|].
    rewrite hcg. exact hrun.
  Qed.

  Lemma wasm_pipeline_exec w r w' w'' md v_anf c t hs :
    direct o = true ->
    runState (CertiRocq_pipeline next_id [] false o p hwt hmap) o w =
      (compM.Ret r, w') ->
    runState (compile_LambdaANF_to_Wasm [] r) o w' = (compM.Ret md, w'') ->
    @bstep_fuel (anf_cenv r) nat fuel_res (nat * nat) trace_res (anf_env r)
      (anf_exp r) c (Res v_anf) t ->
    exists sr fr sr' fenv penv,
      instantiate' md hs sr fr /\
      reduce_trans (hs, sr, Build_frame [] (f_inst fr), [AI_basic (BI_call main_function_idx)])
                   (hs, sr', Build_frame [] (f_inst fr), []) /\
      result_val_LambdaANF_Wasm (anf_cenv r) fenv penv v_anf sr' (f_inst fr).
  Proof.
    intros hd hfront hback hstep.
    destruct (CertiRocq_pipeline_scoping _ _ _ _ _ _ _ _ _ hd hfront)
      as (henv & hclosed & huniq & _).
    rewrite henv in hstep.
    destruct (fuel_to_bstep_e _ _ _ _ _ _ hstep) as [n he].
    destruct r as [[[[[[[[pr penv] ce] ct] it] names] fs] rho] e].
    cbn [anf_exp anf_cenv] in *.
    unfold compile_LambdaANF_to_Wasm, Pipeline_utils.LiftErrorLogCertiRocqTrans,
      Pipeline_utils.timePhase_opt, AstCommon.timePhase, LambdaANF_to_Wasm_Wrapper in hback.
    cbv beta iota zeta delta [Monad.bind Monad.ret compM.MonadErrorT compM.MonadState
      compM.ask compM.get compM.put Pipeline_utils.ret compM.runState compM.compM
      compM.errorT Pipeline_utils.debug_msg Pipeline_utils.get_options] in hback.
    set (e' := ensure_top_level_Efun e) in *.
    destruct w'. destruct (arities_ok ce e') eqn:ha, (ordinals_ok ce) eqn:ho';
      cbn [negb] in hback;
      try solve [destruct (debug o), (Pipeline_utils.time o); discriminate].
    destruct (LambdaANF_to_Wasm (add_prim_names [] names) ce penv e')
      as [err|[[md' fe] le]] eqn:hc;
      [destruct (debug o), (Pipeline_utils.time o); discriminate|].
    assert (md' = md) by (destruct (debug o), (Pipeline_utils.time o); congruence). subst md'.
    have wrap : e' = e \/ e' = Efun Fnil e by (destruct e; cbn; auto).
    have U : unique_bindings e'.
    { destruct wrap as [E|E]; rewrite E; auto. constructor; [exact huniq|constructor|].
      constructor. intros z Hz. inversion Hz as [z0 Ha Hb]. inversion Hb. }
    have C : ~ exists x, occurs_free e' x.
    { intros [x H]. destruct wrap as [E|E]; rewrite E in H.
      - pose proof ((proj1 hclosed) _ H) as contra. inversion contra.
      - inversion H; subst; try match goal with F : occurs_free_fundefs Fnil _ |- _ => inversion F end.
        match goal with F : occurs_free _ _ |- _ =>
          pose proof ((proj1 hclosed) _ F) as contra; inversion contra end. }
    have Ev : bstep_e (M.empty _) ce (M.empty _) e' v_anf n.
    { destruct wrap as [E|E]; rewrite E; [exact he|now constructor]. }
    destruct (wasm_no_primitive_calls ce penv) as [hn hf].
    destruct (LambdaANF_Wasm_related ce (add_prim_names [] names) penv
      v_anf e' n hs md fe le (M.empty _) hn hf (arities_ok_sound _ _ ha)
      (ordinals_ok_sound _ ho') U C Ev hc) as (sr & fr & hi & sr' & hm & hr).
    exists sr, fr, sr', fe, penv. auto.
  Qed.

  Lemma wasm_source_layout w r w' v v_er v_anf fenv penv sr inst word :
    verified_options o ->
    runState (CertiRocq_pipeline next_id [] false o p hwt hmap) o w =
      (compM.Ret r, w') ->
    TemplateProgram.eval_template_program p v ->
    eval_eprogram final_wcbv_flags (erased_program o p hwt hmap) v_er ->
    obs_val (erased_tag_map o p hwt hmap) v_er v_anf ->
    repr_val_LambdaANF_Wasm (anf_cenv r) fenv penv v_anf sr inst word ->
    wasm_layout p.1 sr inst v (wasm_value_to_i32 word).
  Proof.
    intros [hd [_ [hi [ht hu]]]] hrun hev her hobs hr.
    destruct (erased_value o p hwt hmap v ht hu hi hev) as (ve & he & hv).
    destruct her as [her], he as [he].
    have eq := EWcbvEval.eval_deterministic her he. subst ve.
    exact (wasm_vrel_layout _ _ _ _ _ p (erased_program o p hwt hmap).1
      (fun kn sh => erased_program_shape o p hwt hmap kn sh ht hu hi)
      (proj1 (CertiRocq_pipeline_wf _ _ _ _ _ _ _ _ _ hd hrun))
      (CertiRocq_pipeline_cenv _ _ _ _ _ _ _ _ _ hd hrun) _ _ hv _ _ hobs hr).
  Qed.

  (** Wasm counterpart of [CertiRocq_C_correct]. Both ends of the value
      relation are observable without naming an intermediate program. *)
  Theorem CertiRocq_Wasm_correct md log v :
      verified_options o ->
      run_pipeline _ _ o p (fun _ => pipeline_Wasm o p hwt hmap) =
        (compM.Ret md, log) ->
      TemplateProgram.eval_template_program p v ->
      forall hs, exists sr fr sr',
        instantiate' md hs sr fr /\
        reduce_trans
          (hs, sr, Build_frame [] (f_inst fr), [AI_basic (BI_call main_function_idx)])
          (hs, sr', Build_frame [] (f_inst fr), []) /\
        ((exists w,
            sglob_val sr' (f_inst fr) glob_out_of_mem = Some (VAL_num (nat_to_value 0)) /\
            sglob_val sr' (f_inst fr) glob_result = Some (VAL_num (VAL_int32 w)) /\
            wasm_layout p.1 sr' (f_inst fr) v w) \/
         sglob_val sr' (f_inst fr) glob_out_of_mem = Some (VAL_num (nat_to_value 1))).
  Proof.
    intros hopts hcomp hev hs.
    destruct (wasm_compile_inv _ _ (proj1 (proj2 hopts)) hcomp)
      as (w & r & w' & w'' & hfront & hback).
    destruct (CertiRocq_pipeline_correct next_id false o p w w' r hwt hmap
                (proj1 hopts) hfront v hev)
      as (v_er & v_anf & c & t & _ & her & hanf & hobs).
    destruct (wasm_pipeline_exec _ _ _ _ _ _ _ _ hs (proj1 hopts) hfront hback hanf)
      as (sr & fr & sr' & fenv & penv & hi & hmain & hresult).
    exists sr, fr, sr'. split; [exact hi|]. split; [exact hmain|].
    destruct hresult as [(w32 & word & hres & <- & hrepr & hflag)|hoom].
    - left. eexists. split; [exact hflag|]. split; [exact hres|].
      eapply wasm_source_layout; eassumption.
    - right. exact hoom.
  Qed.
End Specification.
