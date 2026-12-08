From Stdlib Require Import
  Lists.ListDec
  ZArith Lia List.

From CertiRocq Require Import
  LambdaANF.Ensembles_util
  LambdaANF.term
  LambdaANF.term_util
  LambdaANF.eval
  LambdaANF.identifiers
  CodegenWasm.LambdaANF_to_Wasm
  CodegenWasm.LambdaANF_to_Wasm_utils
  CodegenWasm.LambdaANF_to_Wasm_correct
  CodegenWasm.LambdaANF_to_Wasm_primfloats_correct
  CodegenWasm.LambdaANF_to_Wasm_primops_correct
  CodegenWasm.LambdaANF_to_Wasm_primstrings_correct
  CodegenWasm.LambdaANF_to_Wasm_primints_correct
  CodegenWasm.LambdaANF_to_Wasm_instantiation
  CodegenWasm.LambdaANF_to_Wasm_restrictions.

From Wasm Require Import
  opsem.

Import Lia.
Import Relations.Relation_Operators.
Import ssreflect eqtype.
Import LambdaANF.term compM.
Import ListNotations.
Import seq.

From compcert Require Import
  Coqlib
  lib.Integers common.Memory.
From CertiRocq Require Import LambdaANF.term
  LambdaANF.eval
  LambdaANF.term_util
  LambdaANF.List_util
  LambdaANF.Ensembles_util
  LambdaANF.identifiers
  LambdaANF.shrink_cps_corresp
  Libraries.maps_util
  CodegenWasm.LambdaANF_to_Wasm
  CodegenWasm.LambdaANF_to_Wasm_utils
  CodegenWasm.LambdaANF_to_Wasm_restrictions
  CodegenWasm.LambdaANF_to_Wasm_primints.
From MetaRocq Require Import Common.Kernames.
From Stdlib Require Import
  Program.Program Sets.Ensembles
  Logic.Decidable Lists.ListDec
  Relations.Relations Relations.Relation_Operators Lia
  EqdepFacts
  List Nnat Uint63.
From Wasm Require Import
  datatypes operations host opsem
  type_preservation properties common numerics.
Module LiteralSimulation.
Import LambdaANF_to_Wasm_correct.
Import ssreflect eqtype ssrbool eqtype.
Import LambdaANF.toplevel LambdaANF.term compM.
Import bytestring.
Import ExtLib.Structures.Monad MonadNotation.
Import ListNotations SigTNotations.
Import seq.
Import Wasm_int.

(* Avoid unfolding during proofs *)
Opaque Uint63.to_Z.

Section MAIN.

Variable cenv : LambdaANF.term.ctor_env.
Variable fenv : CodegenWasm.LambdaANF_to_Wasm.fname_env.
Variable penv : LambdaANF.toplevel.prim_env.

Let repr_expr_LambdaANF_Wasm := @repr_expr_LambdaANF_Wasm cenv fenv penv.
Let repr_funvar := @repr_funvar fenv.

Context `{ho : host}.
Lemma bs_wasm_related_Eprim_val : forall pfs fds,
  bs_wasm_assumptions cenv fenv penv pfs fds ->
  forall (rho' rho : eval.env) (x : term.var) p (e : exp) (v : term.val) (c : nat),
    M.set x (Vprim p) rho = rho' ->
    bstep_e pfs cenv rho' e v c ->
    bs_wasm_related cenv fenv penv fds rho' e v ->
    bs_wasm_related cenv fenv penv fds rho (Eprim_val x p e) v.
Proof with eauto.
  intros pfs fds [HprimOpReduce [HcenvRestr [HprimFunsRet [HfenvWf HfdsRestr]]]]
    rho' rho x p e v c H Hev IHHev.
  intros Hnodup HfenvRho HeRestr Hunbound.
  intros k fAny mem lh lenv HlenvInjective HenvsDisjoint state sr fr instructions
         Hfds HlocInBound Hinv HmemAvail Hrepr_e HrelE.
    { inv Hrepr_e.
      (* Prepare the memory reservation. *)
      have I := Hinv. destruct I as [_[_[_[Hgmp_w[_[Hmut[_[_[_[HfnsBound[_[_[_[_ [HfuncGrow HfuncsId]]]]]]]]]]]]]]].
      assert (HpageSize : (32 < page_size)%N). { unfold page_size. lia. }

      destruct (i32_glob_implies_i32_val _ _ _ (gmp_i32_glob cenv fenv penv) Hgmp_w Hmut) as [g' Hgmp].
      destruct (i32_exists_N g') as [gmp [-> HgmpBound]].

      have Hgrowmem := (memory_grow_reduce cenv fenv penv) state sr _ _ _ _ _ _ HpageSize HmemAvail H8 Hinv Hgmp HgmpBound.
      destruct Hgrowmem as [[s' [Hred [Hsfuncs [HvalPreserved [Hinv' Henoughmem]]]]]
                            | HRedRet].
      { (* Successfully grow memory if necessary *)
        (* invariants after reducing grow *)
        have I := Hinv'. destruct I as [_ [_ [_ [_ [_ [_ [Hlinmem _]]]]]]].
        destruct Hlinmem as [Hmem1 [m [Hmem2 [size [<- [Hmem4 Hmem5]]]]]].
        have HenoughM := Henoughmem _ Hmem2. destruct HenoughM as [Hgmp' HenoughM]. clear Henoughmem.
        assert ((Z.of_N gmp < Wasm_int.Int32.modulus)%Z). {
          apply mem_length_upper_bound in Hmem5. cbn in Hmem5. simpl_modulus. cbn. lia. }

        (* There exists memory containing the new value *)
        assert (exists mem, store m (Wasm_int.N_of_uint i32m (N_to_i32 gmp)) 0%N
                                    (serialise_num (VAL_int64 v0)) 8 = Some mem)
            as [m_after_store Hm_after_store].
        { apply notNone_Some. apply enough_space_to_store. cbn.
          rewrite length_serialise_num_i64.
          rewrite Wasm_int.Int32.Z_mod_modulus_id; lia. }

        remember (upd_s_mem s' (set_nth m_after_store s'.(s_mems) 0 m_after_store)) as s_prim.
        assert (HmStore: smem_store s' (f_inst fr) (Wasm_int.N_of_uint i32m (N_to_i32 gmp))
                         0%N (VAL_int64 v0) T_i64 = Some s_prim).
        { subst s_prim.
          unfold smem_store. rewrite Hmem1. cbn.
          unfold smem in Hmem2. rewrite Hmem1 in Hmem2. destruct (s_mems s')=>//.
          injection Hmem2 as ->. now rewrite Hm_after_store. }

        assert (HgmpPreserved: sglob_val s_prim (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 gmp)))). {
          subst s_prim.
          unfold upd_s_mem, sglob_val, sglob. cbn.
          unfold sglob_val, sglob in Hgmp'. cbn in Hgmp'.
          now destruct (inst_globals (f_inst fr)).
        }

        assert (Hgmp_v_mult_two: exists n, (gmp = 2 * n)%N). {
          destruct Hinv' as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hgmp_mult_two]]]]]]]]]]]]].
          eapply Hgmp_mult_two; try eassumption; try lia.
        }

        assert (HmemLengthPreserved: mem_length m = mem_length m_after_store). {
          apply store_length in Hm_after_store. congruence. }

        assert (HmemPreserved: smem s_prim (f_inst fr) = Some m_after_store). {
          subst s_prim. cbn.
          unfold smem. rewrite Hmem1. cbn. by destruct (s_mems s').
        }

        assert (Hinv_prim : INV fenv s_prim fr). {
          subst.
          assert (mem_length m = mem_length m_after_store). {
            apply store_length in Hm_after_store. congruence. }
          apply store_lim_max in Hm_after_store.
          eapply (update_mem_preserves_INV cenv fenv penv) with (m':=m_after_store); eauto; first lia.
          congruence. exists (mem_size m). split; auto. now unfold mem_size. }

        remember ({|f_locs := set_nth (VAL_num (VAL_int32 (N_to_i32 gmp))) (f_locs fr) (N.to_nat x') (VAL_num (VAL_int32 (N_to_i32 gmp)));
                    f_inst := f_inst fr|}) as f_before_IH.

        have I := Hinv_prim. destruct I as [_ [_ [_ [Hgmp_w' _]]]].

        (* New store with gmp incremented by 8 *)
        destruct (Hgmp_w' (VAL_int32 (Wasm_int.Int32.iadd (N_to_i32 gmp) (N_to_i32 8)))) as [s_before_IH Hs_before_IH].
        edestruct i32_exists_N as [gmp' [HgmpEq HgmpBound']].
        erewrite HgmpEq in Hs_before_IH.
        assert (gmp' = gmp + 8)%N. {
          inversion HgmpEq.
          repeat rewrite Wasm_int.Int32.Z_mod_modulus_id in H1; try lia.
          unfold store in Hm_after_store.
          destruct ((Wasm_int.N_of_uint i32m (N_to_i32 gmp) + 0 + N.of_nat 8
                     <=? mem_length m)%N) eqn:Har. 2: by now inv Har.
          apply N.leb_le in Har. cbn in Har.
          simpl_eq.
          apply mem_length_upper_bound in Hmem5. cbn in Hmem5.
          simpl_modulus. cbn. simpl_eq. rewrite Wasm_int.Int32.Z_mod_modulus_id; lia. }
        subst gmp'.

        assert (Hinv_before_IH : INV fenv s_before_IH f_before_IH). {
          assert (INV fenv s_prim f_before_IH). { eapply (update_local_preserves_INV cenv fenv penv); eauto. }
          eapply (update_global_preserves_INV cenv fenv penv) with (i:=glob_mem_ptr) (num:=(VAL_int32 (N_to_i32 (gmp + 8)))); eauto.
          left. split. apply (gmp_i32_glob cenv fenv penv). now cbn.
          discriminate.
          now subst f_before_IH.
          { move => _.
            intros n [Heqn Hboundn].
            assert ((8 + 8 < Z.of_N page_size)%Z). { unfold page_size. lia. }
            replace n with (gmp + 8)%N.
            lia.
            inv Heqn. now simpl_eq. }
          { move => _.
            intros n [Heqn Hboundn].
            destruct Hgmp_v_mult_two as [n' Hn'].
            replace n with (gmp + 8)%N.
            exists (n' + 4)%N. lia.
            inv Heqn. now simpl_eq. }
          subst f_before_IH. by apply Hs_before_IH.
        }

        assert (HmemAvail_before_IH : min_available_memory s_before_IH (f_inst f_before_IH) mem'). {
          intros ?? Hmem Hgmp'' HgmpBound''.
          subst f_before_IH.
          have Hm := Hs_before_IH. apply update_global_preserves_memory in Hm.
          apply update_global_get_same in Hs_before_IH.
          rewrite Hs_before_IH in Hgmp''.
          inversion Hgmp''. simpl_eq. subst gmp0.
          apply store_length in Hm_after_store.
          rewrite -Hm in Hmem. solve_eq m0 m_after_store.
          lia.
        }

        assert (HmemPreserved': smem s_before_IH (f_inst fr) = Some m_after_store). {
          subst s_prim. cbn.
          apply update_global_preserves_memory in Hs_before_IH. rewrite -Hs_before_IH. cbn.
          by destruct (s_mems s'). }

        assert (HlocInBound' : forall (var : positive) (varIdx : localidx),
                   @repr_var lenv var varIdx -> N.to_nat varIdx < length (f_locs f_before_IH)). {
          intros ?? Hvar. subst f_before_IH. cbn.
          rewrite length_is_size size_set_nth maxn_nat_max -length_is_size.
          apply HlocInBound in Hvar, H3. lia.
        }

        assert (Hnodup' : NoDup (collect_local_variables e ++ collect_function_vars (Efun fds e)) ). {
          cbn in Hnodup. apply NoDup_cons_iff in Hnodup. now destruct Hnodup.
        }

        assert (HfenvRho' :  forall (a : positive) (v : val),
                   (map_util.M.set x (Vprim p) rho) ! a = Some v -> find_def a fds <> None -> v = Vfun (M.empty val) fds a). {
          intros. apply HfenvRho; auto. rewrite M.gso in H0. assumption.
          intro. subst a. apply notNone_Some in H1. apply HfenvWf in H1. destruct H1. inv H0.
          destruct HenvsDisjoint as [Hd1 Hd2]. apply Hd2 in H2.
          inv H3. rewrite H2 in H0. inv H0.
        }

        assert (HeRestr' : expression_restricted cenv e) by now inv HeRestr.

        assert (Hunbound' : forall x0 : var, In x0 (collect_local_variables e) -> (map_util.M.set x (Vprim p) rho) ! x0 = None). {
          intros.
          apply NoDup_app_remove_r in Hnodup.
          cbn in Hnodup.
          apply NoDup_cons_iff in Hnodup.
          rewrite M.gso.
          apply Hunbound.
          unfold collect_local_variables.
          cbn.
          fold collect_local_variables.
          right. assumption.
          destruct Hnodup as [Hx _ ].
          unfold not. unfold not in Hx. intros Heq. subst x.
          apply Hx in H0. contradiction.
        }

        (* Equivalence of store functions *)
        assert (HfsEq1: s_funcs s' = s_funcs s_prim) by now subst.
        assert (HfsEq2: s_funcs s_prim = s_funcs s_before_IH) by now apply update_global_preserves_funcs in Hs_before_IH.
        assert (HfsEq3: s_funcs s' = s_funcs s_before_IH) by now subst.
        assert (HfsEq4: s_funcs sr = s_funcs s_before_IH) by now subst.
        assert (Hfds' : (fds_translated_correctly cenv fenv penv) fds s_before_IH (f_inst f_before_IH)). {
          intros ???? Hfd. subst f_before_IH. cbn.
          apply Hfds in Hfd as [fidx' [Ha Hv]]. exists fidx'.
          split=>//.
          eapply (val_relation_func_depends_on_funcs cenv fenv penv); eauto. }

        assert (Hvalue : repr_val_LambdaANF_Wasm cenv fenv penv (Vprim p) s_before_IH (f_inst f_before_IH) (Val_ptr gmp)). {
          assert (Hload : load_i64 m_after_store gmp = Some (VAL_int64 v0)). {
            apply store_load_i64 in Hm_after_store; auto.
            assert (wasm_deserialise (serialise_num (VAL_int64 v0)) T_i64 = VAL_int64 v0)
                by now apply deserialise_serialise.

            rewrite H0 in Hm_after_store.
            replace (Wasm_int.N_of_uint i32m (N_to_i32 gmp)) with gmp in Hm_after_store.
            assumption.
            cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id; lia.
          }
          destruct p as [tag payload]. destruct tag; cbn in H7; try discriminate;
            injection H7 as Hbits; rewrite <- Hbits in Hload;
            [eapply (Rprim_v cenv fenv penv) with (gmp := (gmp + 8)%N) (m := m_after_store)
            |eapply (Rfloat_v cenv fenv penv) with (gmp := (gmp + 8)%N) (m := m_after_store)];
            try subst f_before_IH; eauto using literal_represents_primfloat; try lia;
            now apply update_global_get_same with (sr:=s_prim).
        }

        assert (HmemLengthBound: (Z.of_N (mem_length m) < Wasm_int.Int32.modulus)%Z). {
          apply mem_length_upper_bound in Hmem5. simpl_modulus_in Hmem5. cbn in Hmem5.
          simpl_modulus. cbn. lia.
        }

        (* Before the continuation, the gmp global contains the old gmp value incremented by 8 *)
        assert (HglobalUpdatedGmp: sglob_val s_before_IH (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 (gmp + 8)))))
            by now apply update_global_get_same with (sr:=s_prim) (sr':=s_before_IH).

        (* All values in memory below the gmp are preserved *)
        assert (HvalsInMemPreserved: forall a, (a + 4 <= gmp)%N -> load_i32 m a = load_i32 m_after_store a). {
          intros a Ha.
          assert (Hex: exists v, load_i32 m a = Some v). {
            apply enough_space_to_load. lia. }
          destruct Hex as [v' Hv'].
          rewrite Hv'. symmetry.
          apply (load_store_load_i32' m m_after_store a (Wasm_int.N_of_uint i32m (N_to_i32 gmp)) v' (serialise_num (VAL_int64 v0))); auto.
          cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id; lia.
        }

        assert (HvalsInMemPreserved': forall a, (a + 8 <= gmp)%N -> load_i64 m a = load_i64 m_after_store a). {
          intros a Ha.
          assert (Hex: exists v, load_i64 m a = Some v). {
            apply enough_space_to_load_i64. lia. }
          destruct Hex as [v' Hv'].
          rewrite Hv'. symmetry.
          apply (load_store_load_i64' m m_after_store a (Wasm_int.N_of_uint i32m (N_to_i32 gmp)) v' (serialise_num (VAL_int64 v0))); auto.
          cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id; lia.
        }

        assert (HrelE' : rel_env_LambdaANF_Wasm cenv fenv penv (lenv:=lenv) e (map_util.M.set x (Vprim p) rho) s_before_IH f_before_IH fds). {
          have Hl := HlocInBound _ _ H3.
          apply nth_error_Some in Hl.
          apply notNone_Some in Hl. destruct Hl as [? Hlx].
          unfold rel_env_LambdaANF_Wasm.
          destruct HrelE as [Hfun1 [Hfun2 Hvar]].
          split.
          { (* funs1 *)
            intros. destruct (var_dec x x1).
            { (* x = x1 *)
              subst x1. rewrite M.gss in H0. inv H0.
              assert (~ subval_or_eq (Vfun rho' fds' f) (Vprim p)). { apply subval_or_eq_fun_not_prim. intros. congruence. }
              contradiction.
            }
            { (* x <> x1 *) rewrite M.gso in H0; eauto. }
          } split.
          { intros ? Hnfd. apply Hfun2 in Hnfd.
            destruct Hnfd as [i [Htrans Hval]].
            exists i. split. assumption.
            eapply (val_relation_func_depends_on_funcs cenv fenv penv). eassumption.
            subst f_before_IH. assumption.
          }
          {
            intros. destruct (var_dec x x1).
            { (* x = x1 *)
              subst x1. exists (Vprim p), (Val_ptr gmp).
              rewrite M.gss. split; [reflexivity|]. split.
              subst f_before_IH. exists x'. cbn. split. assumption.
              unfold lookup_N.
              erewrite set_nth_nth_error_same; eauto.
              subst f_before_IH. assumption.
            }
            { (* x <> x1 *)
              assert (Hocc : occurs_free (Eprim_val x p e) x1) by now apply Free_Eprim_val.
              have H' := Hvar _ Hocc H1.
              destruct H' as [val' [wal' [Hrho [Hloc Hval]]]].
              exists val', wal'. split.
              rewrite M.gso; auto. split.
              destruct Hloc as [i [Hl1 Hl2]].
              unfold stored_in_locals. exists i. split; auto.
              subst f_before_IH.
              unfold lookup_N.
              rewrite set_nth_nth_error_other; auto.

              intro. assert (i = x') by lia. subst x'.
              have Hcontra := repr_var_inj _ _ _ HlenvInjective Hl1 H3.
              contradiction.

              apply nth_error_Some. congruence.

              subst f_before_IH.
              by eapply (val_relation_depends_on_mem_smaller_than_gmp_and_funcs cenv fenv penv) with (sr:=s')
                  (sr':=s_before_IH) (gmp' := (gmp + 8)%N); eauto; lia.
            }
          }
        }

        have IH := IHHev Hnodup' HfenvRho' HeRestr' Hunbound' _ fAny _ lh lenv HlenvInjective HenvsDisjoint state _ _ _ Hfds' HlocInBound' Hinv_before_IH HmemAvail_before_IH H4 HrelE'.
        destruct IH as [s_final [f_final [k'' [lh'' [Hred_IH [Hval [Hfinst [Hsfuncs' [HvalPres H_INV]]]]]]]]].

        assert (Hfinst': f_inst f_before_IH = f_inst fr) by now subst.

        exists s_final, f_final, k'', lh''.

        split.
        eapply rt_trans. apply reduce_trans_frame. apply reduce_trans_label.
        rewrite map_cat. apply app_trans. apply Hred. cbn.

        eapply rt_trans. apply reduce_trans_frame. apply reduce_trans_label.
        cbn.
        dostep_nary 0. apply r_global_get. eassumption.
        dostep_nary 2. eapply r_store_success; eauto.
        dostep_nary 0. apply r_global_get. apply HgmpPreserved.
        cbn. dostep_nary 1. eapply r_local_set' with (f':=f_before_IH). subst f_before_IH. reflexivity.
        apply /ssrnat.leP.
        apply HlocInBound in H3. lia. subst. reflexivity.
        cbn.
        dostep_nary 0. apply r_global_get. now rewrite Hfinst'.
        dostep_nary 2. constructor. apply rs_binop_success=>//.
        dostep_nary 1. apply r_global_set'. rewrite HgmpEq. subst f_before_IH. eassumption.
        apply rt_refl.
        (* apply IH *)
        apply Hred_IH.

        repeat split=>//; try congruence.
        intros wal val Hval'. subst f_before_IH.
        apply HvalPres.
        by eapply (val_relation_depends_on_mem_smaller_than_gmp_and_funcs cenv fenv penv) with
           (sr:=s') (gmp:=gmp) (gmp':=(gmp + 8)%N); eauto; try lia.
      } { (* Growing the memory failed *)
        (* hide instrs after return instr in block context, won't be executed *)
        remember (_ ++ e') as es_tail.
        have Hlh := lholed_tail _ lh (map AI_basic instr_grow_mem) (map AI_basic es_tail).

        destruct Hlh as [k' [lh' Heq']]. cbn in Heq'.
        have Hbad := HRedRet _ lh'.
        destruct Hbad as [sr' [k'' [lh'' [Hred [Hfuncs [HvalPreserved HoutofM]]]]]].

        exists sr', fr, k'', lh''. split.
        rewrite -Heq' in Hred. rewrite map_cat.
        apply reduce_trans_frame. apply Hred.

        split. right. assumption. split. reflexivity. split. congruence.
        split. auto.
        intro Hcontra. rewrite Hcontra in HoutofM. inv HoutofM. }
      (* String literals have variable size and reset the static estimate. *)
      destruct p as [tag str]. destruct tag; cbn in H7; try discriminate. injection H7 as <-.
      have J := Hinv. destruct J as [_ [_ [_ [Hw [_ [Hmut _]]]]]].
      destruct (i32_glob_implies_i32_val _ _ _ (gmp_i32_glob cenv fenv penv) Hw Hmut) as [g Hget].
      destruct (i32_exists_N g) as [base [-> Hb]].
      set (writer := PrimStrings.literal_stores glob_mem_ptr 8 (PrimStringAxioms.to_list str)).
      assert (W : (string_writer cenv fenv penv) str state fr base writer sr).
      { unfold string_writer. intros s m stop Is Ps Hm Hhp Hlen B [Hfront Hroom] Hptr Hlength.
        have J := Is. destruct J as [_ [_ [_ [_ [_ [_ [[Hidx _] _]]]]]]].
        destruct (literal_payload_related str state fr base s m stop ltac:(rewrite Hidx; reflexivity)
          Hm Hhp B Hfront Hroom Hptr Hlength)
          as [sp [mp [Hr [Hm' [Hs [-> [_ [_ [Hsz [Ht Hframe]]]]]]]]]].
        exists mp. auto 8. }
      destruct (allocating_string_reduces cenv fenv penv str state sr fr base
        [BI_const_num (VAL_int64 (Wasm_int.Int64.repr (Uint63.to_Z (PrimString.length str))))] writer
        Hinv Hget ltac:(lia) ltac:(apply rt_refl) W)
        as [[ss [Hrun [Is [Hfs [Pres Hval]]]]] | Hoom].
      - set (w := VAL_num (VAL_int32 (N_to_i32 base))).
        set (ff := Build_frame (set_nth w (f_locs fr) (N.to_nat x') w) (f_inst fr)).
        have Hx := HlocInBound _ _ H3.
        assert (If : INV fenv ss ff) by (eapply (update_local_preserves_INV cenv fenv penv); [exact Is|exact Hx|reflexivity]).
        assert (Hbound : forall y i, @repr_var lenv y i -> N.to_nat i < length (f_locs ff)).
        { intros y i Hy. unfold ff. cbn. rewrite length_is_size size_set_nth maxn_nat_max -length_is_size.
          specialize (HlocInBound _ _ Hy). lia. }
        assert (Hzero : min_available_memory ss (f_inst ff) 0).
        { destruct If as [_ [_ [_ [_ [_ [_ [_ [Hroom _]]]]]]]].
          intros m z Hm Hg B. specialize (Hroom _ _ Hm Hg B). lia. }
        assert (Hfd : (fds_translated_correctly cenv fenv penv) fds ss (f_inst ff)).
        { intros a b d body Hfind. destruct (Hfds _ _ _ _ Hfind) as [i [Hr Hv]].
          exists i. split; first exact Hr. apply Pres. exact Hv. }
        assert (Hnd : NoDup (collect_local_variables e ++ collect_function_vars (Efun fds e))).
        { cbn in Hnodup. now apply NoDup_cons_iff in Hnodup as [_ ?]. }
        assert (Hnone : find_def x fds = None).
        { destruct (find_def x fds) as [r|] eqn:E; last reflexivity.
          assert (exists r, find_def x fds = Some r) by eauto. apply HfenvWf in H.
          destruct H as [i Hi]. destruct HenvsDisjoint as [_ Hdis]. apply Hdis in Hi.
          inversion H3 as [y i' Hloc]; subst. rewrite Hi in Hloc. discriminate. }
        assert (Henv : rel_env_LambdaANF_Wasm cenv fenv penv (lenv:=lenv) e (M.set x (Vprim (AstCommon.primString;str)) rho) ss ff fds).
        { destruct HrelE as [Hfun [Hdefs Hvars]]. split.
          - intros a f val ds r Hget' Hsub. destruct (var_dec a x) as [->|Hne].
            + rewrite M.gss in Hget'. injection Hget' as <-. exfalso.
              exact (subval_or_eq_fun_not_prim (Vfun r ds f) _ ltac:(intros; discriminate) Hsub).
            + rewrite M.gso in Hget'; eauto.
          - split.
            + intros f Hin. destruct (Hdefs _ Hin) as [i [Hi Hv]]. exists i. split; auto.
            + intros a Hfree Hnof. destruct (var_dec a x) as [->|Hne].
              * exists (Vprim (AstCommon.primString;str)), (Val_ptr base).
                rewrite M.gss. split; first reflexivity. split; last exact Hval.
                exists x'. split; first exact H3. unfold ff,lookup_N. cbn.
                destruct (nth_error (f_locs fr) (N.to_nat x')) eqn:Ex.
                -- eapply set_nth_nth_error_same; exact Ex.
                -- apply nth_error_None in Ex. lia.
              * destruct (Hvars a ltac:(apply Free_Eprim_val; auto) Hnof) as [v0 [wal [Hr [[i [Hi Hloc]] Hv]]]].
                exists v0,wal. rewrite M.gso; last assumption. split; first exact Hr. split; last now apply Pres.
                exists i. split; first exact Hi. unfold ff,lookup_N. cbn.
                rewrite set_nth_nth_error_other; first exact Hloc.
                -- intro E. assert (i = x') by lia. subst i.
                   apply Hne. eapply repr_var_inj; eassumption.
                -- exact Hx. }
        specialize (IHHev Hnd).
        assert (Hrhof : forall a val, (M.set x (Vprim (AstCommon.primString;str)) rho) ! a = Some val ->
            find_def a fds <> None -> val = Vfun (M.empty _) fds a).
        { intros a val Ha Hdef. destruct (var_dec a x) as [->|Hne]; first contradiction.
          rewrite M.gso in Ha; eauto. }
        assert (Hrestr : expression_restricted cenv e) by now inv HeRestr.
        assert (Hunb : forall a, In a (collect_local_variables e) ->
            (M.set x (Vprim (AstCommon.primString;str)) rho) ! a = None).
        { intros a Hin. rewrite M.gso; first (apply Hunbound; now right).
          intro E. subst a. apply NoDup_app_remove_r in Hnodup. cbn in Hnodup.
          apply NoDup_cons_iff in Hnodup as [Hnot _]. contradiction. }
        destruct (IHHev Hrhof Hrestr Hunb _ fAny _ lh lenv HlenvInjective HenvsDisjoint state _ _ _ Hfd Hbound If Hzero H6 Henv)
          as [sf [f [kf [lf [Hr [Hv [Hi [Hfunc [P Iend]]]]]]]]].
        exists sf,f,kf,lf. split.
        + eapply rt_trans. apply reduce_trans_frame. apply reduce_trans_label.
          rewrite map_cat. apply app_trans. exact Hrun.
          eapply rt_trans; last exact Hr. apply reduce_trans_frame. apply reduce_trans_label.
          apply app_trans with (es := [AI_basic (BI_const_num (VAL_int32 (N_to_i32 base))); AI_basic (BI_local_set x')]) (es':=[]) (les:=map AI_basic e').
          apply rt_step. eapply r_local_set' with (f':=ff); [reflexivity|apply /ssrnat.leP; lia|reflexivity].
        + split; first exact Hv. split; first exact Hi. split; first congruence. split; last exact Iend.
          intros wal val Horig. apply P. now apply Pres.
      - set (lit := PrimStrings.string_literal glob_mem_ptr glob_tmp_i32 glob_out_of_mem glob_tmp1 glob_tmp2 max_mem_pages str).
        destruct (lholed_tail _ lh (map AI_basic lit) (map AI_basic ([BI_local_set x'] ++ e'))) as [i [l E]].
        destruct (Hoom i l) as [ss [j [l' [Hr [Hfs [Pres Ho]]]]]].
        exists ss,fr,j,l'. split.
        + apply reduce_trans_frame. rewrite map_cat E. exact Hr.
        + split; first (right; exact Ho). split; first reflexivity. split; first exact Hfs.
          split; first auto. intro Hzero. rewrite Hzero in Ho. discriminate.
    }
  Unshelve. all: assumption.
Qed.

(* GENERALIZED CORRECTNESS THEOREM *)
Theorem repr_bs_LambdaANF_Wasm_related : forall pfs fds,
  bs_wasm_assumptions cenv fenv penv pfs fds ->
  forall (rho : eval.env) (e : exp) (v : term.val) (n : nat),
    bstep_e pfs cenv rho e v n ->
    bs_wasm_related cenv fenv penv fds rho e v.
Proof.
  intros pfs fds Hassms rho e v n Hev.
  induction Hev.
  - eapply (bs_wasm_related_Econstr cenv fenv penv); eassumption.
  - eapply (bs_wasm_related_Eproj cenv fenv penv); eassumption.
  - eapply (bs_wasm_related_Ecase cenv fenv penv); eassumption.
  - eapply (bs_wasm_related_Eapp cenv fenv penv); eassumption.
  - eapply (bs_wasm_related_Eletapp cenv fenv penv); eassumption.
  - eapply (bs_wasm_related_Efun cenv fenv penv); eassumption.
  - eapply bs_wasm_related_Eprim_val; eassumption.
  - eapply (bs_wasm_related_Eprim cenv fenv penv); eassumption.
  - eapply (bs_wasm_related_Ehalt cenv fenv penv); eassumption.
Qed.

End MAIN.
End LiteralSimulation.
Export LiteralSimulation.
Theorem primitive_operation_reduces_proof `{ho : host} cenv fenv penv pfs :
  prim_funs_env_wellformed cenv penv pfs -> primitive_operation_reduces cenv fenv penv pfs.
Proof.
  intros W [i|f|s].
  - apply integer_operation_reduces. exact (proj1 W).
  - now apply float_operation_reduces.
  - now apply string_operation_reduces.
Qed.

Section TOPLEVEL.

Variable cenv:LambdaANF.term.ctor_env.
Variable nenv : LambdaANF.cps_show.name_env.
Variable penv : LambdaANF.toplevel.prim_env.

Context `{ho : host}.

(* TOPLEVEL CORRECTNESS THEOREM *)
Theorem LambdaANF_Wasm_related :
  forall (v : term.val) (e : exp) (n : nat)
         (hs : host_state) module fenv lenv (pfs : M.t (list val -> option val)),
  (* primitive env well-formed *)
  prim_funs_env_returns_no_funvalues pfs ->
  prim_funs_env_wellformed cenv penv pfs ->

  (* constructors well-formed *)
  correct_cenv_of_exp cenv e ->
  cenv_restricted cenv ->

  (* vars unique (guaranteed by previous stage) *)
  unique_bindings e ->

  (* expression must be closed *)
  (~ exists x, occurs_free e x ) ->

  (* evaluation of LambdaANF expression *)
  bstep_e pfs cenv (M.empty _) e v n ->

  (* compilation to Wasm module *)
  LambdaANF_to_Wasm nenv cenv penv e = Ret (module, fenv, lenv) ->

  exists sr fr,
    (* instantiation *)
    instantiate' module hs sr fr /\

    exists sr',
    (* execute main function *)
    reduce_trans (hs, sr,  (Build_frame [] (f_inst fr)), [ AI_basic (BI_call main_function_idx) ])
                 (hs, sr', (Build_frame [] (f_inst fr)), [])    /\
    (* result variable has the correct value set *)
    result_val_LambdaANF_Wasm cenv fenv penv v sr' (f_inst fr).
Proof.
  intros ???????? HprimFunsRet HprimFunsRelated Hcenv HcenvRestr HvarsUniq Hfreevars Hstep LANF2Wasm.
  assert (HvarsNodup : NoDup ((collect_all_local_variables e) ++ (collect_function_vars e))%list). {
    apply unique_bindings_NoDup_collect. exact HvarsUniq.
  }
  assert (exists fds e', e = Efun fds e') as [fds [e' ->]]. {
    unfold LambdaANF_to_Wasm in LANF2Wasm.
    destruct (check_restrictions cenv e)=>//.
    destruct e =>//. eauto.
  } rename e' into e.

  assert (HeRestr: expression_restricted cenv (Efun fds e)).
  { unfold LambdaANF_to_Wasm in LANF2Wasm. destruct (check_restrictions cenv _) eqn:HeRestr.
    inv LANF2Wasm. destruct u. eapply check_restrictions_expression_restricted; eauto.
    apply rt_refl. }

  assert (Hmaxfuns : (Z.of_nat (numOf_fundefs fds) <= max_num_functions)%Z). {
    unfold max_num_functions.
    inv HeRestr. assumption.
  }

  assert (Hnodup': NoDup (collect_function_vars (Efun fds e))). {
    now eapply NoDup_app_remove_l in HvarsNodup.
  }

  have HI := @instantiation_combined_INV_and_more _ _ _ _ _ _ _ _ _ _ _ _ hs Hnodup' HeRestr
               Hcenv Logic.eq_refl Hmaxfuns LANF2Wasm.
  destruct HI as [sr [fr [Hinst [Hinv [HinstFuncs [HfVal [main_fn [e' [fns [-> [Hfuncs [Hexpr' Hfns']]]]]]]]]]]].

  exists sr, fr.
  split. assumption.

  remember (Build_frame (repeat (VAL_num (nat_to_value 0)) (length (collect_local_variables e))) (f_inst fr)) as f_before_IH.

  unfold LambdaANF_to_Wasm in LANF2Wasm.
  remember (list_function_types (Z.to_nat max_function_args)) as ftypes.
  destruct (check_restrictions cenv _). inv LANF2Wasm.
  destruct (translate_functions _ _ _ _ _) eqn:Hfuns=>//. simpl in LANF2Wasm.
  destruct (translate_body _ _ _ _ _) eqn:Hexpr. inv LANF2Wasm. rename l into fns'. rename l0 into wasm_main_instr.
  inv LANF2Wasm.

  (* from lemma module_instantiate_INV_and_more_hold *)
  assert (e' = wasm_main_instr) by congruence. subst e'. clear Hexpr'.
  assert (fns = fns') by congruence. subst fns'. clear Hfns'.

  remember (Build_frame (repeat (VAL_num (nat_to_value 0)) (length (collect_local_variables e))) (f_inst fr)) as f_before_IH.
  remember (create_local_variable_mapping (collect_local_variables e)) as lenv.
  remember (create_fname_mapping (Efun fds e)) as fenv.

   assert (HlocInBound: (forall (var : positive) (varIdx : funcidx),
          repr_var (lenv:=lenv) var varIdx -> N.to_nat varIdx < Datatypes.length (f_locs f_before_IH))).
   { intros ? ? Hvar. subst f_before_IH. cbn. rewrite repeat_length. inv Hvar.
     eapply var_mapping_list_lt_length. eassumption. }

  assert (Hinv_before_IH: INV fenv sr f_before_IH). {
    subst f_before_IH fenv.
    now eapply init_locals_preserves_INV with (args:=[]).
  }

  assert (HmemAvail: min_available_memory sr (f_inst f_before_IH) 0). {
    intros ????.
    destruct Hinv_before_IH as [_[_[_[_[_[_[_[HgmpInM _]]]]]]]].
    eapply HgmpInM in H0; eauto.
    lia. }

  inversion Hstep. subst fl v0 c rho. clear Hstep. rename H4 into Hstep.

  eapply translate_body_correct in Hexpr; try eassumption.
  2:{ eapply Forall_constructors_subterm. eassumption. constructor.
      apply dsubterm_fds2. }

  (* prepare IH *)

  assert (HlenvInjective : map_injective lenv). {
    subst lenv.
    intros x y x' y' Hneq Hx Hy Heq. subst y'.
    apply NoDup_app_remove_r in HvarsNodup. cbn in HvarsNodup.
    apply NoDup_app_remove_r in HvarsNodup.
    cbn in Hx, Hy.
    have H' := create_local_variable_mapping_injective _ 0%N HvarsNodup _ _ _ _ Hneq Hx Hy. auto. }

  assert (HenvsDisjoint : domains_disjoint lenv fenv). {
    rewrite Heqfenv. subst lenv. eapply variable_mappings_nodup_disjoint; eauto.
    cbn in HvarsNodup. rewrite <-catA in HvarsNodup.
    now eapply NoDup_app_remove_middle in HvarsNodup.
  }

  assert (Hnodup'': NoDup (collect_local_variables e ++
                          collect_function_vars (Efun fds e))). {
    cbn in HvarsNodup. rewrite <-catA in HvarsNodup.
    now eapply NoDup_app_remove_middle in HvarsNodup.
  }

  assert (HfenvWf: (forall f : var,
       (exists res : fun_tag * list var * exp,
          find_def f fds = Some res) <->
       (exists i : funcidx,
          fenv ! f = Some i))). {
    subst fenv. intros; split; intros.
    - apply notNone_Some in H.
      rewrite find_def_in_collect_function_vars in H.
      apply notNone_Some. apply variable_mapping_In_Some.
      + now eapply NoDup_app_remove_l in HvarsNodup.
      + assumption.
    - destruct H as [i H]. apply variable_mapping_Some_In in H; auto.
      rewrite <- find_def_in_collect_function_vars in H.
      now apply notNone_Some.
  }

  assert (HfenvRho: (forall (a : positive) (v0 : term.val),
       (def_funs fds fds (M.empty _) (M.empty _)) ! a = Some v0 ->
       find_def a fds <> None -> v0 = Vfun (M.empty _) fds a)). {
    intros ? ? H H1. eapply def_funs_find_def in H1; eauto. now erewrite H in H1. }

  assert (HeRestr' : expression_restricted cenv e). { now inv HeRestr. }

  assert (HfdsRestr : fds_restricted cenv fds). {
    intros ?????.
    split. { inv HeRestr. eapply H5. eassumption. }
    split. { intros x Hocc.
    assert (Hdec: decidable_eq var). {
      intros n' m'. unfold Decidable.decidable. now destruct (var_dec n' m'). }
    have H' := In_decidable Hdec x ys. destruct H'. now left.
    right. intro Hcontra'.
    exfalso. apply Hfreevars. exists x. apply Free_Efun2.
    eapply find_def_is_Some_occurs_free_fundefs; eauto.
    intro Hfd. revert Hcontra'.
    apply name_in_fundefs_find_def_is_Some in Hfd.
    now destruct Hfd as [? [? [? ?]]]. }
    rewrite catA. eapply NoDup_collect_all_local_variables_find_def; eauto.
  }

  assert (Hunbound: (forall x : var,
       In x (collect_local_variables e) ->
       (def_funs fds fds (M.empty _) (M.empty _)) ! x = None)). {
    intros. eapply def_funs_not_find_def; eauto.
    destruct (find_def x fds) eqn:Hdec; auto. exfalso.
    assert (Hdec': find_def x fds <> None) by congruence. clear Hdec p.
    apply find_def_in_collect_function_vars with (e:=e) in Hdec'.
    cbn in HvarsNodup. rewrite <- catA in HvarsNodup.
    eapply NoDup_app_remove_middle in HvarsNodup; eauto.
    by eapply NoDup_app_In in H; eauto.
  }

  assert (Hfds : fds_translated_correctly cenv fenv penv fds sr (f_inst f_before_IH)). {
    intros ???? Hcontra.
    assert (Hc: find_def a fds <> None) by congruence.
    apply HfVal in Hc; auto.
    destruct Hc as [fidx [HtransF Hval]].
    exists fidx. split. assumption. subst f_before_IH.
    eapply val_relation_func_depends_on_funcs. 2: apply Hval.
    congruence.
  }

  assert (HrelE : @rel_env_LambdaANF_Wasm cenv fenv penv
                   _ _ (create_local_variable_mapping (collect_local_variables e)) e (def_funs fds fds (M.empty _) (M.empty _))
          sr f_before_IH fds). {
    split.
    { (* funs1 (follows from previous Hfds) *)
      intros ? ? ? ? ? Hdf Hval. have H' := Hdf.
      apply def_funs_spec in Hdf.
      destruct Hdf as [[? ?] | [? H]]. 2: inv H.
      rewrite def_funs_eq in H'. 2: assumption.
      inv H'. apply subval_fun in Hval. 2: assumption.
      destruct Hval as [? [Hval ?]]. inv Hval => //.
    } split.
    { (* funs2 *)
      intros ? Hnfd. apply name_in_fundefs_find_def_is_Some in Hnfd.
      destruct Hnfd as [? [? [? Hfd]]]. apply Hfds in Hfd.
      destruct Hfd as [i [Htrans Hval]]. eauto. }
    { (* vars *)
      intros x Hocc Hfd. exfalso. apply Hfreevars. exists x. constructor; auto.
      intro Hcontra. apply name_in_fundefs_find_def_is_Some in Hcontra.
      now destruct Hcontra as [? [? [? ?H]]]. }
  }

  (* eval context after fn entry: one label for the main fn block *)
  remember (LH_rec [] 0 [] (LH_base [] []) []) as lh.
  remember ({| f_locs := [::]; f_inst := f_inst fr |}) as frameInit.

  subst lenv.
  assert (Hassms : bs_wasm_assumptions cenv fenv penv pfs fds). {
    split. exact (primitive_operation_reduces_proof cenv fenv penv _ HprimFunsRelated).
    split. exact HcenvRestr.
    split. exact HprimFunsRet.
    split. exact HfenvWf.
    exact HfdsRestr.
  }
  have HMAIN := repr_bs_LambdaANF_Wasm_related cenv fenv penv _ _ Hassms
                  _ _ _ _ Hstep Hnodup'' HfenvRho HeRestr' Hunbound
                  _ frameInit _ lh _ HlenvInjective HenvsDisjoint
                  hs sr _ _ Hfds HlocInBound Hinv_before_IH HmemAvail Hexpr HrelE.
  destruct HMAIN as [s' [f' [k' [lh' [Hred [Hval [Hfinst _]]]]]]]. cbn. subst frameInit.
  exists s'. split.
  dostep'. apply r_call. cbn.
  rewrite HinstFuncs. reflexivity.
  dostep'. eapply r_invoke_native with (ves:=[]) (vs:=[]); eauto.
  rewrite Hfuncs. subst f_before_IH.  cbn. rewrite Hfinst. reflexivity. reflexivity.
  erewrite <-map_repeat_eq. by apply default_vals_i32_Some.
  subst f_before_IH. cbn. subst lh. cbn in Hred. rewrite <- Hfinst. rewrite cats0 in Hred.
  eapply rt_trans. cbn. unfold to_e_list. apply Hred.
  dostep'. constructor. apply rs_return with (lh:=lh') (vs:=[::]) =>//. apply rt_refl.
  subst f_before_IH. apply Hval.
Unshelve. all: auto.
Qed.

(* Eval compute in "Assumptions of 'LambdaANF_Wasm_related' (Wasm backend, main correctness)"%bs. *)
(* Print Assumptions LambdaANF_Wasm_related. *)

(* TODO investigate
   FunctionalExtensionality, Classical_Prop.classic,
   ClassicalDedekindReals.sig_not_dec, ClassicalDedekindReals.sig_forall_dec
   plus all the axioms for 63-bit primitive objects and operations *)

End TOPLEVEL.
