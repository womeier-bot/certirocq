(** A terminating derivation in the pipeline semantics is also a derivation
    in the cost semantics used by the Wasm simulation. Costs are existential:
    the latter counts function calls rather than expression steps. *)
From CertiRocq.LambdaANF Require Import term term_util eval algebra bounds shrink_cps_correct.

Lemma fuel_to_bstep_e cenv rho e c v t :
  @bstep_fuel cenv nat fuel_res (nat * nat) trace_res rho e c (Res v) t ->
  exists n, bstep_e (M.empty _) cenv rho e v n.
Proof.
  intros H.
  set (P := fun rho e (_ : nat) (r : @res val) (_ : nat * nat) =>
    forall w, r = Res w -> exists n, bstep_e (M.empty _) cenv rho e w n).
  enough (P rho e c (Res v) t) by (apply H0; reflexivity).
  induction H using bstep_fuel_ind' with (P := P) (P0 := P);
    unfold P in *; intros w Eq; try discriminate;
    try (injection Eq as <-); subst;
    repeat match goal with
    | IH : forall w, Res ?v = Res w -> _ |- _ =>
        destruct (IH v eq_refl) as [? ?]; clear IH
    | IH : forall w, ?r = Res w -> _, E : ?r = Res ?v |- _ =>
        destruct (IH v E) as [? ?]; clear IH
    end;
    try match goal with
    | Htag : find_tag_nth ?cl ?tag ?arm _ |- _ =>
        assert (findtag cl tag = Some arm) by
          (apply find_tag_nth_findtag; eauto)
    end;
    eauto 8 using BStep_constr, BStep_proj, BStep_case, BStep_app,
      BStep_letapp, BStep_fun, BStep_prim_val, BStep_halt.
Qed.
