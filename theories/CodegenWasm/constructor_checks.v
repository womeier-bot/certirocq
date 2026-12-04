From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From CertiRocq Require Import LambdaANF.term LambdaANF.term_util
  CodegenWasm.LambdaANF_to_Wasm_restrictions.

Fixpoint arities_ok (ce : ctor_env) (e : exp) : bool :=
  match e with
  | Econstr _ tag ys k =>
      (match M.get tag ce with
       | Some info => N.eqb (N.of_nat (length ys)) (ctor_arity info)
       | None => false end) && arities_ok ce k
  | Efun fs k => arities_funs ce fs && arities_ok ce k
  | Ecase _ arms => forallb (fun arm => arities_ok ce (snd arm)) arms
  | Eproj _ _ _ _ k | Eletapp _ _ _ _ k | Eprim_val _ _ k | Eprim _ _ _ k => arities_ok ce k
  | _ => true
  end
with arities_funs (ce : ctor_env) (fs : fundefs) : bool :=
  match fs with
  | Fnil => true
  | Fcons _ _ _ e tl => arities_ok ce e && arities_funs ce tl
  end.

Lemma arities_child ce x y :
  dsubterm_e x y -> arities_ok ce y = true -> arities_ok ce x = true.
Proof.
  destruct 1; simpl; intros HC; try assumption;
    try (apply Bool.andb_true_iff in HC as [_ ?]; assumption).
  - rewrite forallb_forall in HC. exact (HC (g,e) H).
  - apply Bool.andb_true_iff in HC as [HC _].
    induction H; simpl in HC; apply Bool.andb_true_iff in HC as [? ?]; auto.
Qed.

Lemma arities_ok_sound ce e : arities_ok ce e = true -> correct_cenv_of_exp ce e.
Proof.
  intros He x t ys k Hsub.
  assert (Hx : arities_ok ce (Econstr x t ys k) = true).
  { induction Hsub; eauto using arities_child. }
  simpl in Hx. apply Bool.andb_true_iff in Hx as [Hx _].
  destruct (M.get t ce) as [[nm inm it a ord]|]; [now apply N.eqb_eq|discriminate].
Qed.

(** Build an inverse index keyed by (inductive, boxedness, ordinal), then
    verify that every tag round-trips. The soundness argument only needs
    the check, not any invariant about the intermediate folds. *)
Definition slot (i : ctor_ty_info) :=
  if N.eqb (ctor_arity i) 0 then xO (N.succ_pos (ctor_ordinal i))
  else xI (N.succ_pos (ctor_ordinal i)).

Definition ordinal_index (ce : ctor_env) : M.t (M.t ctor_tag) :=
  fold_left (fun idx '(tag,i) =>
    let it := ctor_ind_tag i in
    let tab := match M.get it idx with Some t => t | None => M.empty _ end in
    M.set it (M.set (slot i) tag tab) idx) (M.elements ce) (M.empty _).

Definition slot_owner (idx : M.t (M.t ctor_tag)) i :=
  match M.get (ctor_ind_tag i) idx with
  | None => None | Some tab => M.get (slot i) tab end.

Definition ordinals_ok ce :=
  let idx := ordinal_index ce in
  forallb (fun '(tag,i) => match slot_owner idx i with
    | Some tag' => Pos.eqb tag tag' | None => false end) (M.elements ce).

Lemma ordinals_ok_sound ce : ordinals_ok ce = true -> cenv_restricted ce.
Proof.
  unfold ordinals_ok. rewrite forallb_forall. intros H.
  assert (owner : forall t i, M.get t ce = Some i ->
    slot_owner (ordinal_index ce) i = Some t).
  { intros t i Hget. specialize (H (t,i) (M.elements_correct _ _ Hget)).
    change (match slot_owner (ordinal_index ce) i with Some u => Pos.eqb t u | None => false end = true) in H. destruct (slot_owner (ordinal_index ce) i); [apply Pos.eqb_eq in H; now rewrite H|discriminate]. }
  intros t nm inm it a ord ht t' hne. apply owner in ht. split.
  - intros -> (n' & i' & h). apply owner in h.
    unfold slot_owner, slot in ht,h; simpl in ht,h. congruence.
  - intros ha (n' & i' & a' & ha' & h). apply owner in h.
    unfold slot_owner, slot in ht,h; simpl in ht,h.
    destruct (a =? 0)%N eqn:E, (a' =? 0)%N eqn:E'; try congruence;
      try apply N.eqb_eq in E; try apply N.eqb_eq in E'; lia.
Qed.
