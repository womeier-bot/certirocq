From Wasm Require Import datatypes.

From Stdlib Require Import ZArith List.
Require Import Common.Common Common.compM Common.Pipeline_utils.
Require Import LambdaANF.cps_show CodegenWasm.LambdaANF_to_Wasm.
Require Import LambdaANF.term.

Require Import ExtLib.Structures.Monad.
Import MonadNotation.
Import ListNotations.

Definition add_prim_names (prims : list (primitive * positive)) (nenv : name_env) : name_env :=
  List.fold_left (fun m '(prim, p) => M.set p (nNamed prim.(prim_target)) m) prims nenv.


Definition ensure_top_level_Efun (prog : LambdaANF.term.exp) : LambdaANF.term.exp :=
  match prog with
  | LambdaANF.term.Efun _ _ => prog
  | _ => LambdaANF.term.Efun LambdaANF.term.Fnil prog
  end.

(* Registrations include runtime primitives unused by the optimized program.
   Retain only syntactically referenced primitives, including all case arms
   and nested function bodies, before computing imports and function indices. *)
Fixpoint used_primitives (e : exp) : list positive :=
  match e with
  | Econstr _ _ _ e' => used_primitives e'
  | Ecase _ arms => flat_map (fun arm => used_primitives (snd arm)) arms
  | Eproj _ _ _ _ e' => used_primitives e'
  | Eletapp _ _ _ _ e' => used_primitives e'
  | Efun fds e' => used_primitives_fundefs fds ++ used_primitives e'
  | Eprim_val _ _ e' => used_primitives e'
  | Eprim _ p _ e' => p :: used_primitives e'
  | Eapp _ _ _ | Ehalt _ => []
  end
with used_primitives_fundefs (fds : fundefs) : list positive :=
  match fds with
  | Fnil => []
  | Fcons _ _ _ e fds' =>
      used_primitives e ++ used_primitives_fundefs fds'
  end.

Fixpoint retain_primitives (used : list positive) (penv : toplevel.prim_env)
  : toplevel.prim_env :=
  match used with
  | [] => M.empty _
  | p :: rest =>
      let retained := retain_primitives rest penv in
      match M.get p penv with
      | Some pr => M.set p pr retained
      | None => retained
      end
  end.

(* Filtering cannot create a registration missing from the original map. *)
Lemma retain_primitives_absent : forall used penv p,
  M.get p penv = None ->
  M.get p (retain_primitives used penv) = None.
Proof.
  induction used as [|q rest IH]; intros penv p Hnone; simpl.
  - apply M.gempty.
  - destruct (M.get q penv) eqn:Hq.
    + rewrite M.gso.
      * now apply IH.
      * intros Heq. subst q. congruence.
    + now apply IH.
Qed.

(* Filtering never changes the registration of a referenced primitive. *)
Lemma retain_primitives_lookup : forall used penv p,
  In p used ->
  M.get p (retain_primitives used penv) = M.get p penv.
Proof.
  induction used as [|q rest IH]; intros penv p Hin; simpl in *.
  - contradiction.
  - destruct (Pos.eq_dec p q) as [-> | Hneq].
    + destruct (M.get q penv) eqn:Hq.
      * apply M.gss.
      * now apply retain_primitives_absent.
    + destruct (M.get q penv).
      * rewrite M.gso by exact Hneq.
        apply IH. destruct Hin; congruence.
      * apply IH. destruct Hin; congruence.
Qed.


Definition LambdaANF_to_Wasm_Wrapper (prims : list (primitive * positive)) (args : nat) (t : toplevel.LambdaANF_FullTerm) : error module * string :=
  let '(_, pr_env, cenv, ctag, itag, nenv, fenv, _, prog) := t in
  let nenv' := add_prim_names prims nenv in
  let prog' := ensure_top_level_Efun prog in
  let pr_env' := retain_primitives (used_primitives prog') pr_env in
  match LambdaANF_to_Wasm nenv' cenv pr_env' prog' with
  | Ret res => let '(module, _, _) := res in (Ret module, "")
  | Err err => (Err err, "")
  end.

Definition compile_LambdaANF_to_Wasm (prims : list (primitive * positive)) : CertiRocqTrans toplevel.LambdaANF_FullTerm module :=
  fun s =>
    debug_msg "Translating from LambdaANF to Wasm" ;;
    opts <- get_options ;;
    let args := c_args opts in
    LiftErrorLogCertiRocqTrans "CodegenWasm" (LambdaANF_to_Wasm_Wrapper prims args) s.
