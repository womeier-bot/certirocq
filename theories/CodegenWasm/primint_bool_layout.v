(** The permutation installed by the plugin loader, interpreted by the
    verified constructor-reordering pass and then by ANF's ordinal allocator. *)
From Stdlib Require Import List NArith.
From MetaRocq.Erasure Require Import EReorderCstrs.
From CertiRocq.LambdaBox_to_LambdaANF Require Import anf_convert_env.
From CertiRocq.CodegenWasm Require Import LambdaANF_to_Wasm_primints.
Import ListNotations.

Lemma primint_bool_ordinals_after_reordering :
  forall source_index expected,
    (source_index = 0 /\ expected = true_ord) \/
    (source_index = 1 /\ expected = false_ord) ->
    exists i, EReorderCstrs.new_tag [1; 0] source_index = Some i /\
      N.of_nat (ordinal_after (firstn i (EReorderCstrs.reorder_list [1; 0] [0; 0])) 0)
        = expected.
Proof.
  intros _ _ [[-> ->]|[-> ->]];
    eexists; split; reflexivity.
Qed.
