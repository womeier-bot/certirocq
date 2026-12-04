From Stdlib Require Import List ZArith Nnat Lia Uint63.
From Corelib Require PrimStringAxioms.
From Stdlib Require PString.
From compcert Require Import Integers.
From Wasm Require Import datatypes operations host opsem type_preservation.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm
  CodegenWasm.LambdaANF_to_Wasm_primstrings CodegenWasm.LambdaANF_to_Wasm_utils.
From Stdlib Require Import Relations.Relation_Operators.
Import ListNotations.

Local Open Scope Z_scope.

(** The arithmetic used by [PrimStrings.reserve], before converting
    the page count to i32.  The 32-byte slack is for the backend invariant. *)
Definition string_end hp len := Z.land (hp + len + 11) (-4).
Definition required_pages stop := Z.shiftr (stop + 65567) 16.

Lemma string_end_spec hp len :
  hp + 8 + len <= string_end hp len < hp + 8 + len + 4 /\
  string_end hp len mod 4 = 0.
Proof.
  unfold string_end. change (-4) with (Z.lnot (Z.ones 2)).
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2^2) with 4. split; [lia|apply Z.mod_mul; lia].
Qed.

Lemma required_pages_spec hp len :
  0 <= hp -> 0 <= len ->
  string_end hp len <= Z.of_N max_mem_pages * 65536 - 32 ->
  let pages := required_pages (string_end hp len) in
  0 < pages <= Z.of_N max_mem_pages /\
  (pages - 1) * 65536 < string_end hp len + 32 <= pages * 65536.
Proof.
  intros Hhp Hlen Henough.
  pose proof (string_end_spec hp len) as [Hend _].
  unfold required_pages. rewrite Z.shiftr_div_pow2 by lia.
  change (2^16) with 65536.
  change (Z.of_N max_mem_pages) with 30000 in *.
  lia.
Qed.

(** Each literal byte is paired with exactly its zero-based index.  In
    particular [combine] cannot truncate the byte sequence. *)
Lemma literal_byte_at s i :
  let n := Z.to_nat (Uint63.to_Z (PrimString.length s)) in
  (i < n)%nat ->
  nth_error (combine (seq 0 n) (PrimStringAxioms.to_list s)) i =
    Some (i, PrimString.get s (Uint63.of_Z (Z.of_nat i))).
Proof.
  intros n Hi.
  pose proof (PrimStringAxioms.length_spec s) as Hlength.
  change (n = length (PrimStringAxioms.to_list s)) in Hlength.
  rewrite PrimStringAxioms.get_spec.
  assert (Hindex : Uint63.to_Z (Uint63.of_Z (Z.of_nat i)) = Z.of_nat i).
  { rewrite Uint63.of_Z_spec. apply Z.mod_small.
    pose proof (Uint63.to_Z_bounded (PrimString.length s)).
    unfold n in Hi. lia. }
  rewrite Hindex, Nat2Z.id.
  rewrite List.nth_error_nth' with (d := (0%nat,0%uint63)).
  - rewrite combine_nth by now rewrite length_seq.
    now rewrite seq_nth by exact Hi.
  - rewrite length_combine, length_seq, <- Hlength, Nat.min_id. exact Hi.
Qed.

Module I64 := Wasm_int.Int64.
Section LiteralStores.
Lemma aligned_end_word hp len :
  (0 <= hp < 2^32)%Z -> (0 <= len < 2^63)%Z ->
  I64.iand (I64.iadd (I64.iadd (I64.repr hp) (I64.repr len)) (I64.repr 11))
    (I64.repr (-4)) = I64.repr (string_end hp len).
Proof.
  intros Hb Hl.
  assert (Hu : forall z, (0 <= z < 2^64)%Z -> I64.unsigned (I64.repr z) = z).
  { intros. apply I64.unsigned_repr. change I64.max_unsigned with 18446744073709551615%Z. lia. }
  unfold I64.iadd, I64.add.
  rewrite (Hu hp), (Hu len), (Hu (hp+len)), (Hu 11) by lia.
  apply I64.same_bits_eq. intros i Hi. unfold I64.iand.
  rewrite I64.bits_and, !I64.testbit_repr by exact Hi.
  unfold string_end. now rewrite Z.land_spec.
Qed.
Context `{ho : host}.
Local Open Scope N_scope.

(** Evaluate two generated expressions and their binary instruction. *)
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
Lemma aligned_end_reduce hs sr fr hp len :
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  sglob_val sr (f_inst fr) glob_tmp1 = Some (VAL_num (VAL_int64 (I64.repr len))) ->
  (Z.of_N hp < 2^32)%Z -> (0 <= len < 2^63)%Z ->
  run hs sr fr (PrimStrings.aligned_end glob_mem_ptr glob_tmp1)
    (VAL_int64 (I64.repr (string_end (Z.of_N hp) len))).
Proof.
  intros Hhp Hlen Hb Hl. rewrite <- aligned_end_word by lia.
  set (wide := [BI_global_get glob_mem_ptr; BI_cvtop T_i64 CVO_extend T_i32 (Some SX_U)]).
  set (bytes := wide ++ [BI_global_get glob_tmp1] ++ [BI_binop T_i64 (Binop_i BOI_add)]).
  set (rounded := bytes ++ [BI_const_num (VAL_int64 (I64.repr 11))] ++ [BI_binop T_i64 (Binop_i BOI_add)]).
  apply (eval_bin_code hs sr fr rounded [BI_const_num (VAL_int64 (I64.repr (-4)))] T_i64 (Binop_i BOI_and)
    (VAL_int64 (I64.iadd (I64.iadd (I64.repr (Z.of_N hp)) (I64.repr len)) (I64.repr 11))) (VAL_int64 (I64.repr (-4))));
    try reflexivity; try apply rt_refl.
  apply (eval_bin_code hs sr fr bytes [BI_const_num (VAL_int64 (I64.repr 11))] T_i64 (Binop_i BOI_add)
    (VAL_int64 (I64.iadd (I64.repr (Z.of_N hp)) (I64.repr len))) (VAL_int64 (I64.repr 11)));
    try reflexivity; try apply rt_refl.
  apply (eval_bin_code hs sr fr wide [BI_global_get glob_tmp1] T_i64 (Binop_i BOI_add)
    (VAL_int64 (I64.repr (Z.of_N hp))) (VAL_int64 (I64.repr len))); try reflexivity.
  - apply (eval_cvt_code hs sr fr [BI_global_get glob_mem_ptr] (VAL_int32 (N_to_i32 hp))
      (VAL_int64 (I64.repr (Z.of_N hp))) T_i64 CVO_extend T_i32 (Some SX_U)); try reflexivity.
    + apply rt_step. now apply r_global_get'.
    + cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id; [reflexivity|]. change (-1 < Z.of_N hp < 2^32)%Z. lia.
  - apply rt_step. now apply r_global_get'.
Qed.

Lemma page_count_reduce hs sr fr stop :
  sglob_val sr (f_inst fr) glob_tmp2 = Some (VAL_num (VAL_int64 (I64.repr stop))) ->
  (0 <= stop <= Z.of_N max_mem_pages * 65536 - 32)%Z ->
  run hs sr fr (PrimStrings.page_count glob_tmp2)
    (VAL_int32 (Wasm_int.Int32.repr (required_pages stop))).
Proof.
  intros He Hb. change (Z.of_N max_mem_pages) with 30000%Z in Hb.
  set (sum := [BI_global_get glob_tmp2] ++ [BI_const_num (VAL_int64 (I64.repr 65567))] ++
              [BI_binop T_i64 (Binop_i BOI_add)]).
  set (pages := sum ++ [BI_const_num (VAL_int64 (I64.repr 16))] ++
              [BI_binop T_i64 (Binop_i (BOI_shr SX_U))]).
  assert (Hu : forall z, (0 <= z < 2^64)%Z -> I64.unsigned (I64.repr z) = z).
  { intros. apply I64.unsigned_repr. change I64.max_unsigned with 18446744073709551615%Z. lia. }
  assert (Hsum : run hs sr fr sum (VAL_int64 (I64.repr (stop+65567)))).
  { apply (eval_bin_code hs sr fr [BI_global_get glob_tmp2] [BI_const_num (VAL_int64 (I64.repr 65567))]
      T_i64 (Binop_i BOI_add) (VAL_int64 (I64.repr stop)) (VAL_int64 (I64.repr 65567)));
      try apply rt_refl; try reflexivity.
    - apply rt_step. now apply r_global_get'.
    - change (Some (VAL_int64 (I64.repr (I64.unsigned (I64.repr stop)+65567))) =
        Some (VAL_int64 (I64.repr (stop+65567)))). now rewrite Hu by lia. }
  apply (eval_cvt_code hs sr fr pages (VAL_int64 (I64.repr (required_pages stop)))
    (VAL_int32 (Wasm_int.Int32.repr (required_pages stop))) T_i32 CVO_wrap T_i64 None); try reflexivity.
  - apply (eval_bin_code hs sr fr sum [BI_const_num (VAL_int64 (I64.repr 16))]
      T_i64 (Binop_i (BOI_shr SX_U)) (VAL_int64 (I64.repr (stop+65567))) (VAL_int64 (I64.repr 16)));
      try apply rt_refl; try reflexivity; try assumption.
    change (Some (VAL_int64 (I64.repr (Z.shiftr (I64.unsigned (I64.repr (stop+65567))) 16))) =
      Some (VAL_int64 (I64.repr (required_pages stop)))). now rewrite Hu by lia.
  - change (Some (VAL_int32 (Wasm_int.Int32.repr (I64.unsigned (I64.repr (required_pages stop))))) =
      Some (VAL_int32 (Wasm_int.Int32.repr (required_pages stop)))).
    rewrite Hu; [reflexivity|]. unfold required_pages. rewrite Z.shiftr_div_pow2 by lia.
    change (2^16)%Z with 65536%Z. lia.
Qed.

Lemma exceeds_limit_reduce hs sr fr stop :
  sglob_val sr (f_inst fr) glob_tmp2 = Some (VAL_num (VAL_int64 (I64.repr stop))) ->
  (0 <= stop < 2^64)%Z ->
  run hs sr fr (PrimStrings.exceeds_limit glob_tmp2 max_mem_pages)
    (VAL_int32 (wasm_bool (Z.ltb (Z.of_N max_mem_pages * 65536 - 32) stop))).
Proof.
  intros He Hb.
  set (cap := (Z.of_N max_mem_pages * 65536 - 32)%Z).
  set (c := AI_basic (BI_const_num (VAL_int64 (I64.repr cap)))).
  set (v := AI_basic (BI_const_num (VAL_int64 (I64.repr stop)))).
  set (gt := AI_basic (BI_relop T_i64 (Relop_i (ROI_gt SX_U)))).
  eapply rt_trans with (y := (hs,sr,fr,[v;c;gt])).
  { apply rt_step. apply r_elimr with (es := [AI_basic (BI_global_get glob_tmp2)]) (es' := [v]) (les := [c;gt]).
    now apply r_global_get'. }
  assert (Hcmp : app_relop (Relop_i (ROI_gt SX_U)) (VAL_int64 (I64.repr stop))
    (VAL_int64 (I64.repr cap)) = Z.ltb cap stop).
  { change ((if Coqlib.zlt (I64.unsigned (I64.repr cap)) (I64.unsigned (I64.repr stop))
             then true else false) = Z.ltb cap stop).
    rewrite !I64.unsigned_repr by (change I64.max_unsigned with 18446744073709551615%Z;
      change cap with 1966079968%Z; lia).
    destruct (Coqlib.zlt cap stop); [symmetry; apply Z.ltb_lt|symmetry; apply Z.ltb_ge]; lia. }
  rewrite <- Hcmp. apply rt_step. constructor. apply rs_relop; reflexivity.
Qed.

Lemma limit_guard_reduce hs sr fr stop :
  let cap := (Z.of_N max_mem_pages * 65536 - 32)%Z in
  let code := PrimStrings.exceeds_limit glob_tmp2 max_mem_pages ++
      [BI_if (BT_valtype None) (PrimStrings.abort glob_out_of_mem) []] in
  sglob_val sr (f_inst fr) glob_tmp2 = Some (VAL_num (VAL_int64 (I64.repr stop))) ->
  (0 <= stop < 2^64)%Z ->
  ((stop <= cap)%Z ->
   reduce_trans (hs,sr,fr,map AI_basic code) (hs,sr,fr,[])) /\
  ((cap < stop)%Z -> forall sr',
   supdate_glob sr (f_inst fr) glob_out_of_mem (VAL_num (VAL_int32 (N_to_i32 1))) = Some sr' ->
   reduce_trans (hs,sr,fr,map AI_basic code) (hs,sr',fr,[AI_label 0 [] [AI_basic BI_return]]) /\
   sglob_val sr' (f_inst fr) glob_out_of_mem = Some (VAL_num (VAL_int32 (N_to_i32 1)))).
Proof.
  intros cap code He Hb. pose proof (exceeds_limit_reduce hs sr fr stop He Hb) as Hcmp.
  fold cap in Hcmp. unfold code. rewrite map_app.
  split.
  - intro Hle. rewrite (proj2 (Z.ltb_ge _ _) Hle) in Hcmp.
    eapply rt_trans. apply app_trans. exact Hcmp.
    eapply rt_trans with (y := (hs,sr,fr,[AI_basic (BI_block (BT_valtype None) [])])).
    { apply rt_step. constructor. apply rs_if_false. reflexivity. }
    eapply rt_trans with (y := (hs,sr,fr,[AI_label 0 [] []])).
    { apply rt_step. eapply r_block with (vs:=[]) (t1s:=[]) (t2s:=[]); reflexivity. }
    apply rt_step. constructor. apply rs_label_const. reflexivity.
  - intros Hlt sr' Hwrite. split; [|eapply update_global_get_same; exact Hwrite].
    rewrite (proj2 (Z.ltb_lt _ _) Hlt) in Hcmp.
    eapply rt_trans. apply app_trans. exact Hcmp.
    eapply rt_trans with (y := (hs,sr,fr,[AI_basic (BI_block (BT_valtype None) (PrimStrings.abort glob_out_of_mem))])).
    { apply rt_step. constructor. apply rs_if_true. discriminate. }
    eapply rt_trans with (y := (hs,sr,fr,[AI_label 0 [] (map AI_basic (PrimStrings.abort glob_out_of_mem))])).
    { apply rt_step. eapply r_block with (vs:=[]) (t1s:=[]) (t2s:=[]); reflexivity. }
    apply reduce_trans_label0. apply app_trans with (es := [AI_basic (BI_const_num (VAL_int32 (N_to_i32 1)));
        AI_basic (BI_global_set glob_out_of_mem)]) (es' := []) (les := [AI_basic BI_return]).
    apply rt_step. now apply r_global_set'.
Qed.

Lemma page_delta_reduce hs sr fr m pages :
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_tmp_i32 = Some (VAL_num (VAL_int32 (N_to_i32 pages))) ->
  mem_size m <= pages -> pages <= max_mem_pages ->
  run hs sr fr (PrimStrings.page_delta glob_tmp_i32)
    (VAL_int32 (N_to_i32 (pages - mem_size m))).
Proof.
  intros Hm Hp Hle Hb. change max_mem_pages with 30000 in Hb.
  apply (eval_bin_code hs sr fr [BI_global_get glob_tmp_i32] [BI_memory_size]
    T_i32 (Binop_i BOI_sub) (VAL_int32 (N_to_i32 pages)) (VAL_int32 (N_to_i32 (mem_size m))));
    try reflexivity.
  - apply rt_step. now apply r_global_get'.
  - apply rt_step. eapply r_memory_size; [exact Hm|reflexivity].
  - unfold N_to_i32. rewrite N2Z.inj_sub by assumption.
    change (Some (VAL_int32 (Wasm_int.Int32.repr
      (Wasm_int.Int32.unsigned (Wasm_int.Int32.repr (Z.of_N pages)) -
       Wasm_int.Int32.unsigned (Wasm_int.Int32.repr (Z.of_N (mem_size m)))))) =
      Some (VAL_int32 (Wasm_int.Int32.repr (Z.of_N pages - Z.of_N (mem_size m))))).
    now rewrite !Wasm_int.Int32.unsigned_repr by (change Wasm_int.Int32.max_unsigned with 4294967295%Z; lia).
Qed.

Lemma grow_pages_result hs sr fr m pages :
  let delta := pages - mem_size m in
  let code := map AI_basic (PrimStrings.grow_pages glob_tmp_i32 glob_out_of_mem) in
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_tmp_i32 = Some (VAL_num (VAL_int32 (N_to_i32 pages))) ->
  mem_size m <= pages -> pages <= max_mem_pages ->
  (forall sr', smem_grow sr (f_inst fr) delta = Some (sr',mem_size m) ->
    reduce_trans (hs,sr,fr,code) (hs,sr',fr,[])) /\
  (smem_grow sr (f_inst fr) delta = None -> forall sr',
    supdate_glob sr (f_inst fr) glob_out_of_mem (VAL_num (VAL_int32 (N_to_i32 1))) = Some sr' ->
    reduce_trans (hs,sr,fr,code) (hs,sr',fr,[AI_label 0 [] [AI_basic BI_return]])).
Proof.
  intros delta code Hm Hp Hle Hb. pose proof (page_delta_reduce hs sr fr m pages Hm Hp Hle Hb) as Hd.
  assert (Hu : Wasm_int.N_of_uint i32m (N_to_i32 delta) = delta).
  { cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id; [apply N2Z.id|].
    change Wasm_int.Int32.modulus with 4294967296%Z. change max_mem_pages with 30000 in Hb. unfold delta. lia. }
  set (neg := AI_basic (BI_const_num (VAL_int32 (Wasm_int.Int32.repr (-1))))).
  set (eqop := AI_basic (BI_relop T_i32 (Relop_i ROI_eq))).
  set (guard := AI_basic (BI_if (BT_valtype None) (PrimStrings.abort glob_out_of_mem) [])).
  set (prev := AI_basic (BI_const_num (VAL_int32 (N_to_i32 (mem_size m))))).
  set (arg := AI_basic (BI_const_num (VAL_int32 (N_to_i32 delta)))).
  assert (Hprefix : reduce_trans (hs,sr,fr,code)
    (hs,sr,fr,[arg;AI_basic BI_memory_grow;neg;eqop;guard])).
  { unfold code, PrimStrings.grow_pages. rewrite map_app.
    apply app_trans with (es := map AI_basic (PrimStrings.page_delta glob_tmp_i32))
      (es' := [arg]) (les := [AI_basic BI_memory_grow;neg;eqop;guard]). exact Hd. }
  split.
  - intros sr' Hgrow. eapply rt_trans; [exact Hprefix|].
    eapply rt_trans with (y := (hs,sr',fr,[prev;neg;eqop;guard])).
    { apply rt_step. apply r_elimr with (es := [arg;AI_basic BI_memory_grow]) (es' := [prev]) (les := [neg;eqop;guard]).
      apply r_memory_grow_success. now rewrite Hu. }
    assert (E : app_relop (Relop_i ROI_eq) (VAL_int32 (N_to_i32 (mem_size m)))
      (VAL_int32 (Wasm_int.Int32.repr (-1))) = false).
    { cbn. unfold Coqlib.proj_sumbool, Wasm_int.Int32.eq. cbn.
      rewrite Wasm_int.Int32.Z_mod_modulus_id by (change max_mem_pages with 30000 in Hb; change Wasm_int.Int32.modulus with 4294967296%Z; lia).
      destruct (Coqlib.zeq (Z.of_N (mem_size m)) 4294967295); [change max_mem_pages with 30000 in Hb; lia|reflexivity]. }
    eapply rt_trans with (y := (hs,sr',fr,[AI_basic (BI_const_num (VAL_int32 (wasm_bool false)));guard])).
    { apply rt_step. apply r_elimr with (es := [prev;neg;eqop]) (es' := [AI_basic (BI_const_num (VAL_int32 (wasm_bool false)))]) (les := [guard]).
      rewrite <- E. constructor. apply rs_relop; reflexivity. }
    eapply rt_trans with (y := (hs,sr',fr,[AI_basic (BI_block (BT_valtype None) [])])).
    { apply rt_step. constructor. apply rs_if_false. reflexivity. }
    eapply rt_trans with (y := (hs,sr',fr,[AI_label 0 [] []])).
    { apply rt_step. eapply r_block with (vs:=[]) (t1s:=[]) (t2s:=[]); reflexivity. }
    apply rt_step. constructor. apply rs_label_const. reflexivity.
  - intros Hgrow sr' Hupd. eapply rt_trans; [exact Hprefix|].
    eapply rt_trans with (y := (hs,sr,fr,[neg;neg;eqop;guard])).
    { apply rt_step. apply r_elimr with (es := [arg;AI_basic BI_memory_grow]) (es' := [neg]) (les := [neg;eqop;guard]).
      apply r_memory_grow_failure. now rewrite Hu. }
    eapply rt_trans with (y := (hs,sr,fr,[AI_basic (BI_const_num (VAL_int32 (wasm_bool true)));guard])).
    { apply rt_step. apply r_elimr with (es := [neg;neg;eqop]) (es' := [AI_basic (BI_const_num (VAL_int32 (wasm_bool true)))]) (les := [guard]).
      constructor. apply rs_relop; reflexivity. }
    eapply rt_trans with (y := (hs,sr,fr,[AI_basic (BI_block (BT_valtype None) (PrimStrings.abort glob_out_of_mem))])).
    { apply rt_step. constructor. apply rs_if_true. discriminate. }
    eapply rt_trans with (y := (hs,sr,fr,[AI_label 0 [] (map AI_basic (PrimStrings.abort glob_out_of_mem))])).
    { apply rt_step. eapply r_block with (vs:=[]) (t1s:=[]) (t2s:=[]); reflexivity. }
    apply reduce_trans_label0. apply app_trans with (es := [AI_basic (BI_const_num (VAL_int32 (N_to_i32 1)));
        AI_basic (BI_global_set glob_out_of_mem)]) (es' := []) (les := [AI_basic BI_return]).
    apply rt_step. now apply r_global_set'.
Qed.

Lemma needs_growth_reduce hs sr fr m pages :
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_tmp_i32 = Some (VAL_num (VAL_int32 (N_to_i32 pages))) ->
  pages <= max_mem_pages -> mem_size m <= max_mem_pages ->
  run hs sr fr (PrimStrings.needs_growth glob_tmp_i32)
    (VAL_int32 (wasm_bool (N.ltb (mem_size m) pages))).
Proof.
  intros Hm Hp Hb Hsize. change max_mem_pages with 30000 in Hb,Hsize.
  set (want := AI_basic (BI_const_num (VAL_int32 (N_to_i32 pages)))).
  set (size := AI_basic BI_memory_size).
  set (cur := AI_basic (BI_const_num (VAL_int32 (N_to_i32 (mem_size m))))).
  set (gt := AI_basic (BI_relop T_i32 (Relop_i (ROI_gt SX_U)))).
  eapply rt_trans with (y := (hs,sr,fr,[want;size;gt])).
  { apply rt_step. apply r_elimr with (es := [AI_basic (BI_global_get glob_tmp_i32)]) (es' := [want]) (les := [size;gt]).
    now apply r_global_get'. }
  eapply rt_trans with (y := (hs,sr,fr,[want;cur;gt])).
  { apply rt_step. apply r_eliml with (es := [size;gt]) (es' := [cur;gt]) (lconst := [want]); [reflexivity|].
    apply r_elimr with (es := [size]) (es' := [cur]) (les := [gt]).
    eapply r_memory_size; [exact Hm|reflexivity]. }
  assert (E : app_relop (Relop_i (ROI_gt SX_U)) (VAL_int32 (N_to_i32 pages))
    (VAL_int32 (N_to_i32 (mem_size m))) = N.ltb (mem_size m) pages).
  { change ((if Coqlib.zlt (Wasm_int.Int32.unsigned (N_to_i32 (mem_size m)))
                (Wasm_int.Int32.unsigned (N_to_i32 pages)) then true else false) = N.ltb (mem_size m) pages).
    unfold N_to_i32. rewrite !Wasm_int.Int32.unsigned_repr by (change Wasm_int.Int32.max_unsigned with 4294967295%Z; lia).
    destruct (Coqlib.zlt (Z.of_N (mem_size m)) (Z.of_N pages)); [symmetry; apply N.ltb_lt|symmetry; apply N.ltb_ge]; lia. }
  rewrite <- E. apply rt_step. constructor. apply rs_relop; reflexivity.
Qed.

Lemma ensure_pages_reduce hs sr fr m pages :
  let code := map AI_basic (PrimStrings.ensure_pages glob_tmp_i32 glob_out_of_mem) in
  let delta := pages - mem_size m in
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_tmp_i32 = Some (VAL_num (VAL_int32 (N_to_i32 pages))) ->
  pages <= max_mem_pages -> mem_size m <= max_mem_pages ->
  (pages <= mem_size m -> reduce_trans (hs,sr,fr,code) (hs,sr,fr,[])) /\
  (mem_size m < pages ->
    (forall sr', smem_grow sr (f_inst fr) delta = Some (sr',mem_size m) ->
      reduce_trans (hs,sr,fr,code) (hs,sr',fr,[])) /\
    (smem_grow sr (f_inst fr) delta = None -> forall sr',
      supdate_glob sr (f_inst fr) glob_out_of_mem (VAL_num (VAL_int32 (N_to_i32 1))) = Some sr' ->
      reduce_trans (hs,sr,fr,code) (hs,sr',fr,[AI_label 0 [] [AI_label 0 [] [AI_basic BI_return]]]))).
Proof.
  intros code delta Hm Hp Hb Hsize.
  pose proof (needs_growth_reduce hs sr fr m pages Hm Hp Hb Hsize) as Hcmp.
  unfold code, PrimStrings.ensure_pages. rewrite map_app.
  split.
  - intro Hle. rewrite (proj2 (N.ltb_ge _ _) Hle) in Hcmp.
    eapply rt_trans. apply app_trans. exact Hcmp.
    eapply rt_trans with (y := (hs,sr,fr,[AI_basic (BI_block (BT_valtype None) [])])).
    { apply rt_step. constructor. apply rs_if_false. reflexivity. }
    eapply rt_trans with (y := (hs,sr,fr,[AI_label 0 [] []])).
    { apply rt_step. eapply r_block with (vs:=[]) (t1s:=[]) (t2s:=[]); reflexivity. }
    apply rt_step. constructor. apply rs_label_const. reflexivity.
  - intro Hlt. rewrite (proj2 (N.ltb_lt _ _) Hlt) in Hcmp.
    set (body := PrimStrings.grow_pages glob_tmp_i32 glob_out_of_mem).
    assert (Henter : reduce_trans (hs,sr,fr,code) (hs,sr,fr,[AI_label 0 [] (map AI_basic body)])).
    { unfold code, PrimStrings.ensure_pages. rewrite map_app.
      eapply rt_trans. apply app_trans. exact Hcmp.
      eapply rt_trans with (y := (hs,sr,fr,[AI_basic (BI_block (BT_valtype None) body)])).
      - apply rt_step. constructor. apply rs_if_true. discriminate.
      - apply rt_step. eapply r_block with (vs:=[]) (t1s:=[]) (t2s:=[]); reflexivity. }
    destruct (grow_pages_result hs sr fr m pages Hm Hp ltac:(lia) Hb) as [Hok Hfail]. split.
    + intros sr' Hgrow. eapply rt_trans; [exact Henter|].
      eapply rt_trans with (y := (hs,sr',fr,[AI_label 0 [] []])).
      * apply reduce_trans_label0. now apply Hok.
      * apply rt_step. constructor. apply rs_label_const. reflexivity.
    + intros Hgrow sr' Hupd. eapply rt_trans; [exact Henter|].
      apply reduce_trans_label0. now apply Hfail.
Qed.

Lemma expr_global_set_reduce hs sr sr' fr code val idx :
  run hs sr fr code val ->
  supdate_glob sr (f_inst fr) idx (VAL_num val) = Some sr' ->
  reduce_trans (hs,sr,fr,map AI_basic (code ++ [BI_global_set idx])) (hs,sr',fr,[]).
Proof.
  intros He Hw. rewrite map_app. eapply rt_trans. apply app_trans. exact He.
  apply rt_step. now apply r_global_set'.
Qed.

(** Stop immediately before the conditional memory growth. On rejection
    the return is still inside the Wasm label introduced by [if]. *)
Lemma reserve_prefix_reduce hs sr fr base len :
  let stop := string_end (Z.of_N base) len in
  let cap := (Z.of_N max_mem_pages * 65536 - 32)%Z in
  let head := PrimStrings.aligned_end glob_mem_ptr glob_tmp1 ++ [BI_global_set glob_tmp2] in
  let check := PrimStrings.exceeds_limit glob_tmp2 max_mem_pages ++
      [BI_if (BT_valtype None) (PrimStrings.abort glob_out_of_mem) []] in
  let pages := PrimStrings.page_count glob_tmp2 ++ [BI_global_set glob_tmp_i32] in
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  sglob_val sr (f_inst fr) glob_tmp1 = Some (VAL_num (VAL_int64 (I64.repr len))) ->
  (Z.of_N base < 2^32)%Z -> (0 <= len < 2^63)%Z ->
  forall s1, supdate_glob sr (f_inst fr) glob_tmp2 (VAL_num (VAL_int64 (I64.repr stop))) = Some s1 ->
  ((stop <= cap)%Z -> forall s2, supdate_glob s1 (f_inst fr) glob_tmp_i32
     (VAL_num (VAL_int32 (Wasm_int.Int32.repr (required_pages stop)))) = Some s2 ->
     reduce_trans (hs,sr,fr,map AI_basic (head ++ check ++ pages)) (hs,s2,fr,[])) /\
  ((cap < stop)%Z -> forall s2, supdate_glob s1 (f_inst fr) glob_out_of_mem
     (VAL_num (VAL_int32 (N_to_i32 1))) = Some s2 ->
     reduce_trans (hs,sr,fr,map AI_basic (head ++ check)) (hs,s2,fr,[AI_label 0 [] [AI_basic BI_return]]) /\
     sglob_val s2 (f_inst fr) glob_out_of_mem = Some (VAL_num (VAL_int32 (N_to_i32 1)))).
Proof.
  intros stop cap head check pages Hhp Hlen Hb Hl s1 Hwrite.
  assert (Hhead : reduce_trans (hs,sr,fr,map AI_basic head) (hs,s1,fr,[])).
  { apply (expr_global_set_reduce hs sr s1 fr _ (VAL_int64 (I64.repr stop)) glob_tmp2);
      [now apply aligned_end_reduce|exact Hwrite]. }
  pose proof (update_global_get_same _ _ _ _ _ Hwrite) as Hstop.
  pose proof (string_end_spec (Z.of_N base) len) as [Hbounds _]. fold stop in Hbounds.
  destruct (limit_guard_reduce hs s1 fr stop Hstop ltac:(lia)) as [Hok Habort].
  split.
  - intros Hle s2 Hpages. rewrite !map_app.
    eapply rt_trans. apply app_trans. exact Hhead.
    eapply rt_trans with (y := (hs,s1,fr,map AI_basic pages)).
    + apply app_trans with (es := map AI_basic check) (es' := []) (les := map AI_basic pages). exact (Hok Hle).
    + eapply expr_global_set_reduce; [apply page_count_reduce; [exact Hstop|unfold cap in Hle; lia]|exact Hpages].
  - intros Hgt s2 Hoom. destruct (Habort Hgt s2 Hoom) as [Hr Ho]. split; [|exact Ho].
    rewrite map_app. eapply rt_trans. apply app_trans. exact Hhead. exact Hr.
Qed.

Definition char_byte (ch : PrimString.char63) := Integers.Byte.repr (Uint63.to_Z ch).
Lemma valid_char_bound ch : PrimStringAxioms.char63_valid ch -> (0 <= Uint63.to_Z ch < 256)%Z.
Proof.
  intro Hch. unfold PrimStringAxioms.char63_valid in Hch.
  apply (f_equal Uint63.to_Z) in Hch. rewrite Uint63.land_spec' in Hch.
  change (Z.land (Uint63.to_Z ch) (Z.ones 8) = Uint63.to_Z ch) in Hch.
  rewrite Z.land_ones in Hch by lia.
  pose proof (Z.mod_pos_bound (Uint63.to_Z ch) 256 ltac:(lia)) as Hr.
  change (Uint63.to_Z ch mod 256 = Uint63.to_Z ch)%Z in Hch. now rewrite Hch in Hr.
Qed.
Lemma serialise_char_byte ch :
  PrimStringAxioms.char63_valid ch ->
  bytes_takefill (Integers.Byte.repr 0) 1
    (serialise_i32 (Wasm_int.Int32.repr (Uint63.to_Z ch))) = [char_byte ch].
Proof.
  intros Hr%valid_char_bound.
  change ([Integers.Byte.repr (Wasm_int.Int32.unsigned (Wasm_int.Int32.repr (Uint63.to_Z ch)))] =
          [Integers.Byte.repr (Uint63.to_Z ch)]).
  unfold Wasm_int.Int32.unsigned, Wasm_int.Int32.repr. cbn [Wasm_int.Int32.intval].
  rewrite Wasm_int.Int32.Z_mod_modulus_id; [reflexivity|].
  change (-1 < Uint63.to_Z ch < 2 ^ 32)%Z. lia.
Qed.

Lemma store8_effect m base off ch :
  PrimStringAxioms.char63_valid ch ->
  base + off + 1 <= mem_length m ->
  exists m', store_packed m base off (serialise_i32 (Wasm_int.Int32.repr (Uint63.to_Z ch))) 1 = Some m' /\
    mem_length m' = mem_length m /\ meminst_type m' = meminst_type m /\
    mem_lookup (base+off) (meminst_data m') = Some (char_byte ch) /\
    forall a, a <> base+off -> mem_lookup a (meminst_data m') = mem_lookup a (meminst_data m).
Proof.
  intros Hch Hb. unfold store_packed, store.
  change (N.of_nat 1) with 1%N.
  rewrite (proj2 (N.leb_le _ _) Hb), serialise_char_byte by exact Hch. unfold write_bytes_meminst.
  destruct (write_bytes (meminst_data m) (base+off) [char_byte ch]) as [md|] eqn:Hw.
  - eexists; split; [reflexivity|]. split.
    + symmetry. exact (write_bytes_gen_preserve_length Hw).
    + split; [reflexivity|]. cbn [meminst_data]. split.
      * replace (base+off) with ((base+off)+0) at 1 by lia.
        exact (mem_update_gen_lookup Hw (i:=0) eq_refl).
      * intros a Hne. destruct (N.lt_ge_cases a (base+off)).
        -- eapply mem_update_gen_lookup_lt; eassumption.
        -- eapply mem_update_gen_lookup_ge; [exact Hw|cbn; lia].
  - exfalso. revert Hw. apply mem_update_gen_ib. exact Hb.
Qed.
Definition replace_memory (s : store_record) (m : meminst) :=
  upd_s_mem s (seq.set_nth m (s_mems s) 0 m).

Lemma replace_memory_twice s m m' :
  replace_memory (replace_memory s m) m' = replace_memory s m'.
Proof. destruct s as [fs ts ms gs es ds]. destruct ms; reflexivity. Qed.

Lemma literal_stores_reduce chars (state : host_state) fr base :
  forall off sr m,
  Forall PrimStringAxioms.char63_valid chars ->
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z ->
  base+off+N.of_nat (length chars) <= mem_length m ->
  exists sr' m',
    reduce_trans (state, sr, fr, map AI_basic (PrimStrings.literal_stores glob_mem_ptr off chars))
                 (state, sr', fr, []) /\
    smem sr' (f_inst fr) = Some m' /\
    sr' = replace_memory sr m' /\
    s_globals sr' = s_globals sr /\ s_funcs sr' = s_funcs sr /\
    mem_length m' = mem_length m /\ meminst_type m' = meminst_type m /\
    (forall i ch, nth_error chars i = Some ch ->
       mem_lookup (base+off+N.of_nat i) (meminst_data m') = Some (char_byte ch)) /\
    (forall a, a < base+off \/ base+off+N.of_nat (length chars) <= a ->
       mem_lookup a (meminst_data m') = mem_lookup a (meminst_data m)).
Proof.
  induction chars as [|ch tl IH]; intros off sr m Hvalid Hidx Hmem Hhp Hbase Hspace.
  - exists sr,m. split; [apply rt_refl|].
    split; first assumption. split.
    + unfold smem in Hmem. rewrite Hidx in Hmem. destruct sr as [fs ts ms gs es ds].
      destruct ms; cbn in Hmem; try discriminate. injection Hmem as ->. reflexivity.
    + repeat split; auto. intros [|i] c Hbad; discriminate.
  - inversion Hvalid as [|? ? Hch Htl]; subst.
    rewrite length_cons, Nat2N.inj_succ in Hspace.
    destruct (store8_effect m base off ch Hch ltac:(lia))
      as [m1 [Hw [Hlen [Htype [Hbyte Hframe]]]]].
    set (sr1 := upd_s_mem sr (seq.set_nth m1 (s_mems sr) 0 m1)).
    assert (Hstore : smem_store_packed sr (f_inst fr)
      (Wasm_int.N_of_uint i32m (N_to_i32 base)) off
      (VAL_int32 (Wasm_int.Int32.repr (Uint63.to_Z ch))) Tp_i8 = Some sr1).
    { replace (Wasm_int.N_of_uint i32m (N_to_i32 base)) with base.
      2: { cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id by lia. now rewrite N2Z.id. }
      unfold smem in Hmem. unfold smem_store_packed. rewrite Hidx in Hmem |- *.
      destruct (s_mems sr) eqn:Hms; cbn in Hmem; try discriminate.
      injection Hmem as ->. change (match store_packed m base off
        (serialise_i32 (Wasm_int.Int32.repr (Uint63.to_Z ch))) 1 with
        | Some m' => Some (upd_s_mem sr (seq.set_nth m' (m :: l) 0 m'))
        | None => None end = Some sr1). rewrite Hw.
      reflexivity. }
    assert (Hm1 : smem sr1 (f_inst fr) = Some m1).
    { unfold smem in Hmem |- *. rewrite Hidx in Hmem |- *.
      unfold sr1. cbn. now destruct (s_mems sr). }
    destruct (IH (N.succ off) sr1 m1 Htl Hidx Hm1 Hhp Hbase ltac:(lia))
      as [sr' [m' [Hrun [Hm' [Hreplace [Hgs [Hfs [Hlen' [Htype' [Hchars Houtside]]]]]]]]]].
    exists sr',m'. split.
    { eapply rt_trans; last exact Hrun.
      apply app_trans with (es := map AI_basic
        [BI_global_get glob_mem_ptr; BI_const_num (VAL_int32 (Wasm_int.Int32.repr (Uint63.to_Z ch)));
         BI_store T_i32 (Some Tp_i8) {| memarg_offset := off; memarg_align := 0 |}])
        (es' := []) (les := map AI_basic (PrimStrings.literal_stores glob_mem_ptr (N.succ off) tl)).
      eapply rt_trans with (y := (state, sr, fr, map AI_basic
        [BI_const_num (VAL_int32 (N_to_i32 base)); BI_const_num (VAL_int32 (Wasm_int.Int32.repr (Uint63.to_Z ch)));
         BI_store T_i32 (Some Tp_i8) {| memarg_offset := off; memarg_align := 0 |}])).
      { apply rt_step. apply r_elimr with (es := [AI_basic (BI_global_get glob_mem_ptr)])
          (es' := [AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))])
          (les := map AI_basic [BI_const_num (VAL_int32 (Wasm_int.Int32.repr (Uint63.to_Z ch)));
            BI_store T_i32 (Some Tp_i8) {| memarg_offset := off; memarg_align := 0 |}]).
        apply r_global_get'. exact Hhp. }
      apply rt_step. apply r_store_packed_success; [exact Hstore|reflexivity]. }
    split; [exact Hm'|]. split; [rewrite Hreplace; apply replace_memory_twice|].
    split; [exact Hgs|]. split; [exact Hfs|].
    split; [congruence|]. split; [congruence|]. split.
    + intros [|i] c Hc.
      * injection Hc as <-. rewrite N.add_0_r, Houtside; [exact Hbyte|left; lia].
      * replace (base+off+N.of_nat (S i)) with (base+N.succ off+N.of_nat i) by lia.
        now apply Hchars.
    + intros a Ha. rewrite length_cons, Nat2N.inj_succ in Ha.
      rewrite Houtside; [apply Hframe; lia|lia].
Qed.
Corollary literal_payload_reduce str state fr base sr m :
  let len := Z.to_N (Uint63.to_Z (PrimString.length str)) in
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z ->
  base+8+len <= mem_length m ->
  exists sr' m',
    reduce_trans (state, sr, fr, map AI_basic
      (PrimStrings.literal_stores glob_mem_ptr 8 (PrimStringAxioms.to_list str)))
      (state, sr', fr, []) /\
    smem sr' (f_inst fr) = Some m' /\
    sr' = replace_memory sr m' /\
    s_globals sr' = s_globals sr /\ s_funcs sr' = s_funcs sr /\
    mem_length m' = mem_length m /\ meminst_type m' = meminst_type m /\
    (forall i, (Uint63.to_Z i < Uint63.to_Z (PrimString.length str))%Z ->
      mem_lookup (base+8+Z.to_N (Uint63.to_Z i)) (meminst_data m') =
      Some (char_byte (PrimString.get str i))) /\
    (forall a, a < base+8 \/ base+8+len <= a ->
      mem_lookup a (meminst_data m') = mem_lookup a (meminst_data m)).
Proof.
  intros len Hidx Hm Hhp Hb Hroom.
  assert (Hl : N.of_nat (length (PrimStringAxioms.to_list str)) = len).
  { rewrite <- PrimStringAxioms.length_spec. subst len. lia. }
  destruct (literal_stores_reduce _ state fr base 8 sr m
      (PrimStringAxioms.to_list_char63_valid str) Hidx Hm Hhp Hb ltac:(lia))
     as [sr' [m' [Hr [Hm' [Hrep [Hg [Hf [Hlen [Ht [Hbytes Hframe]]]]]]]]]].
  exists sr',m'. repeat split; try assumption.
  - intros i Hi. destruct (PString.get_spec_in_bounds str i Hi) as [_ Hnth].
    specialize (Hbytes _ _ Hnth).
    replace (Z.to_N (Uint63.to_Z i)) with (N.of_nat (Z.to_nat (Uint63.to_Z i))) by lia.
    exact Hbytes.
  - rewrite Hl in Hframe. exact Hframe.
Qed.
Lemma load_i32_last_byte m a b :
  a + 4 <= mem_length m ->
  mem_lookup (a + 3) (meminst_data m) = Some b ->
  exists w, load_i32 m a = Some (VAL_int32 w) /\
            Z.shiftr (Wasm_int.Int32.unsigned w) 24 = Integers.Byte.unsigned b.
Proof.
  intros Hb Hlast. unfold load_i32, load.
  change (a + (0 + 4)) with (a + 4).
  rewrite (proj2 (N.leb_le _ _) Hb), N.add_0_r.
  unfold read_bytes, those. cbn. rewrite Hlast.
  assert (Hin : forall i, i < 3 -> exists c, mem_lookup (a+i) (meminst_data m) = Some c).
  { intros i Hi. destruct (mem_lookup (a+i) (meminst_data m)) eqn:Hc; [eauto|].
    exfalso. apply (mem_lookup_ib (mem := meminst_data m) (i := a+i)); [|exact Hc].
    unfold mem_length in Hb. lia. }
  destruct (Hin 0 ltac:(lia)) as [c0 H0], (Hin 1 ltac:(lia)) as [c1 H1],
    (Hin 2 ltac:(lia)) as [c2 H2]. rewrite H0,H1,H2.
  eexists; split; [reflexivity|].
  change (Z.shiftr (Wasm_int.Int32.unsigned (Wasm_int.Int32.repr
    (Integers.Byte.unsigned c0 + (Integers.Byte.unsigned c1 +
     (Integers.Byte.unsigned c2 + (Integers.Byte.unsigned b + 0*256)*256)*256)*256))) 24 =
    Integers.Byte.unsigned b)%Z.
  pose proof (Integers.Byte.unsigned_range c0).
  pose proof (Integers.Byte.unsigned_range c1).
  pose proof (Integers.Byte.unsigned_range c2).
  pose proof (Integers.Byte.unsigned_range b).
  change Integers.Byte.modulus with 256%Z in *.
  unfold Wasm_int.Int32.unsigned, Wasm_int.Int32.repr. cbn [Wasm_int.Int32.intval].
  rewrite Wasm_int.Int32.Z_mod_modulus_id by (change Wasm_int.Int32.modulus with 4294967296%Z; lia).
  rewrite Z.shiftr_div_pow2 by lia. change (2^24)%Z with 16777216%Z. lia.
Qed.
Lemma payload_word_at str m base i :
  let len := Z.to_N (Uint63.to_Z (PrimString.length str)) in
  base + 8 + len <= mem_length m ->
  (Uint63.to_Z i < Z.of_N len)%Z ->
  mem_lookup (base+8+Z.to_N (Uint63.to_Z i)) (meminst_data m) =
    Some (char_byte (PrimString.get str i)) ->
  exists w, load_i32 m (base+5+Z.to_N (Uint63.to_Z i)) = Some (VAL_int32 w) /\
    Z.shiftr (Wasm_int.Int32.unsigned w) 24 = Uint63.to_Z (PrimString.get str i).
Proof.
  intros len Hb Hi Hbyte. pose proof (Uint63.to_Z_bounded i).
  replace (base+8+Z.to_N (Uint63.to_Z i)) with
    (base+5+Z.to_N (Uint63.to_Z i)+3) in Hbyte by lia.
  destruct (load_i32_last_byte m (base+5+Z.to_N (Uint63.to_Z i))
    (char_byte (PrimString.get str i)) ltac:(lia) Hbyte) as [w [Hw Hhi]].
  exists w. split; [exact Hw|]. rewrite Hhi. unfold char_byte.
  apply Integers.Byte.unsigned_repr. change Integers.Byte.max_unsigned with 255%Z.
  pose proof (valid_char_bound _ (PString.get_char63_valid str i)). lia.
Qed.
(** A byte-store frame also frames all the word loads used by the
    value relation (including loads whose address is unaligned). *)
Lemma load_i32_bytes_frame m m' a :
  mem_length m' = mem_length m ->
  (forall p, a <= p < a + 4 ->
     mem_lookup p (meminst_data m') = mem_lookup p (meminst_data m)) ->
  load_i32 m' a = load_i32 m a.
Proof.
  intros Hlen Hbytes. unfold load_i32, load. rewrite Hlen, N.add_0_r.
  unfold read_bytes, those. cbn.
  repeat rewrite Hbytes by lia. reflexivity.
Qed.
(** Both descriptor fields and all byte windows lie below the frontier.
    Reading each byte as the last byte of a word avoids reading padding. *)
Definition string_in_memory (str : PrimString.string) (m : meminst) (addr frontier : N) :=
  let len := Z.to_N (Uint63.to_Z (PrimString.length str)) in
  addr + 8 + len <= frontier /\
  load_i32 m addr = Some (VAL_int32 (N_to_i32 (addr + 8))) /\
  load_i32 m (addr + 4) = Some (VAL_int32 (N_to_i32 len)) /\
  forall i, (Uint63.to_Z i < Z.of_N len)%Z ->
    exists w, load_i32 m (addr + 5 + Z.to_N (Uint63.to_Z i)) = Some (VAL_int32 w) /\
      Z.shiftr (Wasm_int.Int32.unsigned w) 24 = Uint63.to_Z (PrimString.get str i).

Lemma literal_payload_related str state fr base sr m frontier :
  let len := Z.to_N (Uint63.to_Z (PrimString.length str)) in
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z ->
  base+8+len <= frontier -> frontier <= mem_length m ->
  load_i32 m base = Some (VAL_int32 (N_to_i32 (base+8))) ->
  load_i32 m (base+4) = Some (VAL_int32 (N_to_i32 len)) ->
  exists sr' m',
    reduce_trans (state, sr, fr, map AI_basic
      (PrimStrings.literal_stores glob_mem_ptr 8 (PrimStringAxioms.to_list str)))
      (state, sr', fr, []) /\
    smem sr' (f_inst fr) = Some m' /\ string_in_memory str m' base frontier /\
    sr' = replace_memory sr m' /\ s_globals sr' = s_globals sr /\ s_funcs sr' = s_funcs sr /\
    mem_length m' = mem_length m /\ meminst_type m' = meminst_type m /\
    (forall a, a + 4 <= base -> load_i32 m' a = load_i32 m a) /\
    (forall a, a + 8 <= base -> load_i64 m' a = load_i64 m a).
Proof.
  intros len Hidx Hmem Hhp Hb Hfront Hroom Hptr Hlength.
  destruct (literal_payload_reduce str state fr base sr m Hidx Hmem Hhp Hb ltac:(lia))
    as [sr' [m' [Hr [Hm [Hrep [Hg [Hf [Hsize [Ht [Hbytes Hframe]]]]]]]]]].
  assert (Hwords : forall a, a+4 <= base+8 -> load_i32 m' a = load_i32 m a).
  { intros a Ha. apply load_i32_bytes_frame; auto. intros. apply Hframe. left. lia. }
  exists sr',m'. split; [exact Hr|]. split; [exact Hm|]. split.
  - split; [exact Hfront|]. rewrite !Hwords by lia. split; [exact Hptr|].
    split; [exact Hlength|]. intros i Hi. apply payload_word_at; try lia.
    apply Hbytes. pose proof (Uint63.to_Z_bounded (PrimString.length str)).
    unfold len in Hi. lia.
  - repeat split; auto.
    + intros. apply Hwords. lia.
    + intros a Ha. unfold load_i64, load. rewrite Hsize, N.add_0_r.
      unfold read_bytes, those. cbn. repeat rewrite Hframe by (left; lia). reflexivity.
Qed.

(** Recover the byte needed by [i64.load8_u] from the framed word used
    in the value relation. No constraint is needed on trailing padding. *)
Lemma related_string_byte str m base frontier i :
  string_in_memory str m base frontier -> frontier <= mem_length m ->
  (Uint63.to_Z i < Uint63.to_Z (PrimString.length str))%Z ->
  mem_lookup (base+8+Z.to_N (Uint63.to_Z i)) (meminst_data m) =
    Some (char_byte (PrimString.get str i)).
Proof.
  intros [Hend [_ [_ Hwords]]] Hfront Hi.
  pose proof (Uint63.to_Z_bounded i). pose proof (Uint63.to_Z_bounded (PrimString.length str)).
  set (a := base+5+Z.to_N (Uint63.to_Z i)).
  assert (Hb : a + 4 <= mem_length m) by (unfold a; lia).
  replace (base+8+Z.to_N (Uint63.to_Z i)) with (a+3) by (unfold a; lia).
  destruct (mem_lookup (a+3) (meminst_data m)) as [b|] eqn:Eb.
  - destruct (load_i32_last_byte _ _ _ Hb Eb) as [v [Hv Hhi]].
    destruct (Hwords i ltac:(lia)) as [w [Hw Hch]]. fold a in Hw.
    rewrite Hw in Hv. injection Hv as <-. rewrite Hhi in Hch.
    unfold char_byte. rewrite <- Hch, Integers.Byte.repr_unsigned. reflexivity.
  - exfalso. apply (mem_lookup_ib (mem := meminst_data m) (i := a+3)); [unfold mem_length in Hb; lia|exact Eb].
Qed.

Lemma related_string_load8 str state sr fr m base frontier i :
  let addr := base+8+Z.to_N (Uint63.to_Z i) in
  string_in_memory str m base frontier -> smem sr (f_inst fr) = Some m ->
  frontier <= mem_length m -> (Z.of_N frontier < Wasm_int.Int32.modulus)%Z ->
  (Uint63.to_Z i < Uint63.to_Z (PrimString.length str))%Z ->
  reduce state sr fr [AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)));
    AI_basic (BI_load T_i64 (Some (Tp_i8,SX_U)) {|memarg_offset:=0; memarg_align:=0|})]
    state sr fr [AI_basic (BI_const_num (VAL_int64 (I64.repr (Uint63.to_Z (PrimString.get str i)))))].
Proof.
  intros addr Hstr Hm Hspace Hlimit Hi.
  pose proof (related_string_byte _ _ _ _ _ Hstr Hspace Hi) as Eb. fold addr in Eb.
  destruct Hstr as [Hend _]. pose proof (Uint63.to_Z_bounded i).
  assert (Haddr : addr+1 <= frontier) by (unfold addr; lia).
  set (b := char_byte (PrimString.get str i)) in *.
  assert (Hr : load m addr 0 1 = Some [b]).
  { unfold load. change (0+1) with 1. rewrite (proj2 (N.leb_le (addr+1) (mem_length m)) ltac:(lia)), N.add_0_r.
    unfold read_bytes, those. cbn. now rewrite N.add_0_r, Eb. }
  set (bs := sign_extend_bytes SX_U 8 [b]).
  assert (Hd : wasm_deserialise bs T_i64 = VAL_int64 (I64.repr (Uint63.to_Z (PrimString.get str i)))).
  { change (VAL_int64 (I64.repr (Integers.Byte.unsigned b + 0)) = VAL_int64 (I64.repr (Uint63.to_Z (PrimString.get str i)))).
    rewrite Z.add_0_r. unfold b,char_byte. rewrite Integers.Byte.unsigned_repr; [reflexivity|].
    pose proof (valid_char_bound _ (PString.get_char63_valid str i)). change Integers.Byte.max_unsigned with 255%Z. lia. }
  rewrite <- Hd. apply r_load_packed_success with (m:=m); [exact Hm|].
  change (load_packed SX_U m (Wasm_int.N_of_uint i32m (N_to_i32 addr)) 0 1 8 = Some bs).
  replace (Wasm_int.N_of_uint i32m (N_to_i32 addr)) with addr by
    (cbn; rewrite Wasm_int.Int32.Z_mod_modulus_id by lia; now rewrite N2Z.id).
  unfold load_packed. now rewrite Hr.
Qed.

(** The two stores at the end of [reserve] use the same dynamic address
    with different static offsets. *)
Lemma descriptor_stores m base len :
  base + 8 <= mem_length m ->
  exists m1 m2,
    store m base 0 (serialise_num (VAL_int32 (N_to_i32 (base+8)))) 4 = Some m1 /\
    store m1 base 4 (serialise_num (VAL_int32 (N_to_i32 len))) 4 = Some m2 /\
    load_i32 m2 base = Some (VAL_int32 (N_to_i32 (base+8))) /\
    load_i32 m2 (base+4) = Some (VAL_int32 (N_to_i32 len)) /\
    mem_length m2 = mem_length m /\
    (forall a v, a+4 <= base -> load_i32 m a = Some v -> load_i32 m2 a = Some v) /\
    (forall a v, a+8 <= base -> load_i64 m a = Some v -> load_i64 m2 a = Some v).
Proof.
  intro Hspace.
  set (ptr := VAL_int32 (N_to_i32 (base+8))).
  set (n := VAL_int32 (N_to_i32 len)).
  assert (W : forall mem addr off v, typeof_num v = T_i32 ->
    addr+off+4 <= mem_length mem ->
    exists mem', store mem addr off (serialise_num v) 4 = Some mem').
  { intros mem addr off v Hv Hb. destruct v; try discriminate.
    destruct (store mem addr off (serialise_num (VAL_int32 i)) 4) eqn:E; [eauto|].
    exfalso. apply (enough_space_to_store mem addr off (serialise_num (VAL_int32 i))); assumption. }
  destruct (W m base 0 ptr eq_refl ltac:(lia)) as [m1 Hp].
  pose proof (store_length m m1 base 0 (serialise_num ptr) Hp) as Hm1.
  destruct (W m1 base 4 n eq_refl ltac:(lia)) as [m2 Hl].
  pose proof (store_length m1 m2 base 4 (serialise_num n) Hl) as Hm2.
  exists m1,m2. split; [exact Hp|]. split; [exact Hl|].
  assert (Hl' : store m1 (base+4) 0 (serialise_num n) 4 = Some m2).
  { unfold store in *. now rewrite N.add_0_r. }
  assert (Hread : forall mem mem' a (i : i32),
    store mem a 0 (serialise_num (VAL_int32 i)) 4 = Some mem' ->
    load_i32 mem' a = Some (VAL_int32 i)).
  { intros mem mem' a i Hw. rewrite (store_load_i32 mem mem' a
      (serialise_num (VAL_int32 i)) eq_refl Hw).
    f_equal. apply deserialise_serialise. reflexivity. }
  split.
  - eapply (load_store_load_i32 m1 m2 base (base+4) ptr (serialise_num n));
      [reflexivity|lia|eapply Hread; exact Hp|exact Hl'].
  - split; [eapply Hread; exact Hl'|]. split; [lia|]. split; intros a v Ha Hv.
    + eapply load_store_load_i32; [| | |exact Hl']; try reflexivity; try lia.
      eapply load_store_load_i32; [| | |exact Hp]; auto.
    + eapply load_store_load_i64; [| | |exact Hl']; try reflexivity; try lia.
      eapply load_store_load_i64; [| | |exact Hp]; auto.
Qed.
Lemma finish_reduce state sr sr' fr base frontier :
  (Z.of_N frontier < Wasm_int.Int64.modulus)%Z ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  sglob_val sr (f_inst fr) glob_tmp2 =
    Some (VAL_num (VAL_int64 (Wasm_int.Int64.repr (Z.of_N frontier)))) ->
  supdate_glob sr (f_inst fr) glob_mem_ptr (VAL_num (VAL_int32 (N_to_i32 frontier))) = Some sr' ->
  reduce_trans (state, sr, fr, map AI_basic (PrimStrings.finish glob_mem_ptr glob_tmp2))
               (state, sr', fr, [AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))]).
Proof.
  intros Hb Hptr Htmp Hupd.
  assert (Hwrap : eval_cvt T_i32 CVO_wrap None
    (VAL_int64 (Wasm_int.Int64.repr (Z.of_N frontier))) = Some (VAL_int32 (N_to_i32 frontier))).
  { cbn. now rewrite Wasm_int.Int64.Z_mod_modulus_id by lia. }
  set (getp := AI_basic (BI_global_get glob_mem_ptr)).
  set (gett := AI_basic (BI_global_get glob_tmp2)).
  set (wrap := AI_basic (BI_cvtop T_i32 CVO_wrap T_i64 None)).
  set (putp := AI_basic (BI_global_set glob_mem_ptr)).
  set (p := AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))).
  set (t := AI_basic (BI_const_num (VAL_int64 (Wasm_int.Int64.repr (Z.of_N frontier))))).
  set (q := AI_basic (BI_const_num (VAL_int32 (N_to_i32 frontier)))).
  eapply rt_trans with (y := (state,sr,fr,[p;gett;wrap;putp])).
  { apply rt_step. apply r_elimr with (es := [getp]) (es' := [p]) (les := [gett;wrap;putp]).
    now apply r_global_get'. }
  apply app_trans_const with (lconst := [p]) (es := [gett;wrap;putp]) (es' := []).
  - reflexivity.
  - eapply rt_trans with (y := (state,sr,fr,[t;wrap;putp])).
    { apply rt_step. apply r_elimr with (es := [gett]) (es' := [t]) (les := [wrap;putp]).
      now apply r_global_get'. }
    eapply rt_trans with (y := (state,sr,fr,[q;putp])).
    { apply rt_step. apply r_elimr with (es := [t;wrap]) (es' := [q]) (les := [putp]).
      constructor. apply rs_convert_success; [reflexivity|reflexivity|exact Hwrap]. }
    apply rt_step. now apply r_global_set'.
Qed.
Definition payload_effect str state fr base sr m stop code :=
  exists m', reduce_trans (state,sr,fr,map AI_basic code) (state,replace_memory sr m',fr,[]) /\
    smem (replace_memory sr m') (f_inst fr) = Some m' /\ string_in_memory str m' base stop /\
    mem_length m' = mem_length m /\ meminst_type m' = meminst_type m /\
    (forall a, a+4 <= base -> load_i32 m' a = load_i32 m a) /\
    (forall a, a+8 <= base -> load_i64 m' a = load_i64 m a).

Lemma payload_finish_reduce str state fr base sr m code :
  let len := Z.to_N (Uint63.to_Z (PrimString.length str)) in
  let stop := Z.to_N (string_end (Z.of_N base) (Z.of_N len)) in
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  sglob_val sr (f_inst fr) glob_tmp2 =
    Some (VAL_num (VAL_int64 (Wasm_int.Int64.repr (Z.of_N stop)))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z ->
  (Z.of_N stop < Wasm_int.Int32.modulus)%Z -> stop <= mem_length m ->
  payload_effect str state fr base sr m stop code ->
  exists sr' m',
    reduce_trans (state, sr, fr, map AI_basic
      (code ++ PrimStrings.finish glob_mem_ptr glob_tmp2))
      (state, sr', fr, [AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))]) /\
    smem sr' (f_inst fr) = Some m' /\ string_in_memory str m' base stop /\
    sglob_val sr' (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 stop))) /\
    supdate_glob (replace_memory sr m') (f_inst fr) glob_mem_ptr (VAL_num (VAL_int32 (N_to_i32 stop))) = Some sr' /\
    s_funcs sr' = s_funcs sr /\ mem_length m' = mem_length m /\ meminst_type m' = meminst_type m /\
    (forall a, a+4 <= base -> load_i32 m' a = load_i32 m a) /\
    (forall a, a+8 <= base -> load_i64 m' a = load_i64 m a).
Proof.
  intros len stop Hidx Hmem Hhp Hend Hb Hstop Hroom [m' [Hrun [Hm [Hstr [Hsize [Ht Hframe]]]]]].
  set (s := replace_memory sr m') in *.
  assert (Hg : s_globals s = s_globals sr) by reflexivity.
  assert (Hfs : s_funcs s = s_funcs sr) by reflexivity.
  assert (Hglobs : forall i, sglob_val s (f_inst fr) i = sglob_val sr (f_inst fr) i).
  { intros. unfold sglob_val, sglob, sglob_ind. now rewrite Hg. }
  assert (Hwrite : exists s', supdate_glob s (f_inst fr) glob_mem_ptr
    (VAL_num (VAL_int32 (N_to_i32 stop))) = Some s').
  { rewrite <- Hglobs in Hhp. unfold sglob_val, sglob in Hhp.
    unfold supdate_glob. destruct (sglob_ind s (f_inst fr) glob_mem_ptr); try discriminate.
    cbn [option_bind]. unfold supdate_glob_s. destruct (lookup_N (s_globals s) g);
      [eexists; reflexivity|discriminate]. }
  destruct Hwrite as [s' Hwrite]. exists s',m'. split.
  - rewrite map_app. eapply rt_trans.
    + apply app_trans. exact Hrun.
    + apply (finish_reduce state s s' fr base stop); try rewrite Hglobs; try assumption.
      change Wasm_int.Int32.modulus with 4294967296%Z in Hstop.
      change Wasm_int.Int64.modulus with 18446744073709551616%Z. lia.
  - rewrite <- (update_global_preserves_memory _ _ _ _ _ Hwrite).
    rewrite <- (update_global_preserves_funcs _ _ _ _ _ Hwrite).
    split; [exact Hm|]. split; [exact Hstr|]. split.
    + eapply update_global_get_same. exact Hwrite.
    + auto.
Qed.
(** Lift a linear-memory write to the module's unique memory. *)
Lemma lift_store32 sr inst m m' base off v :
  lookup_N (inst_mems inst) 0 = Some 0 ->
  smem sr inst = Some m ->
  store m base off (serialise_num (VAL_int32 v)) 4 = Some m' ->
  let sr' := upd_s_mem sr (seq.set_nth m' (s_mems sr) 0 m') in
  smem_store sr inst base off (VAL_int32 v) T_i32 = Some sr' /\
  smem sr' inst = Some m'.
Proof.
  intros Hi Hm Hw sr'. unfold smem in Hm |- *. unfold smem_store.
  rewrite Hi in Hm |- *. unfold sr'. destruct (s_mems sr) eqn:E; try discriminate.
  injection Hm as ->. split.
  - change (match store m base off (serialise_num (VAL_int32 v)) 4 with
      | Some m'' => Some (upd_s_mem sr (seq.set_nth m'' (m :: l) 0 m''))
      | None => None end = Some sr'). now rewrite Hw.
  - reflexivity.
Qed.
Lemma write_descriptor_reduce state sr fr m base len :
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  sglob_val sr (f_inst fr) glob_tmp1 =
    Some (VAL_num (VAL_int64 (Wasm_int.Int64.repr (Z.of_N len)))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z ->
  (Z.of_N len < Wasm_int.Int64.modulus)%Z ->
  base+8 <= mem_length m ->
  exists sr' m',
    reduce_trans (state,sr,fr,map AI_basic (PrimStrings.write_descriptor glob_mem_ptr glob_tmp1))
                 (state,sr',fr,[]) /\
    smem sr' (f_inst fr) = Some m' /\
    load_i32 m' base = Some (VAL_int32 (N_to_i32 (base+8))) /\
    load_i32 m' (base+4) = Some (VAL_int32 (N_to_i32 len)) /\
    sr' = replace_memory sr m' /\ lim_max (meminst_type m') = lim_max (meminst_type m) /\
    s_globals sr' = s_globals sr /\ s_funcs sr' = s_funcs sr /\
    mem_length m' = mem_length m /\
    (forall a v, a+4 <= base -> load_i32 m a = Some v -> load_i32 m' a = Some v) /\
    (forall a v, a+8 <= base -> load_i64 m a = Some v -> load_i64 m' a = Some v).
Proof.
  intros Hi Hm Hg Hn Hb Hl Hspace.
  destruct (descriptor_stores m base len Hspace) as [m1 [m2 [H1 [H2 [Hp [Hlen [Hsize Hframe]]]]]]].
  destruct (lift_store32 sr (f_inst fr) m m1 base 0 _ Hi Hm H1) as [Hw1 Hm1].
  set (s1 := upd_s_mem sr (seq.set_nth m1 (s_mems sr) 0 m1)) in *.
  destruct (lift_store32 s1 (f_inst fr) m1 m2 base 4 _ Hi Hm1 H2) as [Hw2 Hm2].
  set (s2 := upd_s_mem s1 (seq.set_nth m2 (s_mems s1) 0 m2)) in *.
  assert (Haddr : Wasm_int.N_of_uint i32m (N_to_i32 base) = base).
  { cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id by lia. apply N2Z.id. }
  assert (Hadd : Wasm_int.Int32.iadd (N_to_i32 base) (N_to_i32 8) = N_to_i32 (base+8)).
  { unfold N_to_i32 at 3. rewrite N2Z.inj_add.
    unfold Wasm_int.Int32.iadd, Wasm_int.Int32.add. cbn.
    now rewrite Wasm_int.Int32.Z_mod_modulus_id by lia. }
  assert (Hwrap : eval_cvt T_i32 CVO_wrap None
    (VAL_int64 (Wasm_int.Int64.repr (Z.of_N len))) = Some (VAL_int32 (N_to_i32 len))).
  { cbn. now rewrite Wasm_int.Int64.Z_mod_modulus_id by lia. }
  assert (Hs2 : s2 = replace_memory sr m2) by apply replace_memory_twice.
  assert (Hmax : lim_max (meminst_type m2) = lim_max (meminst_type m)).
  { unfold store, write_bytes_meminst in H1,H2.
    destruct (_ <=? _) in H1; try discriminate. destruct (write_bytes _ _ _) in H1; try discriminate.
    injection H1 as <-. destruct (_ <=? _) in H2; try discriminate. destruct (write_bytes _ _ _) in H2; try discriminate.
    injection H2 as <-. reflexivity. }
  exists s2,m2. split; [|repeat (split; try assumption; try reflexivity); tauto].
  set (hp := AI_basic (BI_global_get glob_mem_ptr)).
  set (tmp := AI_basic (BI_global_get glob_tmp1)).
  set (p := AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))).
  set (d := AI_basic (BI_const_num (VAL_int32 (N_to_i32 (base+8))))).
  set (eight := AI_basic (BI_const_num (VAL_int32 (N_to_i32 8)))).
  set (add := AI_basic (BI_binop T_i32 (Binop_i BOI_add))).
  set (wrap := AI_basic (BI_cvtop T_i32 CVO_wrap T_i64 None)).
  set (word := fun off => AI_basic (BI_store T_i32 None {|memarg_offset:=off;memarg_align:=2|})).
  set (wide := AI_basic (BI_const_num (VAL_int64 (Wasm_int.Int64.repr (Z.of_N len))))).
  set (n := AI_basic (BI_const_num (VAL_int32 (N_to_i32 len)))).
  eapply rt_trans with (y := (state,s1,fr,[hp;tmp;wrap;word 4])).
  { apply app_trans with (es := [hp;hp;eight;add;word 0]) (es' := []) (les := [hp;tmp;wrap;word 4]).
    eapply rt_trans with (y := (state,sr,fr,[p;hp;eight;add;word 0])).
    { apply rt_step. apply r_elimr with (es := [hp]) (es' := [p]) (les := [hp;eight;add;word 0]).
      now apply r_global_get'. }
    eapply rt_trans with (y := (state,sr,fr,[p;d;word 0])).
    { apply app_trans_const with (lconst := [p]) (es := [hp;eight;add;word 0]) (es' := [d;word 0]); [reflexivity|].
      apply app_trans with (es := [hp;eight;add]) (es' := [d]) (les := [word 0]).
      eapply rt_trans with (y := (state,sr,fr,[p;eight;add])).
      - apply rt_step. apply r_elimr with (es := [hp]) (es' := [p]) (les := [eight;add]). now apply r_global_get'.
      - apply rt_step. unfold d. rewrite <- Hadd. constructor. apply rs_binop_success; reflexivity. }
    apply rt_step. apply r_store_success. rewrite Haddr. exact Hw1. }
  eapply rt_trans with (y := (state,s1,fr,[p;tmp;wrap;word 4])).
  { apply rt_step. apply r_elimr with (es := [hp]) (es' := [p]) (les := [tmp;wrap;word 4]).
    apply r_global_get'. exact Hg. }
  eapply rt_trans with (y := (state,s1,fr,[p;n;word 4])).
  { apply app_trans_const with (lconst := [p]) (es := [tmp;wrap;word 4]) (es' := [n;word 4]); [reflexivity|].
    apply app_trans with (es := [tmp;wrap]) (es' := [n]) (les := [word 4]).
    eapply rt_trans with (y := (state,s1,fr,[wide;wrap])).
    - apply rt_step. apply r_elimr with (es := [tmp]) (es' := [wide]) (les := [wrap]). apply r_global_get'. exact Hn.
    - apply rt_step. constructor. apply rs_convert_success; [reflexivity|reflexivity|exact Hwrap]. }
  apply rt_step. apply r_store_success. rewrite Haddr. exact Hw2.
Qed.
End LiteralStores.
