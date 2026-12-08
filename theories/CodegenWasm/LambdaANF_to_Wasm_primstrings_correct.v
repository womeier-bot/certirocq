From Stdlib Require Import List ZArith Nnat Lia Uint63.
From Corelib Require PrimStringAxioms.
From Stdlib Require PString.
From compcert Require Import Integers.
From Wasm Require Import datatypes operations host opsem type_preservation.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm
  CodegenWasm.LambdaANF_to_Wasm_primstrings CodegenWasm.LambdaANF_to_Wasm_utils.
From Stdlib Require Import Relations.Relation_Operators.
From CertiRocq.CodegenWasm Require Import LambdaANF_to_Wasm_correct LambdaANF_to_Wasm_primops_correct.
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

From Stdlib Require Import List ZArith Nnat Lia Relations.Relation_Operators.
From compcert Require Import Integers.
From Stdlib Require Import Uint63 PString.
From Wasm Require Import datatypes operations host opsem type_preservation.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm
  CodegenWasm.LambdaANF_to_Wasm_utils.
Module BulkMemory.
Import ListNotations.
Local Open Scope N_scope.
Section Bulk.
Context `{ho : host}.
Definition low_byte (v : i32) := Byte.repr (Wasm_int.Int32.unsigned v).

Lemma store8_at s inst m dst v :
  lookup_N (inst_mems inst) 0 = Some 0 -> smem s inst = Some m ->
  dst < mem_length m ->
  exists m',
    smem_store_packed s inst dst 0 (VAL_int32 v) Tp_i8 = Some (replace_memory s m') /\
    smem (replace_memory s m') inst = Some m' /\
    mem_length m' = mem_length m /\ meminst_type m' = meminst_type m /\
    mem_lookup dst (meminst_data m') = Some (low_byte v) /\
    forall a, a <> dst -> mem_lookup a (meminst_data m') = mem_lookup a (meminst_data m).
Proof.
  intros Hi Hm Hb. unfold smem_store_packed, smem in *. rewrite Hi in Hm |- *. rewrite Hm.
  unfold store_packed,store. change (ssrnat.nat_of_bin (tp_length Tp_i8)) with 1%nat.
  change (N.of_nat 1) with 1.
  rewrite N.add_0_r. rewrite (proj2 (N.leb_le (dst+1) (mem_length m)) ltac:(lia)).
  assert (Ebyte : bytes_takefill (Byte.repr 0) 1 (serialise_num (VAL_int32 v)) = [low_byte v]) by reflexivity.
  change (Byte.repr 0) with #00 in Ebyte. rewrite Ebyte.
  unfold write_bytes_meminst. destruct (write_bytes (meminst_data m) dst [low_byte v]) as [md|] eqn:Hw.
  2: { exfalso. revert Hw. apply mem_update_gen_ib. change (dst+1 <= mem_length m). lia. }
  eexists. split; [reflexivity|]. split.
  - unfold replace_memory. cbn. now destruct (s_mems s).
  - split; [symmetry; exact (write_bytes_gen_preserve_length Hw)|]. split; [reflexivity|].
    cbn [meminst_data]. split.
    + replace dst with (dst+0) at 1 by lia. exact (mem_update_gen_lookup Hw (i:=0) eq_refl).
    + intros a Hne. destruct (N.lt_ge_cases a dst).
      * eapply mem_update_gen_lookup_lt; eassumption.
      * eapply mem_update_gen_lookup_ge; [exact Hw|cbn; lia].
Qed.

Definition fill_code d n v :=
  [AI_basic (BI_const_num (VAL_int32 (N_to_i32 d))); AI_basic (BI_const_num (VAL_int32 v));
   AI_basic (BI_const_num (VAL_int32 (N_to_i32 n))); AI_basic BI_memory_fill].
Lemma memory_fill_bytes hs f v count : forall s m dst,
  lookup_N (inst_mems (f_inst f)) 0 = Some 0 -> smem s (f_inst f) = Some m ->
  dst+N.of_nat count <= mem_length m -> (Z.of_N (mem_length m) < Wasm_int.Int32.modulus)%Z ->
  exists m',
    reduce_trans (hs,s,f,fill_code dst (N.of_nat count) v) (hs,replace_memory s m',f,[]) /\
    mem_length m' = mem_length m /\ meminst_type m' = meminst_type m /\
    (forall a, dst <= a < dst+N.of_nat count -> mem_lookup a (meminst_data m') = Some (low_byte v)) /\
    (forall a, a < dst \/ dst+N.of_nat count <= a -> mem_lookup a (meminst_data m') = mem_lookup a (meminst_data m)).
Proof.
  induction count as [|n IH]; intros s m dst Hi Hm Hb Hmax.
  assert (E : s = replace_memory s m).
  { unfold smem in Hm. rewrite Hi in Hm. destruct s as [fs ts ms gs es ds].
    destruct ms; cbn in Hm; try discriminate. injection Hm as ->. reflexivity. }
  - exists m. split.
    + rewrite <- E. apply rt_step. apply r_memory_fill_return with (mem:=m); [exact Hm| |reflexivity].
      cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id by lia. lia.
    + repeat split; auto; lia.
  - destruct (store8_at s (f_inst f) m dst v Hi Hm ltac:(lia))
      as [m1 [Hw [Hm1 [Hsize [Ht [Hbyte Houtside]]]]]].
    destruct (IH (replace_memory s m1) m1 (dst+1) Hi Hm1 ltac:(lia) ltac:(lia))
      as [m' [Hrun [Hsize' [Ht' [Hbytes Hframe]]]]].
    exists m'. split.
    + rewrite <- (replace_memory_twice s m1 m').
      set (step := [AI_basic (BI_const_num (VAL_int32 (N_to_i32 dst))); AI_basic (BI_const_num (VAL_int32 v));
                    AI_basic (BI_store T_i32 (Some Tp_i8) {|memarg_offset:=0; memarg_align:=0|})]).
      eapply rt_trans with (y:=(hs,s,f,step ++ fill_code (dst+1) (N.of_nat n) v)).
      * assert (U : forall k, k <= mem_length m ->
          Wasm_int.Z_of_uint i32m (N_to_i32 k) = Z.of_N k).
        { intros k Hk. apply Wasm_int.Int32.unsigned_repr. unfold Wasm_int.Int32.max_unsigned. lia. }
        apply rt_step. apply r_memory_fill_step with (mem:=m); [exact Hm| | | |];
          rewrite !U by lia; try lia; unfold N_to_i32;
          change (Wasm_int.int_of_Z i32m) with Wasm_int.Int32.repr; f_equal; lia.
      * eapply rt_trans; [|exact Hrun].
        apply app_trans with (es:=step) (es':=[]) (les:=fill_code (dst+1) (N.of_nat n) v).
        apply rt_step. apply r_store_packed_success; [|reflexivity]. cbn.
        rewrite Wasm_int.Int32.Z_mod_modulus_id by lia. now rewrite N2Z.id.
    + split; [congruence|]. split; [congruence|]. split.
      * intros a Ha. destruct (N.eq_dec a dst) as [->|Hne]; [rewrite Hframe; [exact Hbyte|lia]|apply Hbytes; lia].
      * intros a Ha. rewrite Hframe; [apply Houtside; lia|lia].
Qed.
Definition copy_code dst src count :=
  [AI_basic (BI_const_num (VAL_int32 (N_to_i32 dst))); AI_basic (BI_const_num (VAL_int32 (N_to_i32 src)));
   AI_basic (BI_const_num (VAL_int32 (N_to_i32 count))); AI_basic BI_memory_copy].

(** String copies always target a fresh region above the source. Wasm's
    operational rule traverses these ranges from the last byte down. *)
Lemma memory_copy_fresh hs f count : forall s m dst src,
  lookup_N (inst_mems (f_inst f)) 0 = Some 0 -> smem s (f_inst f) = Some m ->
  src+N.of_nat count <= dst -> dst+N.of_nat count <= mem_length m ->
  (Z.of_N (mem_length m) < Wasm_int.Int32.modulus)%Z ->
  exists m',
    reduce_trans (hs,s,f,copy_code dst src (N.of_nat count)) (hs,replace_memory s m',f,[]) /\
    mem_length m' = mem_length m /\ meminst_type m' = meminst_type m /\
    (forall i, i < N.of_nat count -> mem_lookup (dst+i) (meminst_data m') = mem_lookup (src+i) (meminst_data m)) /\
    (forall a, a < dst \/ dst+N.of_nat count <= a -> mem_lookup a (meminst_data m') = mem_lookup a (meminst_data m)).
Proof.
  induction count as [|n IH]; intros s m dst src Hi Hm Hsep Hb Hmax;
    assert (U : forall k, k <= mem_length m -> Wasm_int.Z_of_uint i32m (N_to_i32 k) = Z.of_N k)
      by (intros k Hk; apply Wasm_int.Int32.unsigned_repr; unfold Wasm_int.Int32.max_unsigned; lia).
  - assert (E : s = replace_memory s m).
    { unfold smem in Hm. rewrite Hi in Hm. destruct s as [fs ts ms gs es ds].
      destruct ms; cbn in Hm; try discriminate. injection Hm as ->. reflexivity. }
    exists m. split.
    + rewrite <- E. apply rt_step. apply r_memory_copy_return with (mem:=m); [exact Hm| | |];
        rewrite !U by lia; lia.
    + repeat split; auto; lia.
  - set (i := N.of_nat n).
    destruct (mem_lookup (src+i) (meminst_data m)) as [b|] eqn:Eb.
    2: { exfalso. apply (mem_lookup_ib (mem := meminst_data m) (i := src+i)); [change (src+i < mem_length m); unfold i; lia|exact Eb]. }
    set (bv := Wasm_int.Int32.repr (Byte.unsigned b)).
    assert (Ebyte : low_byte bv = b).
    { unfold low_byte,bv. rewrite Wasm_int.Int32.unsigned_repr; [apply Byte.repr_unsigned|].
      pose proof (Byte.unsigned_range b). change Byte.modulus with 256%Z in *.
      change Wasm_int.Int32.max_unsigned with 4294967295%Z. lia. }
    destruct (store8_at s (f_inst f) m (dst+i) bv Hi Hm ltac:(unfold i; lia))
      as [m1 [Hw [Hm1 [Hsize [Ht [Hbyte Houtside]]]]]]. rewrite Ebyte in Hbyte.
    destruct (IH (replace_memory s m1) m1 dst src Hi Hm1 ltac:(lia) ltac:(lia) ltac:(lia))
      as [m' [Hrun [Hsize' [Ht' [Hbytes Hframe]]]]]. fold i in Hrun,Hbytes,Hframe.
    exists m'. split.
    + rewrite <- (replace_memory_twice s m1 m').
      set (vn := fun k => AI_basic (BI_const_num (VAL_int32 (N_to_i32 k)))).
      set (arg := {|memarg_offset:=0; memarg_align:=0|}).
      set (ld := AI_basic (BI_load T_i32 (Some (Tp_i8,SX_U)) arg)).
      set (st := AI_basic (BI_store T_i32 (Some Tp_i8) arg)).
      set (valb := AI_basic (BI_const_num (VAL_int32 bv))).
      eapply rt_trans with (y:=(hs,s,f,[vn (dst+i);vn (src+i);ld;st] ++ copy_code dst src i)).
      * apply rt_step. apply r_memory_copy_backward with (mem:=m); [exact Hm| | | | | | |];
          rewrite !U by (unfold i; lia); try lia; unfold N_to_i32,i;
          change (Wasm_int.int_of_Z i32m) with Wasm_int.Int32.repr; f_equal; lia.
      * eapply rt_trans; [|exact Hrun].
        apply app_trans with (es:=[vn (dst+i);vn (src+i);ld;st]) (es':=[]) (les:=copy_code dst src i).
        eapply rt_trans with (y:=(hs,s,f,[vn (dst+i);valb;st])).
        -- apply rt_step. apply r_eliml with (es:=[vn (src+i);ld;st]) (es':=[valb;st]) (lconst:=[vn (dst+i)]); [reflexivity|].
           apply r_elimr with (es:=[vn (src+i);ld]) (es':=[valb]) (les:=[st]).
           set (bs := sign_extend_bytes SX_U 4 [b]).
           assert (E : wasm_deserialise bs T_i32 = VAL_int32 bv).
           { change (VAL_int32 (Wasm_int.Int32.repr (Byte.unsigned b + 0)) = VAL_int32 bv). now rewrite Z.add_0_r. }
           unfold valb. rewrite <- E. eapply r_load_packed_success; [exact Hm|].
           change (load_packed SX_U m (Wasm_int.N_of_uint i32m (N_to_i32 (src+i))) 0 1 4 = Some bs).
           change (Wasm_int.N_of_uint i32m (N_to_i32 (src+i))) with (Z.to_N (Wasm_int.Z_of_uint i32m (N_to_i32 (src+i)))).
           rewrite U by (unfold i; lia). rewrite N2Z.id. unfold load_packed,load.
           change (0+1) with 1. rewrite (proj2 (N.leb_le (src+i+1) (mem_length m)) ltac:(unfold i; lia)).
           rewrite N.add_0_r. unfold read_bytes,those. cbn. now rewrite N.add_0_r,Eb.
        -- apply rt_step. apply r_store_packed_success; [|reflexivity].
           change (smem_store_packed s (f_inst f) (Z.to_N (Wasm_int.Z_of_uint i32m (N_to_i32 (dst+i)))) 0 (VAL_int32 bv) Tp_i8 = Some (replace_memory s m1)).
           rewrite U by (unfold i; lia). now rewrite N2Z.id.
    + split; [congruence|]. split; [congruence|]. split.
      * intros j Hj. destruct (N.eq_dec j i) as [->|Hne].
        -- rewrite Hframe by lia. now rewrite Hbyte,Eb.
        -- rewrite Hbytes by (unfold i in *; lia). apply Houtside. unfold i in *. lia.
      * intros a Ha. rewrite Hframe; [apply Houtside|]; unfold i in *; lia.
Qed.
(** A bytewise postcondition shared by [memory.fill] and both copies
    in [cat]. The descriptor has already been installed by [reserve]. *)
Lemma bulk_payload_related str m m' base stop :
  let len := Z.to_N (Uint63.to_Z (PrimString.length str)) in
  base+8+len <= stop -> stop <= mem_length m ->
  mem_length m' = mem_length m ->
  load_i32 m base = Some (VAL_int32 (N_to_i32 (base+8))) ->
  load_i32 m (base+4) = Some (VAL_int32 (N_to_i32 len)) ->
  (forall a, a < base+8 -> mem_lookup a (meminst_data m') = mem_lookup a (meminst_data m)) ->
  (forall i, (Uint63.to_Z i < Z.of_N len)%Z ->
     mem_lookup (base+8+Z.to_N (Uint63.to_Z i)) (meminst_data m') = Some (char_byte (PrimString.get str i))) ->
  string_in_memory str m' base stop /\
  (forall a, a+4 <= base -> load_i32 m' a = load_i32 m a) /\
  (forall a, a+8 <= base -> load_i64 m' a = load_i64 m a).
Proof.
  intros len Hb Hspace Hsize Hptr Hlen Hframe Hbytes.
  assert (W : forall a, a+4 <= base+8 -> load_i32 m' a = load_i32 m a).
  { intros a Ha. apply load_i32_bytes_frame; [exact Hsize|intros; apply Hframe; lia]. }
  split.
  - split; [exact Hb|]. rewrite !W by lia. split; [exact Hptr|]. split; [exact Hlen|].
    intros i Hi. apply payload_word_at; [change (base+8+len <= mem_length m'); lia|exact Hi|now apply Hbytes].
  - split; [intros; apply W; lia|]. intros a Ha. unfold load_i64,load. rewrite Hsize,N.add_0_r.
    unfold read_bytes,those. cbn. repeat rewrite Hframe by lia. reflexivity.
Qed.

Lemma make_payload_reduce hs sr fr m base n c stop :
  let str := PrimString.make n c in
  let count := List.length (PrimStringAxioms.to_list str) in
  let len := N.of_nat count in
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 -> smem sr (f_inst fr) = Some m ->
  base+8+len <= stop -> stop <= mem_length m -> (Z.of_N (mem_length m) < Wasm_int.Int32.modulus)%Z ->
  load_i32 m base = Some (VAL_int32 (N_to_i32 (base+8))) ->
  load_i32 m (base+4) = Some (VAL_int32 (N_to_i32 len)) ->
  exists m',
    reduce_trans (hs,sr,fr,fill_code (base+8) len (Wasm_int.Int32.repr (Uint63.to_Z c)))
      (hs,replace_memory sr m',fr,[]) /\
    mem_length m' = mem_length m /\ meminst_type m' = meminst_type m /\
    string_in_memory str m' base stop /\
    (forall a, a+4 <= base -> load_i32 m' a = load_i32 m a) /\
    (forall a, a+8 <= base -> load_i64 m' a = load_i64 m a).
Proof.
  intros str count len Hi Hm Hb Hspace Hlim Hp Hl.
  destruct (memory_fill_bytes hs fr (Wasm_int.Int32.repr (Uint63.to_Z c)) count sr m (base+8)
    Hi Hm ltac:(change (base+8+len <= mem_length m); lia) Hlim)
    as [m' [Hr [Hsize [Ht [Hbytes Hframe]]]]]. fold len in Hr,Hbytes,Hframe.
  exists m'. split; [exact Hr|]. split; [exact Hsize|]. split; [exact Ht|].
  assert (Elen : Z.to_N (Uint63.to_Z (PrimString.length str)) = len).
  { rewrite PString.length_spec_Z. unfold len,count. lia. }
  apply bulk_payload_related; rewrite ?Elen; try assumption.
  - intros. apply Hframe. now left.
  - intros i Hj. pose proof (Uint63.to_Z_bounded i). rewrite Hbytes by lia.
    unfold len,count,str in Hj. rewrite PrimStringAxioms.make_spec,List.repeat_length in Hj.
    unfold str. rewrite PString.make_get_spec by lia. unfold low_byte,char_byte.
    rewrite Uint63.land_spec'. change (Uint63.to_Z 255%uint63) with (Z.ones 8).
    rewrite Z.land_ones by lia. rewrite Wasm_int.Int32.unsigned_repr_eq.
    f_equal. apply Byte.eqm_samerepr. unfold Byte.eqm, Zbits.eqmod.
    change (exists k:Z, (Uint63.to_Z c mod 4294967296 = k*256 + Uint63.to_Z c mod 256)%Z).
    exists ((Uint63.to_Z c / 256) - (Uint63.to_Z c / 4294967296)*16777216)%Z. lia.
Qed.
Lemma sub_payload_reduce hs sr fr m base source frontier s off n stop :
  let length := Uint63.to_Z (PrimString.length s) in
  let skip := Z.min length (Uint63.to_Z off) in
  let result := PrimString.sub s off n in
  let len := Z.to_N (Uint63.to_Z (PrimString.length result)) in
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 -> smem sr (f_inst fr) = Some m ->
  string_in_memory s m source frontier -> frontier <= base ->
  base+8+len <= stop -> stop <= mem_length m -> (Z.of_N (mem_length m) < Wasm_int.Int32.modulus)%Z ->
  load_i32 m base = Some (VAL_int32 (N_to_i32 (base+8))) ->
  load_i32 m (base+4) = Some (VAL_int32 (N_to_i32 len)) ->
  exists m',
    reduce_trans (hs,sr,fr,copy_code (base+8) (source+8+Z.to_N skip) len)
      (hs,replace_memory sr m',fr,[]) /\
    mem_length m' = mem_length m /\ meminst_type m' = meminst_type m /\
    string_in_memory result m' base stop /\
    (forall a, a+4 <= base -> load_i32 m' a = load_i32 m a) /\
    (forall a, a+8 <= base -> load_i64 m' a = load_i64 m a).
Proof.
  intros length skip result len Hidx Hm Hs Hfront Hb Hroom Hlim Hptr Hlen.
  assert (Len : (Z.of_N len = Z.min (Uint63.to_Z n) (length - skip))%Z).
  { unfold len,result. rewrite PString.length_spec_Z,PrimStringAxioms.sub_spec,List.length_firstn,List.length_skipn.
    unfold skip,length. rewrite PString.length_spec_Z. cbn [PrimStringAxioms.to_nat].
    pose proof (Uint63.to_Z_bounded n). pose proof (Uint63.to_Z_bounded off). lia. }
  pose proof (Uint63.to_Z_bounded (PrimString.length s)) as Bl. fold length in Bl.
  pose proof (Uint63.to_Z_bounded off) as Bo. pose proof (Uint63.to_Z_bounded n) as Bn.
  assert (Bskip : (0 <= skip <= length)%Z) by (unfold skip; lia).
  pose proof (proj1 Hs) as Hsrc. fold length in Hsrc.
  destruct (memory_copy_fresh hs fr (N.to_nat len) sr m (base+8) (source+8+Z.to_N skip)
    Hidx Hm ltac:(rewrite N2Nat.id; lia) ltac:(rewrite N2Nat.id; lia) Hlim)
    as [m' [Hr [Hsize [Ht [Hbytes Hframe]]]]]. rewrite !N2Nat.id in Hr,Hbytes,Hframe.
  exists m'. split; [exact Hr|]. split; [exact Hsize|]. split; [exact Ht|].
  apply bulk_payload_related; fold len; try assumption.
  - intros a Ha. apply Hframe. now left.
  - intros i Hi. pose proof (Uint63.to_Z_bounded i) as Bi. rewrite Hbytes by lia.
    assert (Eskip : skip = Uint63.to_Z off) by (unfold skip in *; lia).
    assert (Bsum : (Uint63.to_Z off + Uint63.to_Z i < Uint63.wB)%Z) by lia.
    assert (Esum : Uint63.to_Z (off+i)%uint63 = (Uint63.to_Z off + Uint63.to_Z i)%Z).
    { rewrite Uint63.add_spec. apply Z.mod_small. lia. }
    replace (source+8+Z.to_N skip+Z.to_N (Uint63.to_Z i)) with
      (source+8+Z.to_N (Uint63.to_Z (off+i)%uint63)) by lia.
    unfold result. rewrite PString.sub_get_spec by lia.
    apply (related_string_byte s m source frontier (off+i)%uint63); try assumption; [lia|fold length; lia].
Qed.
Lemma cat_payload_reduce hs sr fr m base ax ay frontier x y stop :
  let lx := Z.to_N (Uint63.to_Z (PrimString.length x)) in
  let result := PrimString.cat x y in
  let len := Z.to_N (Uint63.to_Z (PrimString.length result)) in
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 -> smem sr (f_inst fr) = Some m ->
  string_in_memory x m ax frontier -> string_in_memory y m ay frontier -> frontier <= base ->
  base+8+len <= stop -> stop <= mem_length m -> (Z.of_N (mem_length m) < Wasm_int.Int32.modulus)%Z ->
  load_i32 m base = Some (VAL_int32 (N_to_i32 (base+8))) ->
  load_i32 m (base+4) = Some (VAL_int32 (N_to_i32 len)) ->
  exists m1 m',
    reduce_trans (hs,sr,fr,copy_code (base+8) (ax+8) lx) (hs,replace_memory sr m1,fr,[]) /\
    reduce_trans (hs,replace_memory sr m1,fr,copy_code (base+8+lx) (ay+8) (len-lx)) (hs,replace_memory sr m',fr,[]) /\
    (forall a, a+4 <= base -> load_i32 m1 a = load_i32 m a) /\
    mem_length m' = mem_length m /\ meminst_type m' = meminst_type m /\
    string_in_memory result m' base stop /\
    (forall a, a+4 <= base -> load_i32 m' a = load_i32 m a) /\
    (forall a, a+8 <= base -> load_i64 m' a = load_i64 m a).
Proof.
  intros lx result len Hi Hm Hx Hy Hfront Hb Hroom Hlim Hptr Hlen.
  pose proof (proj1 Hx) as Hax. fold lx in Hax. pose proof (proj1 Hy) as Hay.
  set (ly := Z.to_N (Uint63.to_Z (PrimString.length y))) in *.
  pose proof (PString.valid_length x). pose proof (PString.valid_length y).
  pose proof (Uint63.to_Z_bounded (PrimString.length x)). pose proof (Uint63.to_Z_bounded (PrimString.length y)).
  assert (Len : len = N.min (Z.to_N (Uint63.to_Z PrimString.max_length)) (lx+ly)).
  { unfold len,result,lx,ly. rewrite PString.length_spec_Z,PrimStringAxioms.cat_spec,List.length_firstn,List.length_app.
    rewrite <- !PrimStringAxioms.length_spec. cbn [PrimStringAxioms.to_nat].
    pose proof (Uint63.to_Z_bounded PrimString.max_length). lia. }
  assert (L : lx <= len /\ len-lx <= ly) by (unfold lx,ly in *; lia).
  destruct (memory_copy_fresh hs fr (N.to_nat lx) sr m (base+8) (ax+8) Hi Hm
    ltac:(rewrite N2Nat.id; lia) ltac:(rewrite N2Nat.id; lia) Hlim)
    as [m1 [Hr1 [Hs1 [Ht1 [Hbytes1 Hframe1]]]]]. rewrite !N2Nat.id in Hr1,Hbytes1,Hframe1.
  assert (Hm1 : smem (replace_memory sr m1) (f_inst fr) = Some m1).
  { unfold smem,replace_memory. rewrite Hi. cbn. now destruct (s_mems sr). }
  destruct (memory_copy_fresh hs fr (N.to_nat (len-lx)) (replace_memory sr m1) m1 (base+8+lx) (ay+8) Hi Hm1
    ltac:(rewrite N2Nat.id; lia) ltac:(rewrite N2Nat.id; lia) ltac:(lia))
    as [m' [Hr2 [Hs2 [Ht2 [Hbytes2 Hframe2]]]]]. rewrite !N2Nat.id in Hr2,Hbytes2,Hframe2.
  rewrite replace_memory_twice in Hr2. exists m1,m'. split; [exact Hr1|]. split; [exact Hr2|].
  split; [intros a Ha; apply load_i32_bytes_frame; [exact Hs1|intros; apply Hframe1; left; lia]|].
  split; [congruence|]. split; [congruence|]. apply bulk_payload_related; fold len; try assumption; try congruence.
  - intros a Ha. rewrite Hframe2,Hframe1; [reflexivity|left; lia|left; lia].
  - intros i Bi. pose proof (Uint63.to_Z_bounded i).
    destruct (N.lt_ge_cases (Z.to_N (Uint63.to_Z i)) lx) as [Hl|Hr].
    + rewrite Hframe2 by (left; lia). rewrite Hbytes1 by exact Hl.
      unfold result. rewrite PString.cat_get_spec_l by (unfold lx in Hl; lia).
      eapply related_string_byte; [exact Hx|lia|unfold lx in Hl; lia].
    + set (j := (i - PrimString.length x)%uint63).
      assert (Ej : Uint63.to_Z j = (Uint63.to_Z i - Uint63.to_Z (PrimString.length x))%Z).
      { unfold j. rewrite Uint63.sub_spec. apply Z.mod_small. unfold lx in Hr. lia. }
      replace (base+8+Z.to_N (Uint63.to_Z i)) with (base+8+lx+Z.to_N (Uint63.to_Z j)) by (unfold lx; lia).
      rewrite Hbytes2 by (unfold lx in *; lia).
      rewrite Hframe1 by (left; unfold lx,ly in *; lia).
      unfold result. rewrite PString.cat_get_spec_r by (unfold lx in *; lia).
      eapply related_string_byte; [exact Hy|lia|fold j; unfold lx,ly in *; lia].
Qed.
End Bulk.
End BulkMemory.
Export BulkMemory.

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
Module StringAllocation.
Local Notation i64_glob gidx := (List.In gidx (glob_tmp1 :: glob_tmp2 :: glob_tmp3 :: glob_tmp4 :: nil)).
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
Lemma string_heap_grow sr fr m sr' pages size base :
  INV fenv sr fr ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z ->
  smem_grow sr (f_inst fr) pages = Some (sr',size) ->
  INV fenv sr' fr /\ size = mem_size m /\
  (exists m', smem sr' (f_inst fr) = Some m' /\ mem_size m' = (pages + size)%N) /\
  forall val wal, repr_val_LambdaANF_Wasm cenv fenv penv val sr (f_inst fr) wal ->
                  repr_val_LambdaANF_Wasm cenv fenv penv val sr' (f_inst fr) wal.
Proof.
  intros I Hm Hg Hb Hgrow. have I' := (smem_grow_preserves_INV cenv fenv penv) _ _ _ _ _ I Hgrow.
  split; first exact I'.
  destruct I as [_ [_ [_ [_ [_ [_ [Hlin [Hroom _]]]]]]]].
  destruct Hlin as [Hidx [m0 [Hm0 [sz [Hsz [Hmax Hbound]]]]]].
  assert (m0 = m) by congruence. subst m0 sz.
  have Hspace := Hroom base m Hm Hg ltac:(lia).
  have Hsmall := mem_length_upper_bound _ Hbound.
  unfold smem_grow in Hgrow. unfold smem in Hm. rewrite Hidx in Hm,Hgrow. cbn in Hgrow,Hm.
  rewrite Hm in Hgrow. destruct (mem_grow m pages) as [m'|] eqn:Hmem => //. inv Hgrow.
  assert (Hnew : smem (upd_s_mem sr (set_nth m' (s_mems sr) 0 m')) (f_inst fr) = Some m').
  { unfold smem. rewrite Hidx. cbn. by destruct (s_mems sr). }
  split; first reflexivity. split.
  - exists m'. split; first assumption. now apply LambdaANF_to_Wasm_utils.mem_grow_mem_size.
  - intros val wal Hv.
    have Hlen := LambdaANF_to_Wasm_utils.mem_grow_length _ _ _ Hmem.
    destruct I' as [_ [_ [_ [_ [_ [_ [Hlin _]]]]]]].
    destruct Hlin as [_ [m0 [H0 [sz [Hsz [_ Hbound']]]]]].
    assert (m0 = m') by congruence. subst m0 sz.
    have Hsmall' := mem_length_upper_bound _ Hbound'.
    change ((max_mem_pages + 1) * page_size)%N with 1966145536%N in Hsmall,Hsmall'.
    eapply (val_relation_depends_on_mem_smaller_than_gmp_and_funcs cenv fenv penv) with
      (m:=m) (m':=m') (gmp:=base) (gmp':=base). 11: exact Hv.
    + reflexivity.
    + unfold smem. rewrite Hidx. exact Hm.
    + exact Hnew.
    + exact Hg.
    + change Wasm_int.Int32.modulus with 4294967296%Z. lia.
    + exact Hg.
    + change Wasm_int.Int32.modulus with 4294967296%Z. lia.
    + lia.
    + intros. eapply mem_grow_load_pages; eauto; lia.
    + intros. eapply mem_grow_load_pages; eauto; lia.
Qed.

Lemma string_ensure_pages hs sr fr m base pages :
  let code := map AI_basic (PrimStrings.ensure_pages glob_tmp_i32 glob_out_of_mem) in
  INV fenv sr fr -> smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  sglob_val sr (f_inst fr) glob_tmp_i32 = Some (VAL_num (VAL_int32 (N_to_i32 pages))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z -> (pages <= max_mem_pages)%N ->
  (exists s' m', reduce_trans (hs,sr,fr,code) (hs,s',fr,[]) /\
    INV fenv s' fr /\ smem s' (f_inst fr) = Some m' /\ (pages * 65536 <= mem_length m')%N /\
    (forall g, sglob_val sr (f_inst fr) g = sglob_val s' (f_inst fr) g) /\
    s_funcs sr = s_funcs s' /\
    (forall val wal, repr_val_LambdaANF_Wasm cenv fenv penv val sr (f_inst fr) wal ->
                     repr_val_LambdaANF_Wasm cenv fenv penv val s' (f_inst fr) wal)) \/
  (exists s', reduce_trans (hs,sr,fr,code)
     (hs,s',fr,[AI_label 0 [] [AI_label 0 [] [AI_basic BI_return]]]) /\
   sglob_val s' (f_inst fr) glob_out_of_mem = Some (VAL_num (VAL_int32 (N_to_i32 1))) /\
   s_funcs sr = s_funcs s' /\
   (forall val wal, repr_val_LambdaANF_Wasm cenv fenv penv val sr (f_inst fr) wal ->
                    repr_val_LambdaANF_Wasm cenv fenv penv val s' (f_inst fr) wal)).
Proof.
  intros code I Hm Hg Hp Hb Hlimit.
  have J := I. destruct J as [_ [Hw [_ [_ [_ [_ [Hlin _]]]]]]].
  destruct Hlin as [Hidx [m0 [Hm0 [sz [Hsz [_ Hbound]]]]]]. assert (m0 = m) by congruence. subst m0 sz.
  destruct (ensure_pages_reduce hs sr fr m pages Hm Hp Hlimit Hbound) as [Hskip Hmore].
  destruct (N.le_gt_cases pages (mem_size m)) as [Hle|Hgt].
  - left. exists sr,m. split; first now apply Hskip.
    split; first exact I. split; first exact Hm. split.
    + unfold mem_size,page_size in Hle. lia.
    + auto.
  - destruct (Hmore Hgt) as [Hok Hoom].
    destruct (smem_grow sr (f_inst fr) (pages - mem_size m)) as [[s' old]|] eqn:E.
    + left. destruct (string_heap_grow sr fr m s' _ old base I Hm Hg Hb E)
        as [I' [-> [[m' [Hm' Hsize]] Hpres]]].
      exists s',m'. split; first now apply Hok.
      split; first exact I'. split; first exact Hm'. split.
      * unfold mem_size,page_size in Hsize,Hgt. lia.
      * split; first (intro g; eapply smem_grow_sglob_val; exact E).
        split; last exact Hpres. eapply smem_grow_funcs; exact E.
    + right. destruct (scratch_write_preserves_values cenv fenv penv sr fr base glob_out_of_mem (VAL_int32 (N_to_i32 1))
        I Hw ltac:(left; split; [cbn; tauto|reflexivity]) ltac:(discriminate) Hg Hb)
        as [s' [Hwrite [_ [Hfs Hpres]]]].
      exists s'. split; first now apply Hoom.
      split; first (eapply update_global_get_same; exact Hwrite). auto.
Qed.

(** The successful allocation tail, starting immediately after the memory
    size/grow check. The stack result is related by the same value relation
    that the continuation uses. *)
Definition string_writer str state fr base code (s0 : store_record) :=
  let len := Z.to_N (Uint63.to_Z (PrimString.length str)) in
  forall s m stop,
  INV fenv s fr -> values_preserved cenv fenv penv s0 s fr ->
  smem s (f_inst fr) = Some m ->
  sglob_val s (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  sglob_val s (f_inst fr) glob_tmp1 = Some (VAL_num (VAL_int64 (Wasm_int.Int64.repr (Z.of_N len)))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z ->
  (base+8+len <= stop <= mem_length m)%N ->
  load_i32 m base = Some (VAL_int32 (N_to_i32 (base+8))) ->
  load_i32 m (base+4)%N = Some (VAL_int32 (N_to_i32 len)) ->
  payload_effect str state fr base s m stop code.

Lemma string_initialise str state fr base sr m code :
  let len := Z.to_N (Uint63.to_Z (PrimString.length str)) in
  let stop := Z.to_N (string_end (Z.of_N base) (Z.of_N len)) in
  lookup_N (inst_mems (f_inst fr)) 0%N = Some 0%N ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  sglob_val sr (f_inst fr) glob_tmp1 =
    Some (VAL_num (VAL_int64 (Wasm_int.Int64.repr (Z.of_N len)))) ->
  sglob_val sr (f_inst fr) glob_tmp2 =
    Some (VAL_num (VAL_int64 (Wasm_int.Int64.repr (Z.of_N stop)))) ->
  (exists n, base = 2*n)%N ->
  INV fenv sr fr ->
  string_writer str state fr base code sr ->
  (Z.of_N stop < Wasm_int.Int32.modulus)%Z -> (stop + 8 <= mem_length m)%N ->
  exists sr' m',
    reduce_trans (state,sr,fr,map AI_basic
      (PrimStrings.write_descriptor glob_mem_ptr glob_tmp1 ++
       code ++
       PrimStrings.finish glob_mem_ptr glob_tmp2))
      (state,sr',fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))]) /\
    repr_val_LambdaANF_Wasm cenv fenv penv (Vprim (AstCommon.primString;str)) sr' (f_inst fr) (Val_ptr base) /\
    smem sr' (f_inst fr) = Some m' /\ mem_length m' = mem_length m /\
    INV fenv sr' fr /\ sglob_val sr' (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 stop))) /\
    s_funcs sr' = s_funcs sr /\
    (forall val wal, repr_val_LambdaANF_Wasm cenv fenv penv val sr (f_inst fr) wal ->
                     repr_val_LambdaANF_Wasm cenv fenv penv val sr' (f_inst fr) wal).
Proof.
  intros len stop Hi Hm Hg Hn He Hal I Writer Hsmall Hroom.
  pose proof (string_end_spec (Z.of_N base) (Z.of_N len)) as [Hbound Hmultiple].
  assert (Hb : (base+8+len <= stop)%N) by (unfold stop; lia).
  assert (Hbase : (Z.of_N base < Wasm_int.Int32.modulus)%Z) by lia.
  assert (Hlen : (Z.of_N len < Wasm_int.Int64.modulus)%Z).
  { change Wasm_int.Int32.modulus with 4294967296%Z in Hsmall.
    change Wasm_int.Int64.modulus with 18446744073709551616%Z. lia. }
  destruct (write_descriptor_reduce state sr fr m base len Hi Hm Hg Hn Hbase Hlen ltac:(lia))
    as [sd [md [Hd [Hmd [Hptr [Hlength [Hsd [Hmaxd [Hglobs [Hfd [Hsize [HF4 HF8]]]]]]]]]]]].
  assert (Hglobals : forall i, sglob_val sd (f_inst fr) i = sglob_val sr (f_inst fr) i).
  { intros. unfold sglob_val, sglob, sglob_ind. now rewrite Hglobs. }
  have J := I. destruct J as [_ [_ [_ [_ [_ [_ [Hlin _]]]]]]].
  destruct Hlin as [Hidx [m0 [Hm0 [sz [Hsz [Hmax Hpages]]]]]]. assert (m0 = m) by congruence. subst m0 sz.
  assert (Id : INV fenv sd fr).
  { rewrite Hsd. eapply (update_mem_preserves_INV cenv fenv penv) with (m:=m) (m':=md) (vd:=md);
      [exact I|exact Hm|lia|congruence| |reflexivity].
    exists (mem_size m). split; last assumption. unfold mem_size. now rewrite Hsize. }
  assert (Pd : values_preserved cenv fenv penv sr sd fr).
  { intros val wal Hv. have B := mem_length_upper_bound _ Hpages.
    change ((max_mem_pages + 1) * page_size)%N with 1966145536%N in B.
    eapply (val_relation_depends_on_mem_smaller_than_gmp_and_funcs cenv fenv penv) with
      (m:=m) (m':=md) (gmp:=base) (gmp':=base). 11: exact Hv.
    - congruence.
    - exact Hm.
    - exact Hmd.
    - exact Hg.
    - change Wasm_int.Int32.modulus with 4294967296%Z. lia.
    - now rewrite Hglobals.
    - change Wasm_int.Int32.modulus with 4294967296%Z. lia.
    - lia.
    - intros a Ha. destruct (enough_space_to_load m a ltac:(lia)) as [u Hu]. rewrite Hu. symmetry. now apply HF4.
    - intros a Ha. destruct (enough_space_to_load_i64 m a ltac:(lia)) as [u Hu]. rewrite Hu. symmetry. now apply HF8. }
  have Payload := Writer sd md stop Id Pd Hmd ltac:(now rewrite Hglobals) ltac:(now rewrite Hglobals)
      Hbase ltac:(fold len; lia) Hptr Hlength.
  destruct (payload_finish_reduce str state fr base sd md _ Hi Hmd
      ltac:(now rewrite Hglobals) ltac:(now rewrite Hglobals) Hbase Hsmall
      ltac:(change (stop <= mem_length md)%N; lia) Payload)
    as [sf [mf [Htail [Hmf [Hstr [Hstop [Hwrite [Hff [Hlenf [Ht [HF4' HF8']]]]]]]]]]].
  rewrite Hsd replace_memory_twice in Hwrite.
  assert (Im : INV fenv (replace_memory sr mf) fr).
  { eapply (update_mem_preserves_INV cenv fenv penv) with (m:=m) (m':=mf) (vd:=mf); [exact I|exact Hm|lia|congruence| |reflexivity].
    exists (mem_size m). split; last assumption. unfold mem_size. now rewrite Hlenf Hsize. }
  assert (Ifin : INV fenv sf fr).
  { assert (Hunique : forall n, VAL_int32 (N_to_i32 stop) = VAL_int32 (N_to_i32 n) ->
            (-1 < Z.of_N n < Wasm_int.Int32.modulus)%Z -> n = stop).
    { intros n Eq B. injection Eq as Eq.
      rewrite !Wasm_int.Int32.Z_mod_modulus_id in Eq; lia. }
    eapply (update_global_preserves_INV cenv fenv penv) with (m:=mf) (num:=VAL_int32 (N_to_i32 stop)); try exact Im; try exact Hwrite.
    - left. split; [apply (gmp_i32_glob cenv fenv penv)|reflexivity].
    - discriminate.
    - erewrite update_global_preserves_memory; [exact Hmf|exact Hwrite].
    - intros _ n [E B]. rewrite (Hunique n E B). lia.
    - intros _ n [E B]. rewrite (Hunique n E B). exists (stop / 2)%N.
      unfold stop. lia. }
  exists sf,mf. split.
  - rewrite map_cat. eapply rt_trans. eapply app_trans. exact Hd. exact Htail.
  - split.
    + eapply (Rstring_v cenv fenv penv) with (gmp:=stop) (m:=mf);
        [exact Hstop|lia|lia|exact Hal|exact Hmf|exact Hstr].
    + split; [exact Hmf|]. split; [lia|]. split; [exact Ifin|]. split; [exact Hstop|]. split; first congruence.
      intros val wal Hv. have Hsmallmem := mem_length_upper_bound _ Hpages.
      change ((max_mem_pages + 1) * page_size)%N with 1966145536%N in Hsmallmem.
      eapply (val_relation_depends_on_mem_smaller_than_gmp_and_funcs cenv fenv penv) with
        (m:=m) (m':=mf) (gmp:=base) (gmp':=stop). 11: exact Hv.
      * congruence.
      * exact Hm.
      * exact Hmf.
      * exact Hg.
      * change Wasm_int.Int32.modulus with 4294967296%Z. lia.
      * exact Hstop.
      * change Wasm_int.Int32.modulus with 4294967296%Z. lia.
      * lia.
      * intros a Ha. rewrite (HF4' a Ha).
        destruct (enough_space_to_load m a ltac:(lia)) as [w Hw].
        rewrite Hw. symmetry. now apply HF4.
      * intros a Ha. rewrite (HF8' a Ha).
        destruct (enough_space_to_load_i64 m a ltac:(lia)) as [w Hw].
        rewrite Hw. symmetry. now apply HF8.
  Unshelve. all: assumption.
Qed.

Lemma string_prepare str hs sr fr base len_code :
  let len := Uint63.to_Z (PrimString.length str) in
  let stop := string_end (Z.of_N base) len in
  let init := len_code ++ [BI_global_set glob_tmp1] in
  let align := PrimStrings.aligned_end glob_mem_ptr glob_tmp1 ++ [BI_global_set glob_tmp2] in
  INV fenv sr fr ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z ->
  reduce_trans (hs,sr,fr,map AI_basic len_code) (hs,sr,fr,[AI_basic (BI_const_num (VAL_int64 (Wasm_int.Int64.repr len)))]) ->
  exists s2, reduce_trans (hs,sr,fr,map AI_basic (init ++ align)) (hs,s2,fr,[]) /\
    INV fenv s2 fr /\
    sglob_val s2 (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) /\
    sglob_val s2 (f_inst fr) glob_tmp1 = Some (VAL_num (VAL_int64 (Wasm_int.Int64.repr len))) /\
    sglob_val s2 (f_inst fr) glob_tmp2 = Some (VAL_num (VAL_int64 (Wasm_int.Int64.repr stop))) /\
    s_funcs s2 = s_funcs sr /\
    (forall val wal, repr_val_LambdaANF_Wasm cenv fenv penv val sr (f_inst fr) wal ->
                     repr_val_LambdaANF_Wasm cenv fenv penv val s2 (f_inst fr) wal).
Proof.
  intros len stop init align I Hg Hb Hlen_code.
  assert (W : forall s, INV fenv s fr -> forall g, i64_glob g -> global_var_w g s fr).
  { intros s J. do 15 (apply proj2 in J). exact J. }
  assert (ND : forall s, INV fenv s fr -> NoDup (inst_globals (f_inst fr))).
  { intros s J. destruct J as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [H _]]]]]]]]]]]. exact H. }
  destruct (scratch_write_preserves_values cenv fenv penv sr fr base glob_tmp1 (VAL_int64 (Wasm_int.Int64.repr len))
    I (W sr I _ ltac:(cbn; tauto)) ltac:(right; split; [cbn; tauto|reflexivity]) ltac:(discriminate) Hg Hb)
    as [s1 [Hw1 [J1 [Hfs1 Hpres1]]]]. specialize (J1 ltac:(discriminate)).
  have Hlen := update_global_get_same _ _ _ _ _ Hw1.
  have Hg1 := update_global_get_other glob_mem_ptr glob_tmp1 sr s1 fr _ _ (ND sr I) ltac:(discriminate) Hg Hw1.
  destruct (scratch_write_preserves_values cenv fenv penv s1 fr base glob_tmp2 (VAL_int64 (Wasm_int.Int64.repr stop))
    J1 (W s1 J1 glob_tmp2 ltac:(cbn; tauto)) ltac:(right; split; [cbn; tauto|reflexivity]) ltac:(discriminate) Hg1 Hb)
    as [s2 [Hw2 [J2 [Hfs2 Hpres2]]]]. specialize (J2 ltac:(discriminate)).
  exists s2. split.
  - rewrite map_cat. eapply rt_trans with (y := (hs,s1,fr,map AI_basic align)).
    + apply app_trans with (es := map AI_basic init) (es' := []) (les := map AI_basic align).
      eapply expr_global_set_reduce; [exact Hlen_code|exact Hw1].
    + eapply expr_global_set_reduce; last exact Hw2. apply aligned_end_reduce; try assumption.
      unfold len. apply Uint63.to_Z_bounded.
  - split; first exact J2. split.
    + exact (update_global_get_other glob_mem_ptr glob_tmp2 _ _ _ _ _ (ND s1 J1) ltac:(discriminate) Hg1 Hw2).
    + split.
      * exact (update_global_get_other glob_tmp1 glob_tmp2 _ _ _ _ _ (ND s1 J1) ltac:(discriminate) Hlen Hw2).
      * split; first (eapply update_global_get_same; exact Hw2).
        split; first congruence. auto.
Qed.

Lemma allocating_string_reduces str hs sr fr base len_code body :
  let code := len_code ++ [BI_global_set glob_tmp1] ++ PrimStrings.reserve glob_mem_ptr glob_tmp_i32 glob_out_of_mem
                glob_tmp1 glob_tmp2 max_mem_pages ++ body ++ PrimStrings.finish glob_mem_ptr glob_tmp2 in
  let preserves := fun s' => forall val wal, repr_val_LambdaANF_Wasm cenv fenv penv val sr (f_inst fr) wal ->
                             repr_val_LambdaANF_Wasm cenv fenv penv val s' (f_inst fr) wal in
  INV fenv sr fr ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z ->
  reduce_trans (hs,sr,fr,map AI_basic len_code) (hs,sr,fr,[AI_basic (BI_const_num (VAL_int64 (Wasm_int.Int64.repr (Uint63.to_Z (PrimString.length str)))))]) ->
  string_writer str hs fr base body sr ->
  (exists s', reduce_trans (hs,sr,fr,map AI_basic code)
                 (hs,s',fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))]) /\
     INV fenv s' fr /\ s_funcs sr = s_funcs s' /\ preserves s' /\
     repr_val_LambdaANF_Wasm cenv fenv penv (Vprim (AstCommon.primString;str)) s' (f_inst fr) (Val_ptr base)) \/
  (forall k (lh:lholed k), exists s' k' (lh':lholed k'),
     reduce_trans (hs,sr,fr,lfill lh (map AI_basic code)) (hs,s',fr,lfill lh' [AI_basic BI_return]) /\
     s_funcs sr = s_funcs s' /\ preserves s' /\
     sglob_val s' (f_inst fr) glob_out_of_mem = Some (VAL_num (VAL_int32 (N_to_i32 1)))).
Proof.
  intros code preserves I Hg Hb Hlen_code Writer.
  set (len := Uint63.to_Z (PrimString.length str)).
  set (stop := string_end (Z.of_N base) len).
  set (cap := (Z.of_N max_mem_pages * 65536 - 32)%Z).
  set (start := (len_code ++ [BI_global_set glob_tmp1]) ++
                (PrimStrings.aligned_end glob_mem_ptr glob_tmp1 ++ [BI_global_set glob_tmp2])).
  set (guard := PrimStrings.exceeds_limit glob_tmp2 max_mem_pages ++
                [BI_if (BT_valtype None) (PrimStrings.abort glob_out_of_mem) []]).
  set (count := PrimStrings.page_count glob_tmp2 ++ [BI_global_set glob_tmp_i32]).
  set (ensure := PrimStrings.ensure_pages glob_tmp_i32 glob_out_of_mem).
  set (tail := PrimStrings.write_descriptor glob_mem_ptr glob_tmp1 ++
               (body ++
                 PrimStrings.finish glob_mem_ptr glob_tmp2)).
  assert (Ecode : code = (start ++ guard ++ count) ++ (ensure ++ tail)).
  { unfold code,start,guard,count,ensure,tail,PrimStrings.reserve.
    repeat rewrite -catA. reflexivity. }
  have Hl := Uint63.to_Z_bounded (PrimString.length str). fold len in Hl.
  have [Hend _] := string_end_spec (Z.of_N base) len. fold stop in Hend.
  destruct (string_prepare str hs sr fr base len_code I Hg Hb Hlen_code) as [s [Hstart [Is [Hgs [Hls [Hes [Hfs Ps]]]]]]].
  fold len stop start in Hstart,Hls,Hes.
  assert (Hstop : (0 <= stop < 2^64)%Z).
  { change Wasm_int.Int32.modulus with 4294967296%Z in Hb. change Uint63.wB with (2^63)%Z in Hl. lia. }
  destruct (limit_guard_reduce hs s fr stop Hes Hstop) as [Hok Habort].
  fold cap guard in Hok,Habort.
  have J := Is. destruct J as [_ [Woom [_ [_ [Wtmp [_ [Hlin [_ [_ [_ [ND _]]]]]]]]]]].
  destruct Hlin as [Hidx [m [Hm [sz [Hsz [_ Hbound]]]]]].
  destruct (Z_le_gt_dec stop cap) as [Hle|Hgt].
  - specialize (Hok Hle). set (pages := Z.to_N (required_pages stop)).
    have [Hpb Hslack] := required_pages_spec (Z.of_N base) len ltac:(lia) ltac:(lia) Hle.
    fold stop in Hpb,Hslack.
    assert (Ep : Z.of_N pages = required_pages stop) by (unfold pages; lia).
    destruct (scratch_write_preserves_values cenv fenv penv s fr base glob_tmp_i32 (VAL_int32 (N_to_i32 pages)) Is Wtmp
       ltac:(left; split; [cbn; tauto|reflexivity]) ltac:(discriminate) Hgs Hb)
      as [s1 [Hw [I1 [Hfs1 P1]]]]. specialize (I1 ltac:(discriminate)).
    assert (Hcount : reduce_trans (hs,s,fr,map AI_basic count) (hs,s1,fr,[])).
    { apply (expr_global_set_reduce hs s s1 fr _ (VAL_int32 (N_to_i32 pages)) glob_tmp_i32); last exact Hw.
      unfold N_to_i32. rewrite Ep. apply page_count_reduce; [exact Hes|unfold cap in Hle; lia]. }
    have Hg1 := update_global_get_other glob_mem_ptr glob_tmp_i32 _ _ _ _ _ ND ltac:(discriminate) Hgs Hw.
    have Hlen1 := update_global_get_other glob_tmp1 glob_tmp_i32 _ _ _ _ _ ND ltac:(discriminate) Hls Hw.
    have Hstop1 := update_global_get_other glob_tmp2 glob_tmp_i32 _ _ _ _ _ ND ltac:(discriminate) Hes Hw.
    have Hm1 := update_global_preserves_memory _ _ _ _ _ Hw. rewrite Hm in Hm1.
    have Hp1 := update_global_get_same _ _ _ _ _ Hw.
    assert (Hprefix : reduce_trans (hs,sr,fr,map AI_basic (start ++ guard ++ count)) (hs,s1,fr,[])).
    { rewrite (map_cat AI_basic start (guard ++ count)) (map_cat AI_basic guard count). eapply rt_trans. apply app_trans. exact Hstart.
      eapply rt_trans with (y:=(hs,s,fr,map AI_basic count)).
      - apply app_trans with (es:=map AI_basic guard) (es':=[]) (les:=map AI_basic count). exact Hok.
      - exact Hcount. }
    destruct (string_ensure_pages hs s1 fr m base pages I1 (Logic.eq_sym Hm1) Hg1 Hp1 Hb ltac:(lia))
      as [[s2 [m2 [Hensure [I2 [Hm2 [Hspace [Hglobals [Hfs2 P2]]]]]]]] | [s2 [Hensure [Hoom [Hfs2 P2]]]]].
    + left. assert (Hal : exists n, (base = 2*n)%N).
      { have J := I2. destruct J as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Ha _]]]]]]]]]]]]]].
        eapply Ha; [exact Hm2|rewrite -Hglobals; exact Hg1|lia]. }
      assert (Elen : Z.of_N (Z.to_N len) = len) by lia.
      assert (Es : Z.of_N (Z.to_N (string_end (Z.of_N base) (Z.of_N (Z.to_N len)))) = stop).
      { rewrite Elen. fold stop. lia. }
      assert (W2 : string_writer str hs fr base body s2).
      { intros sd md frontier Id Pd. eapply Writer; first exact Id.
        intros val wal V. apply Pd,P2,P1,Ps. exact V. }
      have Htail := string_initialise str hs fr base s2 m2 body.
      fold len in Htail. destruct (Htail ltac:(rewrite Hidx; reflexivity) Hm2
        ltac:(rewrite -Hglobals; exact Hg1) ltac:(rewrite -Hglobals Elen; exact Hlen1)
         ltac:(rewrite -Hglobals Es; exact Hstop1) Hal I2 W2
        ltac:(rewrite Es; change cap with 1966079968%Z in Hle; change Wasm_int.Int32.modulus with 4294967296%Z; lia)
        ltac:(rewrite Elen; fold stop; lia))
        as [sf [mf [Hrun [Hv [_ [_ [Ifin [_ [Hff Pf]]]]]]]]].
      exists sf. split.
      * rewrite Ecode. change (reduce_trans (hs,sr,fr,map AI_basic ((start ++ guard ++ count) ++ (ensure ++ tail)))
          (hs,sf,fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))])).
        rewrite (map_cat AI_basic (start ++ guard ++ count) (ensure ++ tail)) (map_cat AI_basic ensure tail).
        eapply rt_trans; first (apply app_trans; exact Hprefix).
        eapply rt_trans with (y:=(hs,s2,fr,map AI_basic tail)).
        -- apply app_trans with (es:=map AI_basic ensure) (es':=[]) (les:=map AI_basic tail). exact Hensure.
        -- exact Hrun.
      * split; first exact Ifin. split; first congruence. split; last exact Hv.
        unfold preserves. auto.
    + right. intros k lh.
      destruct (lholed_nested_label2 _ lh [AI_basic BI_return] (map AI_basic tail)) as [k' [lh' E]].
      exists s2,k',lh'. split.
      * rewrite -E. apply reduce_trans_label. rewrite Ecode.
        change (reduce_trans (hs,sr,fr,map AI_basic ((start ++ guard ++ count) ++ (ensure ++ tail)))
          (hs,s2,fr,[AI_label 0 [] [AI_label 0 [] [AI_basic BI_return]]] ++ map AI_basic tail)).
        rewrite (map_cat AI_basic (start ++ guard ++ count) (ensure ++ tail)) (map_cat AI_basic ensure tail).
        eapply rt_trans; first (apply app_trans; exact Hprefix).
        apply app_trans with (es:=map AI_basic ensure). exact Hensure.
      * split; first congruence. split; last exact Hoom. unfold preserves. auto.
  - right. intros k lh.
    destruct (scratch_write_preserves_values cenv fenv penv s fr base glob_out_of_mem (VAL_int32 (N_to_i32 1)) Is Woom
       ltac:(left; split; [cbn; tauto|reflexivity]) ltac:(discriminate) Hgs Hb)
       as [sf [Hw [_ [Hff Pf]]]].
    destruct (Habort ltac:(lia) sf Hw) as [Hguard Ho].
    destruct (lholed_nested_label _ lh [AI_basic BI_return] (map AI_basic (count ++ ensure ++ tail))) as [k' [lh' E]].
    exists sf,k',lh'. split.
    + rewrite -E. apply reduce_trans_label. rewrite Ecode -(catA start (guard ++ count) (ensure ++ tail))
        -(catA guard count (ensure ++ tail)).
      change (reduce_trans (hs,sr,fr,map AI_basic (start ++ guard ++ (count ++ ensure ++ tail)))
        (hs,sf,fr,[AI_label 0 [] [AI_basic BI_return]] ++ map AI_basic (count ++ ensure ++ tail))).
      rewrite (map_cat AI_basic start _) (map_cat AI_basic guard _). eapply rt_trans; first (apply app_trans; exact Hstart).
      apply app_trans with (es:=map AI_basic guard). exact Hguard.
    + split; first congruence. split; last exact Ho. unfold preserves. auto.
Qed.

End MAIN.
End StringAllocation.
Export StringAllocation.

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
From CertiRocq.CodegenWasm Require Import LambdaANF_to_Wasm_primops_correct.
Module StringReads.
Import ssreflect seq ListNotations.

Section Simulation.
Context `{ho : host}.
Variable cenv : ctor_env.
Variable fenv : fname_env.
Variable penv : LambdaANF.toplevel.prim_env.

Lemma string_max_length_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WString PrimStrings.MaxLength).
Proof.
  intros [_ W]. apply (fixed_size_op_reduces cenv fenv penv); first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs; try discriminate. injection Hemit as <-. inversion A; subst. cbn in S. subst v.
  split; last (intros; apply subval_or_eq_fun_not_prim; discriminate).
  eapply (boxed_uint63_result cenv fenv penv hs s f m hp PrimStrings.maxlen PrimString.max_length budget);
    try assumption. apply rt_refl.
Qed.
Local Notation "'SV' a" := (Vprim (existT _ AstCommon.primString a)) (at level 0).
Lemma string_local_inv s f m hp i str :
  smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  local_arg cenv fenv penv s f (SV str) i ->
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
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z -> local_arg cenv fenv penv s f (SV str) i ->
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
  intros [_ W]. apply (fixed_size_op_reduces cenv fenv penv); first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs as [|x [|y tl]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end. subst v.
  split; last (intros; apply subval_or_eq_fun_not_prim; discriminate).
  eapply (boxed_uint63_result cenv fenv penv hs s f m hp (length_code x)); try eassumption.
  eapply string_length_expr; eassumption.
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
  local_arg cenv fenv penv s f (SV str) x -> local_arg cenv fenv penv s f (Vprim (existT _ AstCommon.primInt n)) i ->
  reduce_trans (hs,s,f,map AI_basic (string_get_code x i))
    (hs,s,f,[AI_basic (BI_const_num (VAL_int64 (Wasm_int.Int64.repr (Uint63.to_Z (PrimString.get str n)))))]).
Proof.
  intros Hm Hg Hb Hspace Hx Hi.
  have Rn := (int_local_expr cenv fenv penv) hs s f m hp i n Hm Hg Hb Hi.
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
  intros [_ W]. apply (fixed_size_op_reduces cenv fenv penv); first reflexivity.
  intros hs s f m hp xs vs v code budget I Hm Hg Hb M A Hemit
    [p [fn [name [str [b [arity [Hfn [Hprim [Hop Hv]]]]]]]]].
  have S := W _ _ _ _ _ _ Hprim Hop Hfn Hv. clear W Hop Hfn Hv Hprim.
  destruct xs as [|x [|i [|y tl]]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end. subst v.
  split; last (intros; apply subval_or_eq_fun_not_prim; discriminate).
  eapply (boxed_uint63_result cenv fenv penv hs s f m hp (string_get_code x i)); try eassumption.
  have Space := M m hp Hm Hg ltac:(lia). eapply string_get_expr; try eassumption; lia.
Qed.
End Simulation.
End StringReads.
Export StringReads.

From Stdlib Require Import List ZArith Lia Uint63 Relations.Relation_Operators.
From Stdlib Require PString.
From Wasm Require Import datatypes operations host opsem type_preservation properties.
From CertiRocq Require Import LambdaANF.term
  LambdaANF.eval
  LambdaANF.identifiers
  CodegenWasm.LambdaANF_to_Wasm
  CodegenWasm.LambdaANF_to_Wasm_utils
  CodegenWasm.LambdaANF_to_Wasm_correct
  CodegenWasm.LambdaANF_to_Wasm_prims_spec
  CodegenWasm.LambdaANF_to_Wasm_primints
  CodegenWasm.LambdaANF_to_Wasm_primints_correct
  CodegenWasm.LambdaANF_to_Wasm_primops_correct.
Module StringOperations.
Import ssreflect seq ListNotations.
Local Open Scope N_scope.
Local Notation word z := (VAL_int64 (Wasm_int.Int64.repr z)).
Local Notation run hs s f code v :=
  (reduce_trans (hs,s,f,map AI_basic code) (hs,s,f,[AI_basic (BI_const_num v)])).
Local Notation "'SV' a" := (Vprim (existT _ AstCommon.primString a)) (at level 0).
Local Notation "'IV' a" := (Vprim (existT _ AstCommon.primInt a)) (at level 0).
Section Strings.
Context `{ho : host}.
Variable cenv : ctor_env.
Variable fenv : fname_env.
Variable penv : LambdaANF.toplevel.prim_env.
Local Notation arg := (local_arg cenv fenv penv).

Lemma min64_expr hs s f ca cb a b :
  (0 <= a < 2^64)%Z -> (0 <= b < 2^64)%Z ->
  run hs s f ca (word a) -> run hs s f cb (word b) ->
  run hs s f (PrimStrings.min64 ca cb) (word (Z.min a b)).
Proof.
  intros Ba Bb Ra Rb.
  unfold PrimStrings.min64. change (run hs s f
    (ca ++ cb ++ [BI_relop T_i64 (Relop_i (ROI_lt SX_U)); BI_if (BT_valtype (Some (T_num T_i64))) ca cb])
    (word (Z.min a b))).
  replace (ca ++ cb ++ _) with ((ca ++ cb ++ [BI_relop T_i64 (Relop_i (ROI_lt SX_U))]) ++
      [BI_if (BT_valtype (Some (T_num T_i64))) ca cb]) by (rewrite -!catA; reflexivity).
  apply i64_if_expr with (c:=(a <? b)%Z); first now apply unsigned_lt_expr.
  destruct (Z.ltb_spec a b); [rewrite Z.min_l|rewrite Z.min_r]; auto; lia.
Qed.

Lemma wrap_expr hs s f code z :
  (0 <= z < 2^64)%Z -> run hs s f code (word z) ->
  run hs s f (code ++ [BI_cvtop T_i32 CVO_wrap T_i64 None]) (VAL_int32 (Wasm_int.Int32.repr z)).
Proof.
  intros B R. eapply eval_cvt_code; [exact R|reflexivity|reflexivity|].
  change (Some (VAL_int32 (Wasm_int.Int32.repr (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr z)))) =
          Some (VAL_int32 (Wasm_int.Int32.repr z))).
  rewrite Wasm_int.Int64.unsigned_repr; [reflexivity|change Wasm_int.Int64.max_unsigned with 18446744073709551615%Z; lia].
Qed.

Lemma dest_expr hs s f hp :
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  run hs s f (PrimStrings.dest glob_mem_ptr) (VAL_int32 (N_to_i32 (hp+8))).
Proof.
  intros H B. apply (eval_bin_code hs s f [BI_global_get glob_mem_ptr] [BI_const_num (VAL_int32 (N_to_i32 8))]
    T_i32 (Binop_i BOI_add) (VAL_int32 (N_to_i32 hp)) (VAL_int32 (N_to_i32 8))); try reflexivity; try apply rt_refl.
  - apply rt_step. now apply r_global_get'.
  - change (Some (VAL_int32 (Wasm_int.Int32.iadd (N_to_i32 hp) (N_to_i32 8))) =
            Some (VAL_int32 (N_to_i32 (hp+8)))).
    unfold N_to_i32 at 3. rewrite N2Z.inj_add. unfold Wasm_int.Int32.iadd,Wasm_int.Int32.add. cbn.
    rewrite Wasm_int.Int32.Z_mod_modulus_id; [reflexivity|lia].
Qed.

Lemma push_three hs s f ca cb cc va vb vc :
  run hs s f ca va -> run hs s f cb vb -> run hs s f cc vc ->
  reduce_trans (hs,s,f,map AI_basic (ca ++ cb ++ cc))
    (hs,s,f,map (fun v => AI_basic (BI_const_num v)) [va;vb;vc]).
Proof.
  intros Ra Rb Rc. rewrite !map_cat. eapply rt_trans. apply app_trans. exact Ra.
  apply app_trans_const with (lconst:=[AI_basic (BI_const_num va)])
      (es:=map AI_basic cb ++ map AI_basic cc) (es':=map (fun v => AI_basic (BI_const_num v)) [vb;vc]); first reflexivity.
  eapply rt_trans. apply app_trans. exact Rb.
  apply app_trans_const with (lconst:=[AI_basic (BI_const_num vb)]) (es:=map AI_basic cc)
      (es':=[AI_basic (BI_const_num vc)]); [reflexivity|exact Rc].
Qed.
Definition narrow := BI_cvtop T_i32 CVO_wrap T_i64 None.
Definition byte_count := [BI_global_get glob_tmp1; narrow].
Definition make_body c := PrimStrings.dest glob_mem_ptr ++ (load_local_i64 c ++ [narrow]) ++ byte_count ++ [BI_memory_fill].
Lemma make_writer_one hs s0 fr hp ch n c :
  arg s0 fr (IV c) ch ->
  string_writer cenv fenv penv (PrimString.make n c) hs fr hp (make_body ch) s0.
Proof.
  intros [w [Hloc Hval]]. unfold string_writer. intros s m stop I P Hm Hg Hn Hb [Hend Hspace] Hptr Hlength.
  set (str := PrimString.make n c) in *. set (len := Z.to_N (Uint63.to_Z (PrimString.length str))) in *.
  have Rch := int_local_expr cenv fenv penv hs s fr m hp ch c Hm Hg Hb ltac:(exists w; split; [exact Hloc|now apply P]).
  have Bc := Uint63.to_Z_bounded c.
  have Rval := wrap_expr hs s fr _ (Uint63.to_Z c) ltac:(change Uint63.wB with (2^63)%Z in Bc; lia) Rch.
  assert (Rc : run hs s fr byte_count (VAL_int32 (N_to_i32 len))).
  { apply (wrap_expr hs s fr [BI_global_get glob_tmp1] (Z.of_N len)).
    - have B := Uint63.to_Z_bounded (PrimString.length str). unfold len. change Uint63.wB with (2^63)%Z in B; lia.
    - apply rt_step. now apply r_global_get'. }
  have Rargs := push_three hs s fr _ _ _ _ _ _ (dest_expr hs s fr hp Hg Hb) Rval Rc.
  have J := I. destruct J as [_ [_ [_ [_ [_ [_ [[Hidx [mm [Hm' [sz [Hsz [_ Hbound]]]]]] _]]]]]]].
  assert (mm = m) by congruence. subst mm sz. have Blim := mem_length_upper_bound _ Hbound.
  change ((max_mem_pages+1)*page_size)%N with 1966145536%N in Blim.
  assert (E : N.of_nat (List.length (PrimStringAxioms.to_list str)) = len).
  { unfold len. rewrite PString.length_spec_Z. lia. }
  destruct (make_payload_reduce hs s fr m hp n c stop ltac:(rewrite Hidx; reflexivity) Hm
    ltac:(fold str; rewrite E; exact Hend) Hspace ltac:(change Wasm_int.Int32.modulus with 4294967296%Z; lia)
    Hptr ltac:(fold str; rewrite E; exact Hlength))
    as [mf [Hfill [Hsize [Ht [Hs [H4 H8]]]]]]. fold str in Hfill. rewrite E in Hfill.
  exists mf. split.
  - unfold make_body. set (args := PrimStrings.dest glob_mem_ptr ++ (load_local_i64 ch ++ [narrow]) ++ byte_count).
    change (reduce_trans (hs,s,fr,map AI_basic (args ++ [BI_memory_fill])) (hs,replace_memory s mf,fr,[])).
    rewrite map_cat. eapply rt_trans; last exact Hfill.
    apply app_trans with (es:=map AI_basic args) (es':=map (fun v => AI_basic (BI_const_num v))
      [VAL_int32 (N_to_i32 (hp+8));VAL_int32 (Wasm_int.Int32.repr (Uint63.to_Z c));VAL_int32 (N_to_i32 len)])
      (les:=[AI_basic BI_memory_fill]). exact Rargs.
  - split.
    + unfold smem,replace_memory. rewrite Hidx. cbn. by destruct (s_mems s).
    + auto 7.
Qed.
Lemma dynamic_string_result hs s f len_code body str base :
  INV fenv s f ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z ->
  run hs s f len_code (word (Uint63.to_Z (PrimString.length str))) ->
  string_writer cenv fenv penv str hs f base body s ->
  let code := len_code ++ [BI_global_set glob_tmp1] ++ PrimStrings.reserve glob_mem_ptr glob_tmp_i32 glob_out_of_mem
                glob_tmp1 glob_tmp2 max_mem_pages ++ body ++ PrimStrings.finish glob_mem_ptr glob_tmp2 in
  expr_result cenv fenv penv hs s f code (SV str) 0 \/
  forall k (lh:lholed k), exists s' k' (lh':lholed k'),
    reduce_trans (hs,s,f,lfill lh (map AI_basic code)) (hs,s',f,lfill lh' [AI_basic BI_return]) /\
    s_funcs s = s_funcs s' /\ values_preserved cenv fenv penv s s' f /\
    sglob_val s' (f_inst f) glob_out_of_mem = Some (VAL_num (VAL_int32 (N_to_i32 1))).
Proof.
  intros I Hg Hb R W code. destruct (allocating_string_reduces cenv fenv penv str hs s f base len_code body I Hg Hb R W)
    as [[s' [Hr [I' [Fs [P V]]]]] | Hoom]; last (right; exact Hoom).
  left. exists s',(Val_ptr base). split; first exact Hr. split; first exact I'. split; first exact Fs.
  split; last auto. destruct I' as [_ [_ [_ [_ [_ [_ [_ [Hroom _]]]]]]]].
  intros m a Hm Hptr B. have Sp := Hroom _ _ Hm Hptr B. lia.
Qed.
Lemma dynamic_string_op_reduces pfs op :
  (forall mem, primitive_reservation (WString op) mem = ([],0)) ->
  (forall hs s f m hp xs vs v code,
    INV fenv s f -> smem s (f_inst f) = Some m ->
    sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
    (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
    List.Forall2 (arg s f) vs xs -> emit_primitive (WString op) xs = compM.Ret code ->
    string_result cenv op vs v ->
    (expr_result cenv fenv penv hs s f code v 0 /\ (forall r ds fn, ~ subval_or_eq (Vfun r ds fn) v)) \/
    (forall k (lh:lholed k), exists s' k' (lh':lholed k'),
      reduce_trans (hs,s,f,lfill lh (map AI_basic code)) (hs,s',f,lfill lh' [AI_basic BI_return]) /\
      s_funcs s = s_funcs s' /\ values_preserved cenv fenv penv s s' f /\
      sglob_val s' (f_inst f) glob_out_of_mem = Some (VAL_num (VAL_int32 (N_to_i32 1))))) ->
  prim_funs_env_wellformed cenv penv pfs -> operation_reduces cenv fenv penv pfs (WString op).
Proof.
  intros Zero Core [_ W] lenv hs s f fds fn x ix p name str b arity ys e vs rho v xs code grow mem mem'
    Hfn Hprim Hlookup Hinj Hdis Hfds Hlocals Hx Henv Hargs Hemit Hg I Hmem Hvs Hv.
  rewrite Zero in Hg. injection Hg as <- <-.
  have S := W _ _ _ _ _ _ Hprim Hlookup Hfn Hv. clear W Hlookup.
  have J := I. destruct J as [_ [_ [_ [Hw [_ [Hmut [[_ [m [Hm _]]] _]]]]]]].
  destruct (i32_glob_implies_i32_val _ _ _ (gmp_i32_glob cenv fenv penv) Hw Hmut) as [g Hget].
  destruct (i32_exists_N g) as [hp [-> Hb]].
  have A := prim_locals_related cenv fenv penv s f lenv rho x p ys xs e fds vs Hdis Hfds Henv Hargs Hvs.
  destruct (Core hs s f m hp xs vs v code I Hm Hget ltac:(lia) A Hemit S)
    as [[[sf [wal [Hr [If [Fs [Ma [Pr Rv]]]]]]] Hnof]|Hoom].
  - left. set (w := VAL_num (VAL_int32 (wasm_value_to_i32 wal))).
    set (ff := Build_frame (set_nth w (f_locs f) (N.to_nat ix) w) (f_inst f)).
    exists sf,ff. split.
    + rewrite /= map_cat. eapply rt_trans. apply app_trans. exact Hr.
      apply rt_step. eapply r_local_set' with (f':=ff) (vd:=w); [reflexivity| |reflexivity].
      exact (ssrbool.introT ssrnat.leP (Hlocals _ _ Hx)).
    + split; first (exact (update_local_preserves_INV cenv fenv penv sf f ff (N.to_nat ix)
        (wasm_value_to_i32 wal) If (Hlocals _ _ Hx) Logic.eq_refl)).
      split; first reflexivity. split; first exact Fs. split; first exact Ma. split.
      * exact (prim_result_local cenv fenv penv lenv f x ix s sf p ys e rho fds v wal Hx Hinj
                (Hlocals _ _ Hx) Henv Hnof Pr Rv).
      * split; first auto. exists wal. auto.
  - right. intros k lh.
    destruct (lholed_tail _ lh (map AI_basic code) [AI_basic (BI_local_set ix)]) as [j [l E]].
    destruct (Hoom j l) as [sf [j' [l' [Hr [Fs [P Ho]]]]]]. exists sf,j',l'. split.
    + rewrite /= map_cat E. exact Hr.
    + split; first exact Fs. split; last exact Ho. intros. now apply P.
Qed.
Lemma string_make_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WString PrimStrings.Make).
Proof.
  apply dynamic_string_op_reduces; first reflexivity.
  intros hs s f m hp xs vs v code I Hm Hg Hb A Hemit S.
  destruct xs as [|x [|y [|z tl]]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end. subst v.
  match goal with Hx : arg _ _ (IV ?a) x, Hy : arg _ _ (IV ?b) y |- _ =>
    rename a into n; rename b into c; rename Hx into An; rename Hy into Ac end.
  set (size_code := PrimStrings.min64 (load_local_i64 x) PrimStrings.maxlen).
  have Rn := int_local_expr cenv fenv penv hs s f m hp x n Hm Hg Hb An.
  have Bn := Uint63.to_Z_bounded n. have Bmax := Uint63.to_Z_bounded PrimString.max_length.
  change Uint63.wB with (2^63)%Z in Bn,Bmax.
  have Len : Uint63.to_Z (PrimString.length (PrimString.make n c)) =
     Z.min (Uint63.to_Z n) (Uint63.to_Z PrimString.max_length).
  { rewrite PString.length_spec_Z PrimStringAxioms.make_spec List.repeat_length. cbn [PrimStringAxioms.to_nat]. lia. }
  have Rsize : run hs s f size_code (word (Uint63.to_Z (PrimString.length (PrimString.make n c)))).
  { rewrite Len. apply min64_expr; [lia|lia|exact Rn|apply rt_refl]. }
  have H := dynamic_string_result hs s f size_code (make_body y) (PrimString.make n c) hp I Hg Hb Rsize
    (make_writer_one hs s f hp y n c Ac).
  destruct H as [Ok|Oom]; [left; split; first exact Ok|right; exact Oom].
  intros. apply subval_or_eq_fun_not_prim; discriminate.
Qed.
Lemma add_i32_expr hs s f ca cb a b :
  (Z.of_N a < Wasm_int.Int32.modulus)%Z -> (Z.of_N b < Wasm_int.Int32.modulus)%Z ->
  run hs s f ca (VAL_int32 (N_to_i32 a)) -> run hs s f cb (VAL_int32 (N_to_i32 b)) ->
  run hs s f (ca ++ cb ++ [BI_binop T_i32 (Binop_i BOI_add)]) (VAL_int32 (N_to_i32 (a+b))).
Proof.
  intros Ba Bb Ra Rb. eapply eval_bin_code; [exact Ra|exact Rb|reflexivity|].
  change (Some (VAL_int32 (Wasm_int.Int32.iadd (N_to_i32 a) (N_to_i32 b))) = Some (VAL_int32 (N_to_i32 (a+b)))).
  unfold N_to_i32 at 3. rewrite N2Z.inj_add. unfold Wasm_int.Int32.iadd,Wasm_int.Int32.add,N_to_i32.
  rewrite !Wasm_int.Int32.unsigned_repr; [reflexivity|unfold Wasm_int.Int32.max_unsigned; lia|unfold Wasm_int.Int32.max_unsigned; lia].
Qed.
Lemma addsub_i64_expr hs s f ca cb a b :
  (0 <= a < 2^64)%Z -> (0 <= b < 2^64)%Z ->
  run hs s f ca (word a) -> run hs s f cb (word b) ->
  run hs s f (ca ++ cb ++ [BI_binop T_i64 (Binop_i BOI_add)]) (word (a+b)) /\
  run hs s f (ca ++ cb ++ [BI_binop T_i64 (Binop_i BOI_sub)]) (word (a-b)).
Proof.
  intros Ba Bb Ra Rb. split; eapply eval_bin_code; try exact Ra; try exact Rb; try reflexivity.
  - change (Some (word (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr a) + Wasm_int.Int64.unsigned (Wasm_int.Int64.repr b))) = Some (word (a+b))).
    rewrite !Wasm_int.Int64.unsigned_repr; try reflexivity; change Wasm_int.Int64.max_unsigned with 18446744073709551615%Z; lia.
  - change (Some (word (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr a) - Wasm_int.Int64.unsigned (Wasm_int.Int64.repr b))) = Some (word (a-b))).
    rewrite !Wasm_int.Int64.unsigned_repr; try reflexivity; change Wasm_int.Int64.max_unsigned with 18446744073709551615%Z; lia.
Qed.
Definition copy_body dst src n := (dst ++ src ++ n) ++ [BI_memory_copy].
Lemma copy_body_reduce hs s f s' cd cs cn dst src n :
  run hs s f cd (VAL_int32 (N_to_i32 dst)) -> run hs s f cs (VAL_int32 (N_to_i32 src)) ->
  run hs s f cn (VAL_int32 (N_to_i32 n)) ->
  reduce_trans (hs,s,f,copy_code dst src n) (hs,s',f,[]) ->
  reduce_trans (hs,s,f,map AI_basic (copy_body cd cs cn)) (hs,s',f,[]).
Proof.
  intros Rd Rs Rn Rcopy. unfold copy_body. rewrite map_cat. eapply rt_trans; last exact Rcopy.
  apply app_trans with (es:=map AI_basic (cd ++ cs ++ cn)) (es':=map (fun v => AI_basic (BI_const_num v))
      [VAL_int32 (N_to_i32 dst);VAL_int32 (N_to_i32 src);VAL_int32 (N_to_i32 n)]) (les:=[AI_basic BI_memory_copy]).
  now apply push_three.
Qed.
Definition cat_count x y := PrimStrings.min64 (length_code x ++ length_code y ++ [BI_binop T_i64 (Binop_i BOI_add)]) PrimStrings.maxlen.
Definition m32 code := code ++ [narrow].
Definition cat_body x y :=
  copy_body (PrimStrings.dest glob_mem_ptr) (data_code x) (m32 (length_code x)) ++
  copy_body (PrimStrings.dest glob_mem_ptr ++ m32 (length_code x) ++ [BI_binop T_i32 (Binop_i BOI_add)])
    (data_code y) (m32 ([BI_global_get glob_tmp1] ++ length_code x ++ [BI_binop T_i64 (Binop_i BOI_sub)])).

Lemma cat_count_spec x y :
  Uint63.to_Z (PrimString.length (PrimString.cat x y)) =
    Z.min (Uint63.to_Z (PrimString.length x) + Uint63.to_Z (PrimString.length y)) (Uint63.to_Z PrimString.max_length).
Proof.
  rewrite PString.length_spec_Z PrimStringAxioms.cat_spec List.length_firstn List.length_app.
  rewrite -!PrimStringAxioms.length_spec. cbn [PrimStringAxioms.to_nat].
  have Bl := Uint63.to_Z_bounded (PrimString.length x). have Br := Uint63.to_Z_bounded (PrimString.length y).
  have Bm := Uint63.to_Z_bounded PrimString.max_length. lia.
Qed.

Lemma cat_writer hs s0 fr hp x y a b :
  arg s0 fr (SV a) x -> arg s0 fr (SV b) y ->
  string_writer cenv fenv penv (PrimString.cat a b) hs fr hp (cat_body x y) s0.
Proof.
  intros [wx [Lx Vx]] [wy [Ly Vy]]. unfold string_writer. intros s m stop I P Hm Hg Hn Hb [Hend Hroom] Hptr Hlength.
  assert (Ax : arg s fr (SV a) x) by (exists wx; auto).
  assert (Ay : arg s fr (SV b) y) by (exists wy; auto).
  destruct (string_local_inv cenv fenv penv s fr m hp x a Hm Hg Hb Ax) as [ax [Hx [Bax Sx]]].
  destruct (string_local_inv cenv fenv penv s fr m hp y b Hm Hg Hb Ay) as [ay [Hy [Bay Sy]]].
  have J := I. destruct J as [_ [_ [_ [_ [_ [_ [[Hidx [mm [Hm' [sz [Hsz [_ Hbound]]]]]] _]]]]]]].
  assert (mm = m) by congruence. subst mm sz. have Blim := mem_length_upper_bound _ Hbound.
  change ((max_mem_pages+1)*page_size)%N with 1966145536%N in Blim.
  destruct (cat_payload_reduce hs s fr m hp ax ay hp a b stop ltac:(rewrite Hidx; reflexivity) Hm Sx Sy
    ltac:(lia) Hend Hroom ltac:(change Wasm_int.Int32.modulus with 4294967296%Z; lia) Hptr Hlength)
    as [m1 [mf [Rc1 [Rc2 [F1 [Hsize [Ht [S [H4 H8]]]]]]]]].
  set (lx := Uint63.to_Z (PrimString.length a)) in *. set (ly := Uint63.to_Z (PrimString.length b)) in *.
  set (len := Uint63.to_Z (PrimString.length (PrimString.cat a b))) in *.
  have Bx := Uint63.to_Z_bounded (PrimString.length a). fold lx in Bx.
  have By := Uint63.to_Z_bounded (PrimString.length b). fold ly in By.
  have B := Uint63.to_Z_bounded (PrimString.length (PrimString.cat a b)). fold len in B.
  have C := cat_count_spec a b. fold len lx ly in C.
  have L := PString.valid_length a. fold lx in L.
  change Uint63.wB with (2^63)%Z in B,Bx,By.
  have Hlen := string_length_expr cenv fenv penv hs s fr m hp x a Hm Hg Hb Ax.
  have Rlx : run hs s fr (m32 (length_code x)) (VAL_int32 (N_to_i32 (Z.to_N lx))).
  { unfold N_to_i32. rewrite Z2N.id; last lia. apply wrap_expr; [lia|exact Hlen]. }
  set (s1 := replace_memory s m1) in *.
  have Hm1 : smem s1 (f_inst fr) = Some m1 by (unfold smem,s1,replace_memory; rewrite Hidx; cbn; by destruct (s_mems s)).
  assert (F1' : forall ad, (ad+4 <= hp)%N -> load_i32 m ad = load_i32 m1 ad)
    by (intros; symmetry; now apply F1).
  have Sx1 := string_in_memory_frame cenv fenv penv a m m1 ax hp hp ltac:(lia) F1' Sx.
  have Sy1 := string_in_memory_frame cenv fenv penv b m m1 ay hp hp ltac:(lia) F1' Sy.
  have Ax1 : arg s1 fr (SV a) x.
  { exists (Val_ptr ax). split; first exact Hx. destruct Ax as [u [Hu Vu]].
    inversion Vu; subst. eapply Rstring_v with (gmp:=hp) (m:=m1); try exact Hg; try exact Hm1; try exact Sx1; try lia.
    - have B0 := proj1 Sx. lia.
    - rewrite Hx in Hu. injection Hu as E. rewrite !Wasm_int.Int32.Z_mod_modulus_id in E; try lia.
      destruct H2 as [k Hk]. exists k. lia. }
  have Hlen1 := string_length_expr cenv fenv penv hs s1 fr m1 hp x a Hm1 Hg Hb Ax1.
  have Rlx1 : run hs s1 fr (m32 (length_code x)) (VAL_int32 (N_to_i32 (Z.to_N lx))).
  { unfold N_to_i32. rewrite Z2N.id; last lia. apply wrap_expr; [lia|exact Hlen1]. }
  exists mf. split.
  - change (reduce_trans (hs,s,fr,map AI_basic (cat_body x y)) (hs,replace_memory s mf,fr,[])).
    unfold cat_body. rewrite map_cat. eapply rt_trans; [apply app_trans|].
    + eapply copy_body_reduce; last exact Rc1.
      * exact (dest_expr hs s fr hp Hg Hb).
      * exact (string_data_expr hs s fr m hp x a ax Hm Hx Bax Sx).
      * exact Rlx.
    + eapply copy_body_reduce; last exact Rc2.
      * apply (add_i32_expr hs s1 fr _ _ (hp+8) (Z.to_N lx)); [change Wasm_int.Int32.modulus with 4294967296%Z; lia|change Wasm_int.Int32.modulus with 4294967296%Z; lia|exact (dest_expr hs s1 fr hp Hg Hb)|exact Rlx1].
      * exact (string_data_expr hs s1 fr m1 hp y b ay Hm1 Hy Bay Sy1).
      * have Rt : run hs s1 fr [BI_global_get glob_tmp1] (word len).
        { apply rt_step. apply r_global_get'. rewrite -[len]Z2N.id; [exact Hn|lia]. }
        have Rsub := proj2 (addsub_i64_expr hs s1 fr _ _ len lx ltac:(lia) ltac:(lia) Rt Hlen1).
        unfold N_to_i32. rewrite N2Z.inj_sub; last lia. rewrite !Z2N.id; try lia.
        apply wrap_expr; [lia|exact Rsub].
  - split; [unfold smem,replace_memory; rewrite Hidx; cbn; by destruct (s_mems s)|auto 7].
Qed.
Lemma string_cat_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WString PrimStrings.Cat).
Proof.
  apply dynamic_string_op_reduces; first reflexivity.
  intros hs s f m hp xs vs v code I Hm Hg Hb A Hemit S.
  destruct xs as [|x [|y [|z tl]]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end. subst v.
  match goal with Hx : arg _ _ (SV ?a) x, Hy : arg _ _ (SV ?b) y |- _ =>
    rename a into a0; rename b into b0; rename Hx into Ax; rename Hy into Ay end.
  have Rx := string_length_expr cenv fenv penv hs s f m hp x a0 Hm Hg Hb Ax.
  have Ry := string_length_expr cenv fenv penv hs s f m hp y b0 Hm Hg Hb Ay.
  have Bx := Uint63.to_Z_bounded (PrimString.length a0).
  have By := Uint63.to_Z_bounded (PrimString.length b0).
  have Bm := Uint63.to_Z_bounded PrimString.max_length. change Uint63.wB with (2^63)%Z in Bx,By,Bm.
  have Rsum := proj1 (addsub_i64_expr hs s f _ _ (Uint63.to_Z (PrimString.length a0)) (Uint63.to_Z (PrimString.length b0)) ltac:(lia) ltac:(lia) Rx Ry).
  have Rsize : run hs s f (cat_count x y) (word (Uint63.to_Z (PrimString.length (PrimString.cat a0 b0)))).
  { rewrite cat_count_spec. apply min64_expr; [lia|lia|exact Rsum|apply rt_refl]. }
  destruct (dynamic_string_result hs s f (cat_count x y) (cat_body x y) (PrimString.cat a0 b0) hp
    I Hg Hb Rsize (cat_writer hs s f hp x y a0 b0 Ax Ay)) as [Ok|Oom];
    [left; split; first exact Ok|right; exact Oom].
  intros. apply subval_or_eq_fun_not_prim; discriminate.
Qed.
Definition sub_skip x i := PrimStrings.min64 (length_code x) (load_local_i64 i).
Definition sub_count x i n :=
  PrimStrings.min64 (length_code x ++ sub_skip x i ++ [BI_binop T_i64 (Binop_i BOI_sub)]) (load_local_i64 n).
Definition sub_body x i := copy_body (PrimStrings.dest glob_mem_ptr)
  (data_code x ++ m32 (sub_skip x i) ++ [BI_binop T_i32 (Binop_i BOI_add)]) byte_count.
Lemma sub_count_spec str off n :
  Uint63.to_Z (PrimString.length (PrimString.sub str off n)) =
    Z.min (Uint63.to_Z (PrimString.length str) - Z.min (Uint63.to_Z (PrimString.length str)) (Uint63.to_Z off))
          (Uint63.to_Z n).
Proof.
  rewrite PString.length_spec_Z PrimStringAxioms.sub_spec List.length_firstn List.length_skipn.
  rewrite -PrimStringAxioms.length_spec. cbn [PrimStringAxioms.to_nat].
  have Bl := Uint63.to_Z_bounded (PrimString.length str). have Bo := Uint63.to_Z_bounded off.
  have Bn := Uint63.to_Z_bounded n. lia.
Qed.
Lemma sub_skip_expr hs s f m hp x i str off :
  smem s (f_inst f) = Some m ->
  sglob_val s (f_inst f) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 hp))) ->
  (Z.of_N hp < Wasm_int.Int32.modulus)%Z ->
  arg s f (SV str) x -> arg s f (IV off) i ->
  run hs s f (sub_skip x i) (word (Z.min (Uint63.to_Z (PrimString.length str)) (Uint63.to_Z off))).
Proof.
  intros Hm Hg Hb Ax Ai. have Bl := Uint63.to_Z_bounded (PrimString.length str).
  have Bo := Uint63.to_Z_bounded off. change Uint63.wB with (2^63)%Z in Bl,Bo.
  apply min64_expr; [lia|lia|eapply string_length_expr; eassumption|eapply int_local_expr; eassumption].
Qed.
Lemma sub_writer hs s0 fr hp x i str off n :
  arg s0 fr (SV str) x -> arg s0 fr (IV off) i ->
  string_writer cenv fenv penv (PrimString.sub str off n) hs fr hp (sub_body x i) s0.
Proof.
  intros [wx [Lx Vx]] [wi [Li Vi]]. unfold string_writer. intros s m stop I P Hm Hg Hn Hb [Hend Hroom] Hptr Hlength.
  assert (Ax : arg s fr (SV str) x) by (exists wx; auto).
  assert (Ai : arg s fr (IV off) i) by (exists wi; auto).
  destruct (string_local_inv cenv fenv penv s fr m hp x str Hm Hg Hb Ax) as [addr [Hx [Ba Sx]]].
  have J := I. destruct J as [_ [_ [_ [_ [_ [_ [[Hidx [mm [Hm' [sz [Hsz [_ Hbound]]]]]] _]]]]]]].
  assert (mm = m) by congruence. subst mm sz. have Blim := mem_length_upper_bound _ Hbound.
  change ((max_mem_pages+1)*page_size)%N with 1966145536%N in Blim.
  destruct (sub_payload_reduce hs s fr m hp addr hp str off n stop ltac:(rewrite Hidx; reflexivity) Hm Sx
    ltac:(lia) Hend Hroom ltac:(change Wasm_int.Int32.modulus with 4294967296%Z; lia) Hptr Hlength)
    as [mf [Rc [Hsize [Ht [S [H4 H8]]]]]].
  set (skip := Z.min (Uint63.to_Z (PrimString.length str)) (Uint63.to_Z off)) in *.
  set (len := Z.to_N (Uint63.to_Z (PrimString.length (PrimString.sub str off n)))) in *.
  have Bl := Uint63.to_Z_bounded (PrimString.length str). have Bo := Uint63.to_Z_bounded off.
  have Bs := proj1 Sx.
  exists mf. split.
  - apply copy_body_reduce with (dst:=hp+8) (src:=addr+8+Z.to_N skip) (n:=len); last exact Rc.
    + exact (dest_expr hs s fr hp Hg Hb).
    + apply (add_i32_expr _ _ _ _ _ (addr+8) (Z.to_N skip)); try (unfold skip; lia).
      * exact (string_data_expr hs s fr m hp x str addr Hm Hx Ba Sx).
      * unfold N_to_i32. rewrite Z2N.id; last (unfold skip; lia). apply wrap_expr.
        -- unfold skip. change Uint63.wB with (2^63)%Z in Bl,Bo. lia.
        -- exact (sub_skip_expr hs s fr m hp x i str off Hm Hg Hb Ax Ai).
    + apply (wrap_expr hs s fr [BI_global_get glob_tmp1] (Z.of_N len)); first
        (change Wasm_int.Int32.modulus with (2^32)%Z in Hb; lia).
      apply rt_step. now apply r_global_get'.
  - split; [unfold smem,replace_memory; rewrite Hidx; cbn; by destruct (s_mems s)|auto 7].
Qed.
Lemma string_sub_reduces pfs :
  prim_funs_env_wellformed cenv penv pfs ->
  operation_reduces cenv fenv penv pfs (WString PrimStrings.Sub).
Proof.
  apply dynamic_string_op_reduces; first reflexivity.
  intros hs s f m hp xs vs v code I Hm Hg Hb A Hemit S.
  destruct xs as [|x [|i [|n [|z tl]]]]; try discriminate. injection Hemit as <-.
  repeat match goal with H : List.Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  cbn in S. repeat match type of S with context [match ?u with _ => _ end] =>
      is_var u; destruct u; cbn in S; try contradiction end. subst v.
  match goal with Hx : arg _ _ (SV ?a) x, Hi : arg _ _ (IV ?b) i, Hn : arg _ _ (IV ?c) n |- _ =>
    rename a into str; rename b into off; rename c into want; rename Hx into Ax; rename Hi into Ai; rename Hn into An end.
  have Rskip := sub_skip_expr hs s f m hp x i str off Hm Hg Hb Ax Ai.
  have Rx := string_length_expr cenv fenv penv hs s f m hp x str Hm Hg Hb Ax.
  have Rn := int_local_expr cenv fenv penv hs s f m hp n want Hm Hg Hb An.
  have Bl := Uint63.to_Z_bounded (PrimString.length str). have Bo := Uint63.to_Z_bounded off.
  have Bn := Uint63.to_Z_bounded want. change Uint63.wB with (2^63)%Z in Bl,Bo,Bn.
  have Rdiff := proj2 (addsub_i64_expr hs s f _ _ (Uint63.to_Z (PrimString.length str))
    (Z.min (Uint63.to_Z (PrimString.length str)) (Uint63.to_Z off)) ltac:(lia) ltac:(lia) Rx Rskip).
  have Rsize : run hs s f (sub_count x i n) (word (Uint63.to_Z (PrimString.length (PrimString.sub str off want)))).
  { rewrite sub_count_spec. apply min64_expr; [lia|lia|exact Rdiff|exact Rn]. }
  destruct (dynamic_string_result hs s f (sub_count x i n) (sub_body x i) (PrimString.sub str off want) hp
    I Hg Hb Rsize (sub_writer hs s f hp x i str off want Ax Ai)) as [Ok|Oom];
    [left; split; first exact Ok|right; exact Oom].
  intros. apply subval_or_eq_fun_not_prim; discriminate.
Qed.
End Strings.

(** Lexicographic comparison and the exhaustive string operation theorem. *)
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
  destruct (scratch_write_preserves_values cenv fenv penv s fr hp glob_tmp3 (word (i+1)) I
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
Definition cmp_ord (c:Datatypes.comparison) : N := match c with Eq => 0 | Lt => 1 | Gt => 2 end.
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
  destruct (scratch_write_preserves_values cenv fenv penv s fr hp glob_tmp1 (word lim) I
    (W glob_tmp1 ltac:(cbn; tauto)) ltac:(right; split; [cbn; tauto|reflexivity]) ltac:(discriminate) Hg Hb)
    as [s1 [Hw1 [I1 [Fs1 P1]]]]. specialize (I1 ltac:(discriminate)).
  have Hg1 := update_global_get_other glob_mem_ptr glob_tmp1 _ _ _ _ _ ND ltac:(discriminate) Hg Hw1.
  have Hlim := update_global_get_same _ _ _ _ _ Hw1.
  have W1 := I1. do 15 (apply proj2 in W1).
  destruct (scratch_write_preserves_values cenv fenv penv s1 fr hp glob_tmp3 (word 0) I1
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
End StringOperations.
Export StringOperations.
