From Stdlib Require Import List ZArith Lia Uint63 Relations.Relation_Operators.
From Stdlib Require PString.
From Wasm Require Import datatypes operations host opsem type_preservation properties.
From CertiRocq Require Import LambdaANF.term LambdaANF.eval LambdaANF.identifiers
  CodegenWasm.LambdaANF_to_Wasm CodegenWasm.LambdaANF_to_Wasm_utils
  CodegenWasm.LambdaANF_to_Wasm_correct CodegenWasm.LambdaANF_to_Wasm_prims_spec
  CodegenWasm.LambdaANF_to_Wasm_primints CodegenWasm.LambdaANF_to_Wasm_primints_correct
  CodegenWasm.LambdaANF_to_Wasm_primops_correct CodegenWasm.LambdaANF_to_Wasm_primstrings_correct
  CodegenWasm.LambdaANF_to_Wasm_float_expr CodegenWasm.LambdaANF_to_Wasm_bulk_memory.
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
