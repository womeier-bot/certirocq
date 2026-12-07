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
  destruct (string_allocator_write cenv fenv penv s fr hp glob_tmp3 (word (i+1)) I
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
Definition cmp_ord (c:comparison) : N := match c with Eq => 0 | Lt => 1 | Gt => 2 end.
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
  destruct (string_allocator_write cenv fenv penv s fr hp glob_tmp1 (word lim) I
    (W glob_tmp1 ltac:(cbn; tauto)) ltac:(right; split; [cbn; tauto|reflexivity]) ltac:(discriminate) Hg Hb)
    as [s1 [Hw1 [I1 [Fs1 P1]]]]. specialize (I1 ltac:(discriminate)).
  have Hg1 := update_global_get_other glob_mem_ptr glob_tmp1 _ _ _ _ _ ND ltac:(discriminate) Hg Hw1.
  have Hlim := update_global_get_same _ _ _ _ _ Hw1.
  have W1 := I1. do 15 (apply proj2 in W1).
  destruct (string_allocator_write cenv fenv penv s1 fr hp glob_tmp3 (word 0) I1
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
