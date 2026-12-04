From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From compcert Require Floats.
From Flocq Require IEEE754.Bits.
From Wasm Require Import datatypes operations host opsem type_preservation.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm
  CodegenWasm.LambdaANF_to_Wasm_utils CodegenWasm.LambdaANF_to_Wasm_primints CodegenWasm.LambdaANF_to_Wasm_primfloats
  CodegenWasm.LambdaANF_to_Wasm_primfloats_correct
  CodegenWasm.LambdaANF_to_Wasm_primstrings_correct.
Import ListNotations.

Section FloatExpressions.
Context `{ho : host}.
Local Open Scope N_scope.
Local Notation run hs sr fr code val :=
  (reduce_trans (hs,sr,fr,map AI_basic code) (hs,sr,fr,[AI_basic (BI_const_num val)])).

Lemma float_operand_reduce hs sr fr m i addr word :
  smem sr (f_inst fr) = Some m ->
  lookup_N (f_locs fr) i = Some (VAL_num (VAL_int32 (N_to_i32 addr))) ->
  (Z.of_N addr < Wasm_int.Int32.modulus)%Z ->
  load_i64 m addr = Some (VAL_int64 word) ->
  run hs sr fr (load_local_f64 i)
    (VAL_float64 (Bits.b64_of_bits (Wasm_int.Int64.unsigned word))).
Proof.
  intros Hm Hi Hb Hw. unfold load_i64 in Hw.
  destruct (load m addr 0 8) as [bs|] eqn:Hd; try discriminate.
  change (Some (VAL_int64 (Wasm_int.Int64.repr (Memdata.decode_int bs))) = Some (VAL_int64 word)) in Hw.
  injection Hw as <-.
  change (Bits.b64_of_bits (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr (Memdata.decode_int bs))))
    with (Floats.Float.of_bits (Integers.Int64.repr (Memdata.decode_int bs))).
  eapply rt_trans with (y := (hs,sr,fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)));
      AI_basic (BI_load T_f64 None {|memarg_offset:=0; memarg_align:=2|})])).
  - apply rt_step. apply r_elimr with (es := [AI_basic (BI_local_get i)])
        (es' := [AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)))])
        (les := [AI_basic (BI_load T_f64 None {|memarg_offset:=0; memarg_align:=2|})]).
    apply r_local_get with (v:=VAL_num (VAL_int32 (N_to_i32 addr))). exact Hi.
  - apply rt_step. apply r_load_success with (m:=m) (bs:=bs); [exact Hm|].
    cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id by lia. now rewrite N2Z.id.
Qed.

Lemma float_binop_expr hs sr fr m i j a b wi wj op f g h :
  smem sr (f_inst fr) = Some m ->
  lookup_N (f_locs fr) i = Some (VAL_num (VAL_int32 (N_to_i32 a))) ->
  lookup_N (f_locs fr) j = Some (VAL_num (VAL_int32 (N_to_i32 b))) ->
  (Z.of_N a < Wasm_int.Int32.modulus)%Z -> (Z.of_N b < Wasm_int.Int32.modulus)%Z ->
  load_i64 m a = Some (VAL_int64 wi) -> load_i64 m b = Some (VAL_int64 wj) ->
  represents_primfloat f wi -> represents_primfloat g wj ->
  (forall x y, option_map prim_of_binary64 (app_binop_f f64m op x y) =
     Some (h (prim_of_binary64 x) (prim_of_binary64 y))) ->
  exists z, run hs sr fr (load_local_f64 i ++ load_local_f64 j ++ [BI_binop T_f64 (Binop_f op)])
                (VAL_float64 z) /\ prim_of_binary64 z = h f g.
Proof.
  intros Hm Hi Hj Ha Hb Hwi Hwj Hf Hg Hspec.
  set (x := Bits.b64_of_bits (Wasm_int.Int64.unsigned wi)).
  set (y := Bits.b64_of_bits (Wasm_int.Int64.unsigned wj)).
  specialize (Hspec x y). destruct (app_binop_f f64m op x y) as [z|] eqn:E; try discriminate.
  exists z. split.
  - apply (eval_bin_code hs sr fr _ _ T_f64 (Binop_f op) (VAL_float64 x) (VAL_float64 y)).
    + exact (float_operand_reduce _ _ _ _ _ _ _ Hm Hi Ha Hwi).
    + exact (float_operand_reduce _ _ _ _ _ _ _ Hm Hj Hb Hwj).
    + reflexivity.
    + change (option_map VAL_float64 (app_binop_f f64m op x y) = Some (VAL_float64 z)). now rewrite E.
  - injection Hspec as ->. change (prim_of_binary64 x = f) in Hf. change (prim_of_binary64 y = g) in Hg. now rewrite Hf,Hg.
Qed.
Lemma float_unop_expr hs sr fr m i a wi op f h :
  smem sr (f_inst fr) = Some m ->
  lookup_N (f_locs fr) i = Some (VAL_num (VAL_int32 (N_to_i32 a))) ->
  (Z.of_N a < Wasm_int.Int32.modulus)%Z ->
  load_i64 m a = Some (VAL_int64 wi) -> represents_primfloat f wi ->
  (forall x, prim_of_binary64 (app_unop_f f64m op x) = h (prim_of_binary64 x)) ->
  exists z, run hs sr fr (load_local_f64 i ++ [BI_unop T_f64 (Unop_f op)])
                 (VAL_float64 z) /\ prim_of_binary64 z = h f.
Proof.
  intros Hm Hi Ha Hwi Hf Hspec. set (x := Bits.b64_of_bits (Wasm_int.Int64.unsigned wi)).
  exists (app_unop_f f64m op x). split.
  - rewrite map_app. eapply rt_trans. apply app_trans.
    exact (float_operand_reduce _ _ _ _ _ _ _ Hm Hi Ha Hwi).
    apply rt_step. constructor. apply rs_unop. reflexivity.
  - rewrite Hspec. change (prim_of_binary64 x = f) in Hf. now rewrite Hf.
Qed.

(** After [f64.store], reading the box through the integer view used by
    the representation relation yields the actual result's bit pattern. *)
Local Transparent Floats.Float.to_bits.
Lemma float_store_represents m m' a z :
  store m a 0 (serialise_num (VAL_float64 z)) 8 = Some m' ->
  exists w, load_i64 m' a = Some (VAL_int64 w) /\
            represents_primfloat (prim_of_binary64 z) w.
Proof.
  intro Hstore.
  pose proof (store_load_i64 _ _ _ (serialise_num (VAL_float64 z)) eq_refl Hstore) as Hr.
  exists (Wasm_int.Int64.repr (Bits.bits_of_b64 z)).
  assert (Hb : (0 <= Bits.bits_of_b64 z < 2^64)%Z)
    by apply (Bits.bits_of_binary_float_range 52 11 eq_refl eq_refl).
  split.
  - rewrite Hr. change (Some (VAL_int64 (Wasm_int.Int64.repr
      (Memdata.decode_int (Memdata.encode_int 8 (Integers.Int64.unsigned (Floats.Float.to_bits z)))))) =
      Some (VAL_int64 (Wasm_int.Int64.repr (Bits.bits_of_b64 z)))).
    rewrite Memdata.decode_encode_int. unfold Floats.Float.to_bits.
    rewrite Integers.Int64.unsigned_repr by (change Integers.Int64.max_unsigned with 18446744073709551615%Z; lia).
    rewrite Z.mod_small; [reflexivity|exact Hb].
  - unfold represents_primfloat, prim_of_binary64.
    rewrite Wasm_int.Int64.unsigned_repr by (change Wasm_int.Int64.max_unsigned with 18446744073709551615%Z; lia).
    unfold Bits.b64_of_bits, Bits.bits_of_b64. now rewrite Bits.binary_float_of_bits_of_binary_float.
Qed.
Lemma box_eight_bytes hs sr fr m base code z t :
  length (serialise_num z) = 8%nat -> tnum_length t = 8%N ->
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z ->
  base+8 <= mem_length m ->
  run hs sr fr code z ->
  exists m' s',
    store m base 0 (serialise_num z) 8 = Some m' /\
    supdate_glob (replace_memory sr m') (f_inst fr) glob_mem_ptr
      (VAL_num (VAL_int32 (N_to_i32 (base+8)))) = Some s' /\
    reduce_trans (hs,sr,fr,map AI_basic (box_result glob_mem_ptr t code))
      (hs,s',fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))]) /\
    smem s' (f_inst fr) = Some m'.
Proof.
  intros Hz Ht Hi Hm Hg Hb Hspace Hcode.
  destruct (store m base 0 (serialise_num z) 8) as [m'|] eqn:Hw.
  2: { exfalso. apply (enough_space_to_store m base 0 (serialise_num z)); rewrite Hz; [lia|exact Hw]. }
  set (s1 := replace_memory sr m').
  assert (Hg1 : sglob_val s1 (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base)))) by exact Hg.
  assert (Hm1 : smem s1 (f_inst fr) = Some m').
  { unfold smem,s1,replace_memory. rewrite Hi. cbn. now destruct (s_mems sr). }
  assert (Hstore : smem_store sr (f_inst fr) (Wasm_int.N_of_uint i32m (N_to_i32 base))
    0 z t = Some s1).
  { replace (Wasm_int.N_of_uint i32m (N_to_i32 base)) with base by
      (cbn; rewrite Wasm_int.Int32.Z_mod_modulus_id by lia; now rewrite N2Z.id).
    unfold smem_store. unfold smem in Hm. rewrite Hi in Hm |- *. rewrite Hm.
    rewrite Ht. change (match store m base 0 (serialise_num z) 8 with
      | Some m'' => Some (replace_memory sr m'') | None => None end = Some s1). now rewrite Hw. }
  set (p := AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))).
  set (hp := AI_basic (BI_global_get glob_mem_ptr)).
  set (put := AI_basic (BI_store t None {|memarg_offset:=0; memarg_align:=2|})).
  set (vz := AI_basic (BI_const_num z)).
  set (eight := AI_basic (BI_const_num (VAL_int32 (N_to_i32 8)))).
  set (bump := AI_basic (BI_binop T_i32 (Binop_i BOI_add))).
  set (setp := AI_basic (BI_global_set glob_mem_ptr)).
  assert (Hadd : Wasm_int.Int32.iadd (N_to_i32 base) (N_to_i32 8) = N_to_i32 (base+8)).
  { unfold N_to_i32 at 3. rewrite N2Z.inj_add. unfold Wasm_int.Int32.iadd,Wasm_int.Int32.add. cbn.
    now rewrite Wasm_int.Int32.Z_mod_modulus_id by lia. }
  assert (W : exists s', supdate_glob s1 (f_inst fr) glob_mem_ptr
      (VAL_num (VAL_int32 (N_to_i32 (base+8)))) = Some s').
  { unfold sglob_val, sglob in Hg1. unfold supdate_glob. destruct (sglob_ind s1 (f_inst fr) glob_mem_ptr); try discriminate.
    cbn [option_bind]. unfold supdate_glob_s. destruct (lookup_N (s_globals s1) g);
      [eexists; reflexivity|discriminate]. }
  destruct W as [s' W]. exists m',s'. split; [reflexivity|]. split; [exact W|]. split.
  2: { rewrite <- (update_global_preserves_memory _ _ _ _ _ W). exact Hm1. }
  unfold box_result. rewrite map_cons, !map_app.
  set (tail := [put;hp;hp;eight;bump;setp]).
  eapply rt_trans with (y:=(hs,sr,fr,[p] ++ map AI_basic code ++ tail)).
  { apply rt_step. apply r_elimr with (es:=[hp]) (es':=[p]) (les:=map AI_basic code ++ tail). now apply r_global_get'. }
  eapply rt_trans with (y:=(hs,sr,fr,[p;vz] ++ tail)).
  { apply app_trans_const with (lconst:=[p]) (es:=map AI_basic code ++ tail) (es':=[vz] ++ tail); [reflexivity|].
    apply app_trans with (es:=map AI_basic code) (es':=[vz]) (les:=tail). exact Hcode. }
  eapply rt_trans with (y:=(hs,s1,fr,[hp;hp;eight;bump;setp])).
  { apply rt_step. apply r_elimr with (es:=[p;vz;put]) (es':=[]) (les:=[hp;hp;eight;bump;setp]).
    now apply r_store_success. }
  eapply rt_trans with (y:=(hs,s1,fr,[p;hp;eight;bump;setp])).
  { apply rt_step. apply r_elimr with (es:=[hp]) (es':=[p]) (les:=[hp;eight;bump;setp]). now apply r_global_get'. }
  apply app_trans_const with (lconst:=[p]) (es:=[hp;eight;bump;setp]) (es':=[]); [reflexivity|].
  eapply rt_trans with (y:=(hs,s1,fr,[p;eight;bump;setp])).
  { apply rt_step. apply r_elimr with (es:=[hp]) (es':=[p]) (les:=[eight;bump;setp]). now apply r_global_get'. }
  eapply rt_trans with (y:=(hs,s1,fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 (base+8))));setp])).
  { apply rt_step. apply r_elimr with (es:=[p;eight;bump]) (es':=[AI_basic (BI_const_num (VAL_int32 (N_to_i32 (base+8))))]) (les:=[setp]).
    rewrite <- Hadd. constructor. apply rs_binop_success; reflexivity. }
  apply rt_step. now apply r_global_set'.
Qed.
Lemma float_box_expr hs sr fr m base code z :
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z -> base+8 <= mem_length m ->
  run hs sr fr code (VAL_float64 z) ->
  exists m' s', store m base 0 (serialise_num (VAL_float64 z)) 8 = Some m' /\
    supdate_glob (replace_memory sr m') (f_inst fr) glob_mem_ptr
      (VAL_num (VAL_int32 (N_to_i32 (base+8)))) = Some s' /\
    reduce_trans (hs,sr,fr,map AI_basic (box_result glob_mem_ptr T_f64 code))
      (hs,s',fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))]) /\
    smem s' (f_inst fr) = Some m' /\
    exists w, load_i64 m' base = Some (VAL_int64 w) /\ represents_primfloat (prim_of_binary64 z) w.
Proof.
  intros Hi Hm Hg Hb Hspace He. destruct (box_eight_bytes hs sr fr m base code (VAL_float64 z) T_f64
    eq_refl eq_refl Hi Hm Hg Hb Hspace He) as [m' [s' [Hw [Hu [Hr Hm']]]]].
  exists m',s'. repeat split; try assumption. now eapply float_store_represents.
Qed.
Lemma boxed_float_binop_reduce hs sr fr m base i j a b wi wj op f g h :
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z -> base+8 <= mem_length m ->
  lookup_N (f_locs fr) i = Some (VAL_num (VAL_int32 (N_to_i32 a))) ->
  lookup_N (f_locs fr) j = Some (VAL_num (VAL_int32 (N_to_i32 b))) ->
  (Z.of_N a < Wasm_int.Int32.modulus)%Z -> (Z.of_N b < Wasm_int.Int32.modulus)%Z ->
  load_i64 m a = Some (VAL_int64 wi) -> load_i64 m b = Some (VAL_int64 wj) ->
  represents_primfloat f wi -> represents_primfloat g wj ->
  (forall x y, option_map prim_of_binary64 (app_binop_f f64m op x y) =
     Some (h (prim_of_binary64 x) (prim_of_binary64 y))) ->
  exists m' s' z w,
    reduce_trans (hs,sr,fr,map AI_basic (primfloat_binop glob_mem_ptr op i j))
      (hs,s',fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))]) /\
    store m base 0 (serialise_num (VAL_float64 z)) 8 = Some m' /\
    supdate_glob (replace_memory sr m') (f_inst fr) glob_mem_ptr
      (VAL_num (VAL_int32 (N_to_i32 (base+8)))) = Some s' /\
    smem s' (f_inst fr) = Some m' /\ load_i64 m' base = Some (VAL_int64 w) /\
    represents_primfloat (h f g) w.
Proof.
  intros Hidx Hm Hg Hb Hspace Hi Hj Ha Hb' Hwi Hwj Hf Hg' Hspec.
  destruct (float_binop_expr hs sr fr m i j a b wi wj op f g h Hm Hi Hj Ha Hb' Hwi Hwj Hf Hg' Hspec)
    as [z [He Hz]].
  destruct (float_box_expr _ _ _ _ _ _ _ Hidx Hm Hg Hb Hspace He)
    as [m' [s' [Hw [Hu [Hr [Hm' [w [Hl Hval]]]]]]]].
  exists m',s',z,w. rewrite <- Hz. auto 8.
Qed.

Lemma boxed_float_unop_reduce hs sr fr m base i a wi op f h :
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z -> base+8 <= mem_length m ->
  lookup_N (f_locs fr) i = Some (VAL_num (VAL_int32 (N_to_i32 a))) ->
  (Z.of_N a < Wasm_int.Int32.modulus)%Z ->
  load_i64 m a = Some (VAL_int64 wi) -> represents_primfloat f wi ->
  (forall x, prim_of_binary64 (app_unop_f f64m op x) = h (prim_of_binary64 x)) ->
  exists m' s' z w,
    reduce_trans (hs,sr,fr,map AI_basic (primfloat_unop glob_mem_ptr op i))
      (hs,s',fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))]) /\
    store m base 0 (serialise_num (VAL_float64 z)) 8 = Some m' /\
    supdate_glob (replace_memory sr m') (f_inst fr) glob_mem_ptr
      (VAL_num (VAL_int32 (N_to_i32 (base+8)))) = Some s' /\
    smem s' (f_inst fr) = Some m' /\ load_i64 m' base = Some (VAL_int64 w) /\
    represents_primfloat (h f) w.
Proof.
  intros Hidx Hm Hg Hb Hspace Hi Ha Hwi Hf Hspec.
  destruct (float_unop_expr hs sr fr m i a wi op f h Hm Hi Ha Hwi Hf Hspec) as [z [He Hz]].
  destruct (float_box_expr _ _ _ _ _ _ _ Hidx Hm Hg Hb Hspace He)
    as [m' [s' [Hw [Hu [Hr [Hm' [w [Hl Hval]]]]]]]].
  exists m',s',z,w. rewrite <- Hz. auto 8.
Qed.
Lemma float_relop_expr hs sr fr m i j a b wi wj op f g h :
  smem sr (f_inst fr) = Some m ->
  lookup_N (f_locs fr) i = Some (VAL_num (VAL_int32 (N_to_i32 a))) ->
  lookup_N (f_locs fr) j = Some (VAL_num (VAL_int32 (N_to_i32 b))) ->
  (Z.of_N a < Wasm_int.Int32.modulus)%Z -> (Z.of_N b < Wasm_int.Int32.modulus)%Z ->
  load_i64 m a = Some (VAL_int64 wi) -> load_i64 m b = Some (VAL_int64 wj) ->
  represents_primfloat f wi -> represents_primfloat g wj ->
  (forall x y, app_relop_f f64m op x y = h (prim_of_binary64 x) (prim_of_binary64 y)) ->
  run hs sr fr (load_local_f64 i ++ load_local_f64 j ++ [BI_relop T_f64 (Relop_f op)])
    (VAL_int32 (wasm_bool (h f g))).
Proof.
  intros Hm Hi Hj Ha Hb Hwi Hwj Hf Hg Hspec.
  set (x := Bits.b64_of_bits (Wasm_int.Int64.unsigned wi)).
  set (y := Bits.b64_of_bits (Wasm_int.Int64.unsigned wj)).
  assert (E : app_relop (Relop_f op) (VAL_float64 x) (VAL_float64 y) = h f g).
  { change (app_relop_f f64m op x y = h f g). rewrite Hspec.
    change (prim_of_binary64 x = f) in Hf. change (prim_of_binary64 y = g) in Hg. now rewrite Hf,Hg. }
  rewrite !map_app. eapply rt_trans. apply app_trans.
  exact (float_operand_reduce _ _ _ _ _ _ _ Hm Hi Ha Hwi).
  set (rel := AI_basic (BI_relop T_f64 (Relop_f op))).
  set (vx := AI_basic (BI_const_num (VAL_float64 x))).
  set (vy := AI_basic (BI_const_num (VAL_float64 y))).
  eapply rt_trans with (y:=(hs,sr,fr,[vx;vy;rel])).
  - apply app_trans_const with (lconst:=[vx]) (es:=map AI_basic (load_local_f64 j) ++ [rel])
        (es':=[vy;rel]); [reflexivity|].
    apply app_trans with (es:=map AI_basic (load_local_f64 j)) (es':=[vy]) (les:=[rel]).
    exact (float_operand_reduce _ _ _ _ _ _ _ Hm Hj Hb Hwj).
  - rewrite <- E. apply rt_step. constructor. apply rs_relop; reflexivity.
Qed.

Lemma select_i32_reduce hs s f (c : bool) yes no :
  let t := T_num T_i32 in
  run hs s f [BI_const_num (VAL_int32 (wasm_bool c)); BI_if (BT_valtype (Some t))
    [BI_const_num (VAL_int32 yes)] [BI_const_num (VAL_int32 no)]]
    (VAL_int32 (if c then yes else no)).
Proof.
  intros t. eapply rt_trans with (y:=(hs,s,f,[AI_basic (BI_block (BT_valtype (Some t))
    [BI_const_num (VAL_int32 (if c then yes else no))])])).
  - destruct c; apply rt_step; apply r_simple; [apply rs_if_true; discriminate|apply rs_if_false; reflexivity].
  - eapply rt_trans with (y:=(hs,s,f,[AI_label 1 [] [AI_basic (BI_const_num (VAL_int32 (if c then yes else no)))]])).
    + apply rt_step. eapply r_block with (vs:=[]) (t1s:=[]) (t2s:=[t]); reflexivity.
    + apply rt_step. constructor. apply rs_label_const. reflexivity.
Qed.
Lemma boxed_float_of_uint63_reduce hs sr fr m base i addr n :
  lookup_N (inst_mems (f_inst fr)) 0 = Some 0 ->
  smem sr (f_inst fr) = Some m ->
  sglob_val sr (f_inst fr) glob_mem_ptr = Some (VAL_num (VAL_int32 (N_to_i32 base))) ->
  (Z.of_N base < Wasm_int.Int32.modulus)%Z -> base+8 <= mem_length m ->
  lookup_N (f_locs fr) i = Some (VAL_num (VAL_int32 (N_to_i32 addr))) ->
  (Z.of_N addr < Wasm_int.Int32.modulus)%Z ->
  load_i64 m addr = Some (VAL_int64 (Wasm_int.Int64.repr (Uint63.to_Z n))) ->
  exists m' s' z w,
    reduce_trans (hs,sr,fr,map AI_basic (primfloat_of_uint63_instrs glob_mem_ptr i))
      (hs,s',fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 base)))]) /\
    store m base 0 (serialise_num (VAL_float64 z)) 8 = Some m' /\
    supdate_glob (replace_memory sr m') (f_inst fr) glob_mem_ptr
      (VAL_num (VAL_int32 (N_to_i32 (base+8)))) = Some s' /\
    smem s' (f_inst fr) = Some m' /\ load_i64 m' base = Some (VAL_int64 w) /\
    represents_primfloat (PrimFloat.of_uint63 n) w.
Proof.
  intros Hidx Hm Hg Hb Hspace Hi Ha Hn.
  set (num := Wasm_int.Int64.repr (Uint63.to_Z n)) in *.
  assert (Hr : run hs sr fr (load_local_i64 i) (VAL_int64 num)).
  { unfold load_i64 in Hn. destruct (load m addr 0 8) as [bs|] eqn:E; try discriminate.
    eapply rt_trans with (y:=(hs,sr,fr,[AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)));
      AI_basic (BI_load T_i64 None {|memarg_offset:=0; memarg_align:=2|})])).
    - apply rt_step. apply r_elimr with (es := [AI_basic (BI_local_get i)])
        (es' := [AI_basic (BI_const_num (VAL_int32 (N_to_i32 addr)))])
        (les := [AI_basic (BI_load T_i64 None {|memarg_offset:=0; memarg_align:=2|})]).
      apply r_local_get with (v:=VAL_num (VAL_int32 (N_to_i32 addr))). exact Hi.
    - assert (Hval : wasm_deserialise bs T_i64 = VAL_int64 num) by congruence.
      rewrite <- Hval. apply rt_step. eapply r_load_success; [exact Hm|].
      cbn. rewrite Wasm_int.Int32.Z_mod_modulus_id by lia. now rewrite N2Z.id. }
  set (z := Wasm_float.float_convert_ui64 f64m num).
  pose proof (eval_cvt_code hs sr fr (load_local_i64 i) (VAL_int64 num) (VAL_float64 z)
    T_f64 CVO_convert T_i64 (Some SX_U) Hr eq_refl eq_refl eq_refl) as Hconv.
  destruct (float_box_expr _ _ _ _ _ _ _ Hidx Hm Hg Hb Hspace Hconv)
    as [m' [s' [Hw [Hu [Hrun [Hm' [w [Hl Hv]]]]]]]].
  exists m',s',z,w. rewrite <- f64_of_uint63_correct. auto 8.
Qed.
Lemma i32_if_expr hs s f (c : bool) test yes no value :
  run hs s f test (VAL_int32 (wasm_bool c)) ->
  run hs s f (if c then yes else no) (VAL_int32 value) ->
  run hs s f (test ++ [BI_if (BT_valtype (Some (T_num T_i32))) yes no]) (VAL_int32 value).
Proof.
  intros Htest Hbranch. rewrite map_app. eapply rt_trans. apply app_trans. exact Htest.
  eapply rt_trans with (y:=(hs,s,f,[AI_basic (BI_block (BT_valtype (Some (T_num T_i32))) (if c then yes else no))])).
  - destruct c; apply rt_step; apply r_simple; [apply rs_if_true; discriminate|apply rs_if_false; reflexivity].
  - eapply rt_trans with (y:=(hs,s,f,[AI_label 1 [] (map AI_basic (if c then yes else no))])).
    + apply rt_step. eapply r_block with (vs:=[]) (t1s:=[]) (t2s:=[T_num T_i32]); reflexivity.
    + eapply rt_trans with (y:=(hs,s,f,[AI_label 1 [] [AI_basic (BI_const_num (VAL_int32 value))]])).
      * pose proof (reduce_trans_label _ _ _ _ _ _ _ _ _
          (LH_rec [] 1 [] (LH_base [] []) []) Hbranch) as Hlabel.
        cbn in Hlabel. rewrite seq.cats0 in Hlabel. exact Hlabel.
      * apply rt_step. constructor. apply rs_label_const. reflexivity.
Qed.
Lemma i64_if_expr hs s f (c : bool) test yes no value :
  run hs s f test (VAL_int32 (wasm_bool c)) ->
  run hs s f (if c then yes else no) (VAL_int64 value) ->
  run hs s f (test ++ [BI_if (BT_valtype (Some (T_num T_i64))) yes no]) (VAL_int64 value).
Proof.
  intros Htest Hbranch. rewrite map_app. eapply rt_trans. apply app_trans. exact Htest.
  eapply rt_trans with (y:=(hs,s,f,[AI_basic (BI_block (BT_valtype (Some (T_num T_i64))) (if c then yes else no))])).
  - destruct c; apply rt_step; apply r_simple; [apply rs_if_true; discriminate|apply rs_if_false; reflexivity].
  - eapply rt_trans with (y:=(hs,s,f,[AI_label 1 [] (map AI_basic (if c then yes else no))])).
    + apply rt_step. eapply r_block with (vs:=[]) (t1s:=[]) (t2s:=[T_num T_i64]); reflexivity.
    + eapply rt_trans with (y:=(hs,s,f,[AI_label 1 [] [AI_basic (BI_const_num (VAL_int64 value))]])).
      * pose proof (reduce_trans_label _ _ _ _ _ _ _ _ _
          (LH_rec [] 1 [] (LH_base [] []) []) Hbranch) as Hlabel.
        cbn in Hlabel. rewrite seq.cats0 in Hlabel. exact Hlabel.
      * apply rt_step. constructor. apply rs_label_const. reflexivity.
Qed.
Lemma unsigned_lt_expr hs sr fr ca cb a b :
  (0 <= a < 2^64)%Z -> (0 <= b < 2^64)%Z ->
  run hs sr fr ca (VAL_int64 (Wasm_int.Int64.repr a)) ->
  run hs sr fr cb (VAL_int64 (Wasm_int.Int64.repr b)) ->
  run hs sr fr (ca ++ cb ++ [BI_relop T_i64 (Relop_i (ROI_lt SX_U))])
    (VAL_int32 (wasm_bool (Z.ltb a b))).
Proof.
  intros Ba Bb Ha Hb. rewrite !map_app.
  eapply rt_trans. apply app_trans. exact Ha.
  set (rel := AI_basic (BI_relop T_i64 (Relop_i (ROI_lt SX_U)))).
  set (va := AI_basic (BI_const_num (VAL_int64 (Wasm_int.Int64.repr a)))).
  set (vb := AI_basic (BI_const_num (VAL_int64 (Wasm_int.Int64.repr b)))).
  eapply rt_trans with (y:=(hs,sr,fr,[va;vb;rel])).
  - apply app_trans_const with (lconst:=[va]) (es:=map AI_basic cb ++ [rel])
        (es':=[vb;rel]); [reflexivity|]. apply app_trans with (es:=map AI_basic cb) (es':=[vb]) (les:=[rel]). exact Hb.
  - assert (E : app_relop (Relop_i (ROI_lt SX_U)) (VAL_int64 (Wasm_int.Int64.repr a))
       (VAL_int64 (Wasm_int.Int64.repr b)) = Z.ltb a b).
    { change ((if Coqlib.zlt (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr a)) (Wasm_int.Int64.unsigned (Wasm_int.Int64.repr b))
               then true else false) = Z.ltb a b).
      rewrite !Wasm_int.Int64.unsigned_repr by (change Wasm_int.Int64.max_unsigned with 18446744073709551615%Z; lia).
      destruct (Coqlib.zlt a b); [symmetry; apply Z.ltb_lt|symmetry; apply Z.ltb_ge]; lia. }
    rewrite <- E. apply rt_step. constructor. apply rs_relop; reflexivity.
Qed.
End FloatExpressions.
