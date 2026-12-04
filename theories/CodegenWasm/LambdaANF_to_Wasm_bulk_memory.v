From Stdlib Require Import List ZArith Nnat Lia Relations.Relation_Operators.
From compcert Require Import Integers.
From Stdlib Require Import Uint63 PString.
From Wasm Require Import datatypes operations host opsem type_preservation.
From CertiRocq Require Import CodegenWasm.LambdaANF_to_Wasm CodegenWasm.LambdaANF_to_Wasm_utils
  CodegenWasm.LambdaANF_to_Wasm_primstrings_correct.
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
