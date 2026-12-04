From Stdlib Require Import List ZArith Uint63.
From Corelib Require PrimStringAxioms.
From Wasm Require Import datatypes.
From CertiRocq Require Import Common.compM Common.Pipeline_utils
  CodegenWasm.LambdaANF_to_Wasm_primints.
From MetaRocq Require Import Common.Kernames Utils.bytestring.
From ExtLib Require Import Structures.Monad.
Import ListNotations MonadNotation.
Local Open Scope list_scope.

Section Translation.
Variables glob_mem_ptr glob_tmp_i32 glob_out_of_mem glob_tmp1 glob_tmp2 glob_tmp3 : globalidx.
Variable max_mem_pages : N.
(* A string value points to {data:i32, length:i32}. Keep bytes unchanged,
   including embedded NUL. The bump pointer stays four-byte aligned. *)
Local Notation hp := (BI_global_get glob_mem_ptr).
Local Notation c32 z := (BI_const_num (VAL_int32 (Wasm_int.Int32.repr z))).
Local Notation c64 z := (BI_const_num (Z_to_VAL_i64 z)).
Local Notation bin32 op := (BI_binop T_i32 (Binop_i op)).
Local Notation bin64 op := (BI_binop T_i64 (Binop_i op)).
Local Notation rel64 op := (BI_relop T_i64 (Relop_i op)).
Local Notation wide := (BI_cvtop T_i64 CVO_extend T_i32 (Some SX_U)).
Local Notation narrow := (BI_cvtop T_i32 CVO_wrap T_i64 None).
Local Notation arg off := ({|memarg_offset := off%N; memarg_align := 2%N|}).
Local Notation data x := [BI_local_get x; BI_load T_i32 None (arg 0)].
Local Notation len x := [BI_local_get x; BI_load T_i32 None (arg 4); wide].
Local Notation tmp := (BI_global_get glob_tmp1).
Local Notation put := (BI_global_set glob_tmp1).
Local Notation bytearg := ({|memarg_offset := 0%N; memarg_align := 0%N|}).
Definition abort := [c32 1; BI_global_set glob_out_of_mem; BI_return].

(* tmp = byte count. Compute the end address in i64 before narrowing.
   tmp2 holds the aligned end address; reserve the backend's heap slack. *)
Definition write_descriptor :=
  [hp; hp; c32 8; bin32 BOI_add; BI_store T_i32 None (arg 0);
   hp; tmp; narrow; BI_store T_i32 None (arg 4)].
Definition aligned_end :=
  [hp; wide; tmp; bin64 BOI_add; c64 11; bin64 BOI_add; c64 (-4); bin64 BOI_and].
Definition page_count :=
  [BI_global_get glob_tmp2; c64 65567; bin64 BOI_add; c64 16; bin64 (BOI_shr SX_U); narrow].
Definition exceeds_limit :=
  [BI_global_get glob_tmp2; c64 (Z.of_N max_mem_pages * 65536 - 32); rel64 (ROI_gt SX_U)].
Definition page_delta := [BI_global_get glob_tmp_i32; BI_memory_size; bin32 BOI_sub].
Definition grow_pages :=
  page_delta ++ [BI_memory_grow;
   c32 (-1); BI_relop T_i32 (Relop_i ROI_eq); BI_if (BT_valtype None) abort []].
Definition needs_growth :=
  [BI_global_get glob_tmp_i32; BI_memory_size; BI_relop T_i32 (Relop_i (ROI_gt SX_U))].
Definition ensure_pages := needs_growth ++ [BI_if (BT_valtype None) grow_pages []].
Definition reserve :=
  aligned_end ++ [BI_global_set glob_tmp2] ++ exceeds_limit ++ [BI_if (BT_valtype None) abort []] ++
  page_count ++ [BI_global_set glob_tmp_i32] ++ ensure_pages ++ write_descriptor.
Definition finish := [hp; BI_global_get glob_tmp2; narrow; BI_global_set glob_mem_ptr].
Definition dest := [hp; c32 8; bin32 BOI_add].
Fixpoint literal_stores (off : N) (chars : list PrimString.char63) : list basic_instruction :=
  match chars with
  | [] => []
  | ch :: tl =>
      hp :: c32 (Uint63.to_Z ch) ::
      BI_store T_i32 (Some Tp_i8) {|memarg_offset := off; memarg_align := 0%N|} ::
      literal_stores (N.succ off) tl
  end.
Definition string_literal (s : PrimString.string) :=
  [c64 (Uint63.to_Z (PrimString.length s)); put] ++ reserve ++
  literal_stores 8%N (PrimStringAxioms.to_list s) ++ finish.

Definition box (code : list basic_instruction) :=
  [hp] ++ code ++
  [BI_store T_i64 None (arg 0); hp] ++ increment_glob_mem_ptr glob_mem_ptr 8%N.
Definition min64 (a b : list basic_instruction) :=
  a ++ b ++ [rel64 (ROI_lt SX_U); BI_if (BT_valtype (Some (T_num T_i64))) a b].
Definition maxlen := [c64 (Uint63.to_Z PrimString.max_length)].
Definition offset x := data x ++ [BI_global_get glob_tmp3; narrow; bin32 BOI_add].
Definition get x i := box (load_local_i64 i ++ len x ++
  [rel64 (ROI_lt SX_U); BI_if (BT_valtype (Some (T_num T_i64)))
    (data x ++ load_local_i64 i ++ [narrow; bin32 BOI_add; BI_load T_i64 (Some (Tp_i8,SX_U)) bytearg])
    [c64 0]]).
Definition make n ch := min64 (load_local_i64 n) maxlen ++ [put] ++ reserve ++ dest ++
  load_local_i64 ch ++ [narrow; tmp; narrow; BI_memory_fill] ++ finish.
Definition sub x off n :=
  min64 (len x) (load_local_i64 off) ++ [BI_global_set glob_tmp3] ++
  min64 (len x ++ [BI_global_get glob_tmp3; bin64 BOI_sub]) (load_local_i64 n) ++
  [put] ++ reserve ++ dest ++ offset x ++ [tmp; narrow; BI_memory_copy] ++ finish.
Definition cat x y :=
  min64 (len x ++ len y ++ [bin64 BOI_add]) maxlen ++ [put] ++ reserve ++
  dest ++ data x ++ len x ++ [narrow; BI_memory_copy] ++
  dest ++ len x ++ [narrow; bin32 BOI_add] ++ data y ++ [tmp] ++ len x ++
  [bin64 BOI_sub; narrow; BI_memory_copy] ++ finish.
Definition cmp_result (a b : list basic_instruction) :=
  a ++ b ++ [rel64 ROI_eq; BI_if (BT_valtype (Some (T_num T_i32))) [c32 1]
    (a ++ b ++ [rel64 (ROI_lt SX_U); BI_if (BT_valtype (Some (T_num T_i32))) [c32 3] [c32 5]])].
Definition read_byte x := offset x ++ [BI_load T_i64 (Some (Tp_i8,SX_U)) bytearg].
Definition compare_strings x y :=
  min64 (len x) (len y) ++ [put; c64 0; BI_global_set glob_tmp3;
    BI_block (BT_valtype None) [BI_loop (BT_valtype None)
      ([BI_global_get glob_tmp3; tmp; rel64 ROI_eq; BI_br_if 1%N] ++
       read_byte x ++ read_byte y ++ [rel64 ROI_ne; BI_br_if 1%N;
       BI_global_get glob_tmp3; c64 1; bin64 BOI_add; BI_global_set glob_tmp3; BI_br 0%N])];
    BI_global_get glob_tmp3; tmp; rel64 ROI_eq;
    BI_if (BT_valtype (Some (T_num T_i32))) (cmp_result (len x) (len y))
      (cmp_result (read_byte x) (read_byte y))].

Inductive stringop := MaxLength | Length | Get | Make | Sub | Cat | Compare.
Definition string_map : KernameMap.t stringop :=
  fold_right (fun '(id, op) => KernameMap.add
    (MPfile ["PrimString"%bs;"Strings"%bs;"Corelib"%bs], id) op)
    (KernameMap.empty _) [("max_length"%bs,MaxLength);("length"%bs,Length);
    ("get"%bs,Get);("make"%bs,Make);("sub"%bs,Sub);("cat"%bs,Cat);("compare"%bs,Compare)].
Definition string_op (op : stringop) (args : list localidx) : error (list basic_instruction) :=
  match op, args with
  | MaxLength, [] => Ret (box maxlen)
  | Length, [x] => Ret (box (len x))
  | Get, [x;i] => Ret (get x i)
  | Make, [n;c] => Ret (make n c)
  | Sub, [x;i;n] => Ret (sub x i n)
  | Cat, [x;y] => Ret (cat x y)
  | Compare, [x;y] => Ret (compare_strings x y)
  | _, _ => Err "Unsupported string primitive or arity"
  end.

End Translation.
