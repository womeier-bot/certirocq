(* Runtime regression for registered primitives realized by Wasm imports.
   This tests the unproved foreign-call extension, not its correctness proof. *)
From Stdlib Require Import Uint63.
From CertiRocq.Plugin Require Import CertiRocq.

Axiom host_subtract : int -> int -> int.
Axiom host_shift : int -> int.

(* Constant forcing contributes a leading argument, ignored by the host.
   prim_alloc does not add a tinfo argument to the Wasm calling convention. *)
CertiRocq Register [
  host_subtract => "test_subtract" 3 with tinfo,
  host_shift => "test_shift" 2 with tinfo
] Include [ ].

(* Even with the registrations above, a pure program must have no imports. *)
Definition unused_imports : bool := true.
CertiRocq Compile Wasm unused_imports.

Definition imported_calls : bool :=
  let difference := host_subtract 10 3 in
  let shifted := host_shift difference in
  Uint63.eqb shifted 12.

CertiRocq Compile Wasm imported_calls.
