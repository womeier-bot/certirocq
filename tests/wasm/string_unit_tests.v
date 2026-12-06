Set Warnings "-primitive-turned-into-axiom".
From CertiRocq.Plugin Require Import CertiRocq.
From Stdlib Require Import PrimString Uint63.

Open Scope pstring_scope.
Open Scope uint63_scope.
Definition joined := PrimString.cat "" "abc".
Definition slice := PrimString.sub (PrimString.cat "ab" "cd") 1 2.
Definition empty_slice := PrimString.sub "abc" 9223372036854775807 1.
Definition nul := PrimString.cat (PrimString.make 1 256) "z".
Definition large_byte := PrimString.get (PrimString.make 131073 511) 131072.
Definition missing_byte := PrimString.get "abc" 4294967296.
Definition byte_count := PrimString.length (PrimString.make 65536 0).
Definition compare_prefix := PrimString.compare "abc" "abcd".
Definition compare_different := PrimString.compare "abz" "aba".
Definition compare_equal := PrimString.compare "" "".

CertiRocq Compile Wasm joined.
CertiRocq Compile Wasm slice.
CertiRocq Compile Wasm empty_slice.
CertiRocq Compile Wasm nul.
CertiRocq Compile Wasm large_byte.
CertiRocq Compile Wasm missing_byte.
CertiRocq Compile Wasm byte_count.
CertiRocq Compile Wasm compare_prefix.
CertiRocq Compile Wasm compare_different.
CertiRocq Compile Wasm compare_equal.
