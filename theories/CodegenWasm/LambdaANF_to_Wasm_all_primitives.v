From Wasm Require Import host.
From CertiRocq Require Import
  CodegenWasm.LambdaANF_to_Wasm CodegenWasm.LambdaANF_to_Wasm_correct
  CodegenWasm.LambdaANF_to_Wasm_primints_correct CodegenWasm.LambdaANF_to_Wasm_primops_correct
  CodegenWasm.LambdaANF_to_Wasm_exponent_correct CodegenWasm.LambdaANF_to_Wasm_compare_correct.

Theorem primitive_operation_reduces_proof `{ho : host} cenv fenv penv pfs :
  prim_funs_env_wellformed cenv penv pfs -> primitive_operation_reduces cenv fenv penv pfs.
Proof.
  intros W [i|f|s].
  - apply integer_operation_reduces. exact (proj1 W).
  - now apply float_operation_reduces.
  - now apply string_operation_reduces.
Qed.
