# Wasm backend tests

`make run` compiles and executes the program suite, Uint63 unit tests, and
foreign-import regression. `make run_foreign_import_tests` runs only the latter.
Use the Rocq 9.2 toolchain with this checkout's plugin installed.

The foreign-import test checks that unused registrations do not add imports,
and checks two registered imports with different arities,
their names and argument order, boxed values passed through the shared heap,
the exported function table, inline Uint63 computation after the imports, and
early return when the first import sets `out_of_mem`.
Registrations use the actual Rocq arity on the Rocq 9.2 frontend, not the
older frontend's extra dummy force argument. The test checks the host arities
and requires the calls to occur, so accidentally returning a partial
application cannot masquerade as a successful foreign call.

## Proof boundary

Foreign-call import generation is an experimental compiler extension. The
backend correctness theorem still assumes `prim_imports penv = []`.
The port also retains the original extension's admitted foreign-call case
in `bs_wasm_related_Eprim`; downstream proofs using it inherit that assumption.
These runtime tests do not prove that extension correct or remove either
limitation. There is no multi-memory requirement.
