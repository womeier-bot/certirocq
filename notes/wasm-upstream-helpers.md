# WasmCert helper-lemma extraction

This branch consumes an in-progress WasmCert API, not the installed WasmCert
v2.2.1. The upstream worktree is
`/tmp/opencode/wasmcert-coq-worktrees/certirocq-helper-lemmas`, on branch
`certirocq-helper-lemmas`, based on `58a3d3f`.
The required helper API is at WasmCert commit
`ad7428a73a25446bbd8cd1175e9a8266eed3ab3e` on the `womeier-bot/WasmCert-Coq`
fork.

## Contributions

- `Wasm.opsem_properties`: multi-step context/frame closure, arbitrary label
  and frame arities, suffix and constant-prefix corollaries.
- `Wasm.memory_operations_properties`: byte read-after-write, preservation for
  either ordering of disjoint intervals, arbitrary-width store success and
  preservation, store/load laws, offset normalization, arbitrary-growth read
  preservation, numerical serialization round trip, and byte-length decoding
  bounds. The serialization proof retains its IrisWasm attribution.
- `Wasm.store_operations_properties`: global lookup/update laws with resolved
  address non-aliasing, a `NoDup` corollary, component noninterference, element
  drop, and arbitrary-table/reference update laws.
- `Wasm.list_extra`: direct `mapi` length equality and an `option_map` lookup
  equation, with success/failure corollaries. Accumulator proofs are private.

Memory growth changes the minimum memory limit. Its API describes that effect
and preserves the maximum; it deliberately does not claim full type preservation.

## Downstream transition

The backend retains compatibility statements where they avoid unrelated proof
changes. The old equation-premise length lemma is named `mapi_length_compat`;
its proof uses `list_extra.mapi_length`. Lookup proofs come directly from
WasmCert. The compiler still uses its local `mapi_aux_acc_snoc` in proofs that
inspect the accumulator.

Before merging this CertiRocq branch, pin the above WasmCert revision in the
dependency setup. Do not silently use installed
v2.2.1: its `write_bytes` implementation and memory interface differ.

## Validation

In the WasmCert worktree:

```sh
dune build theories/list_extra.vo theories/opsem_properties.vo \
  theories/memory_operations_properties.vo \
  theories/store_operations_properties.vo \
  theories/instantiation_properties.vo theories/instantiation_func.vo \
  tests/helper_lemmas/mapi_tests.vo tests/helper_lemmas/opsem_tests.vo \
  tests/helper_lemmas/memory_tests.vo tests/helper_lemmas/store_tests.vo
```

To build CertiRocq against that worktree, add
`-R /path/to/wasmcert/_build/default/theories Wasm` to the Rocq flags.
The backend must be rebuilt against that dependency; old Wasm-dependent `.vo`
files cannot be reused.

The new upstream modules and regression examples also pass `coqchk`. Backend
validation reuses the original checkout's compiled non-Wasm libraries, while
rebuilding the Wasm backend in this worktree. The utility, translation
correctness, primitive correctness, typing, compiler-wrapper, instantiation,
and top-level theorem files all passed.
