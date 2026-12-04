import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

for (const [name, expected] of Object.entries({
    joined: [97, 98, 99], slice: [98, 99], empty_slice: [], nul: [0, 122],
    large_byte: 255n, missing_byte: 0n, byte_count: 65536n,
    compare_prefix: 3, compare_different: 5, compare_equal: 1
})) {
    const bytes = readFileSync(`CertiRocq.Tests.string_unit_tests.${name}.wasm`);
    const {instance: {exports: e}} = await WebAssembly.instantiate(bytes);
    e.main_function();
    assert.equal(e.out_of_mem.value, 0, name);
    const p = e.result.value, memory = new DataView(e.memory.buffer);
    const actual = Array.isArray(expected)
        ? Array.from(new Uint8Array(memory.buffer, memory.getUint32(p, true),
                                    memory.getUint32(p + 4, true)))
        : typeof expected === 'bigint' ? memory.getBigUint64(p, true) : p;
    assert.deepEqual(actual, expected, name);
}
