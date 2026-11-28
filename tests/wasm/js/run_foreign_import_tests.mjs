// Exercise the actual emitted module: import names/arities, shifted function
// indices and closure calls, boxed arguments/results, inline Uint63 operations,
// and the out-of-memory check after a foreign call.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const module = new WebAssembly.Module(
    readFileSync('CertiRocq.Tests.foreign_imports.imported_calls.wasm'),
);
const imports = WebAssembly.Module.imports(module);
for (const name of ['test_subtract', 'test_shift']) {
    assert(imports.some(i => i.module === 'env' && i.name === name && i.kind === 'function'),
        `missing env.${name} function import`);
}

function run(outOfMemory) {
    let instance;
    const calls = [];
    const readInt = pointer =>
        new DataView(instance.exports.memory.buffer).getBigUint64(pointer, true);
    const returnInt = value => {
        const pointer = Math.ceil(instance.exports.mem_ptr.value / 8) * 8;
        new DataView(instance.exports.memory.buffer).setBigUint64(pointer, value, true);
        instance.exports.mem_ptr.value = pointer + 8;
        instance.exports.result.value = pointer;
    };
    // Registered but unused runtime builtins may also appear in the import
    // section. They must never be invoked by this program.
    const env = {};
    for (const { module: namespace, name, kind } of imports) {
        assert.equal(namespace, 'env');
        assert.equal(kind, 'function');
        env[name] = () => { throw new Error(`unexpected call to env.${name}`); };
    }
    env.test_subtract = (...args) => {
        assert.equal(args.length, 3, 'force argument plus two Rocq values');
        const [, left, right] = args;
        calls.push(['subtract', readInt(left), readInt(right)]);
        if (outOfMemory) {
            instance.exports.out_of_mem.value = 1;
        } else {
            returnInt(readInt(left) - readInt(right));
        }
    };
    env.test_shift = (...args) => {
        assert.equal(args.length, 2, 'force argument plus one Rocq value');
        const [, value] = args;
        calls.push(['shift', readInt(value)]);
        returnInt(readInt(value) + 5n);
    };
    instance = new WebAssembly.Instance(module, { env });
    assert(instance.exports.table instanceof WebAssembly.Table,
        'the backend table must remain exported');
    instance.exports.main_function();
    if (outOfMemory) {
        assert.equal(instance.exports.out_of_mem.value, 1);
        assert.deepEqual(calls, [['subtract', 10n, 3n]],
            'no continuation or second import after allocation failure');
    } else {
        assert.equal(instance.exports.out_of_mem.value, 0);
        assert.equal(instance.exports.result.value, 3, 'Rocq true');
        assert.deepEqual(calls, [['subtract', 10n, 3n], ['shift', 7n]]);
    }
}

run(false);
run(true);
console.log('Foreign import tests passed (success and out-of-memory).');
