# CompiledTextGuards: guards in a loop, on a fast and a slow machine

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

[`tiny.qec`](tiny.qec) measures one data qubit twice, decodes both records, and applies frame updates that
depend on them:

```
measure Z[LogicData[0][0]] -> c[0,1)
measure Z[LogicData[0][0]] -> c[1,2)
decode rounds=1 c[0,2)
when c[0,2), c[1,2):
  frame X[LogicData[0][0]]
for 0 <= i < n:
  when c[0,1):
    frame on c[1,2) Z[LogicData[0][0]]
```

Compiled for two machines, it keeps its loop, its guards and the two parity groups of the first guard.

| Machine | Measurement | Decode | Frame or selector | Classical bandwidth | Stated time bounds, `n = 2` |
|---|---:|---:|---:|---:|---:|
| `fast.machine` | 500 ns | 1200 ns | 400 ns | 10 bits/us | 1200–4600 ns |
| `slow.machine` | 1100 ns | 2500 ns | 1200 ns | 3 bits/us | 2500–11900 ns |

## The numbers by hand

The listing uses one data qubit. In the longest case it runs two measurements, one decode, a selector transfer
and a frame update for the first guard, and the same two steps in every iteration:

```
2*measurement + decode + (2 + 2*n)*frame
```

This is `3000 + 800*n` ns on the fast machine and `7100 + 2400*n` ns on the slow one. The two selector transfers
of the first guard run together. They carry two bits and one bit, which need 5 + 3 = 8 bits/us in 400 ns and 2 +
1 = 3 bits/us in 1200 ns. The lower bound for `n = 2` is the decode, which always runs; it is not tight.

## Files

| File | Content |
|---|---|
| `fast.sysspec`, `slow.sysspec` | Budgets as numbers, for `n = 2` |
| `fast.symbolic.sysspec`, `slow.symbolic.sysspec` | Budgets as formulas in `n`; they stay valid when the value of `n` changes |
| `fast.sysprog`, `slow.sysprog`, `fast.symbolic.sysprog`, `slow.symbolic.sysprog` | The listings compiled with these budgets |

A budget may use `+`, `-` (never below zero), `*`, `/`, `%`, powers and parentheses over the parameters. The
Lean reader is [ParametricResourceSpec.lean](../../QParamSpecSys/Certificate/ParametricResourceSpec.lean).
Budgets are written by the author; the compiler does not infer them.

## Check

The resource VM **refuses** these listings (`DUPLICATE_OPERAND`), because the groups `c[0:1]` and `c[1]` of the
first guard overlap. The Python path analysis counts the groups as separate transfers and admits all four
listings. It runs every choice of the guards; for `n = 2` there are 8. From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
python3 -m ftq_vm.guard_paths FormalRV/Examples/CompiledTextGuards/fast.sysprog
python3 -m unittest ftq_vm.test_symbolic_resource_specs ftq_vm.test_compiled_text_guard_repetition
```

- [`compiled_text_guards.cases`](../../../ftq_vm/ocaml/test/cases/compiled_text_guards.cases) records the
  refusal for `n = 0` to `3` on both machines. The other cases there (less bandwidth, no decoder, a longer
  decode, a missing decode) end in the same refusal. The difference between the VMs is described in
  [VM_RULES_PYTHON_ONLY_2026-10-11.md](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md).
- The path analysis prints `"maximum_path_time_ns": 4600` for the fast listing.
- `test_compiled_text_guard_repetition` compares selected paths with the formula, up to `n = 50000` (100,006
  instructions when every guard is taken).

To compile a listing again, build the compiler and `nexpr_canon` as in the
[compiler guide](../../../compiler/README.md#compile-a-small-example). Then:

```sh
mkdir -p compiler/_scratch/guards
compiler/_build/default/bin/qec_sys.exe FormalRV/Examples/CompiledTextGuards/tiny.qec \
  --machine FormalRV/Examples/CompiledTextGuards/fast.machine \
  --system-spec FormalRV/Examples/CompiledTextGuards/fast.symbolic.sysspec \
  -o compiler/_scratch/guards/fast.symbolic.sysprog
```

No Lean module checks the files of this folder. The compiler does not claim an optimal schedule.
