# CompilerSSAIntegrity: a check that stops early is not a pass

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

In a listing every measurement record is written once (single assignment). A checker walks through the calls and
loops to verify this. If the walk stops early, because of a huge loop or an endless recursion, the part already
seen may look fine. The four listings test that such a walk is never reported as a success. They share a small
test machine: a measurement takes 1000 ns, a decode 1500 ns.

| File | What it contains | Python VM | Resource VM |
| --- | --- | --- | --- |
| [`distinct.sysprog`](distinct.sysprog) | Two measurements into `c[0]` and `c[1]`, one decode | 1 qubit, 3500 ns | 1 qubit, 3500 ns |
| [`duplicate.sysprog`](duplicate.sysprog) | The second measurement writes `c[0]` again | `RECORD_OVERWRITE` | validated; reports `record_overwrite` once in `protocol_findings` |
| [`overflow.sysprog`](overflow.sysprog) | A loop with `2^63` trips | `EXECUTION_LIMIT` at 100 operations | `ARITHMETIC_OVERFLOW` |
| [`recursive.sysprog`](recursive.sysprog) | A gadget that calls itself | `RECURSION` | `RECURSION` |

By hand, the first listing takes 1000 + 1000 + 1500 = 3500 ns on one qubit.

## Checks

From the repository root:

```sh
python3 -m unittest ftq_vm.test_ssa_integrity -v
dune runtest --root ftq_vm/ocaml
cd compiler
dune exec test/ssa_integrity.exe
```

The first command runs all four files in the Python VM. The second includes `distinct` in the resource VM
([case](../../../ftq_vm/ocaml/test/cases/ssa_integrity.cases)); run `resource_vm.exe` on the other files by
hand.

The third tests the compiler's own check of record writes. When its walk cannot finish, it reports
`INCONCLUSIVE` with the line `WALK ABORTED` and the reason: an unknown gadget, a wrong number of arguments, a
missing size, a negative value or an address that overflows. It checks a program at given parameter values. It
is tested, not proved.

[ProtocolSSA.lean](../../QParamSpecSys/SSA/ProtocolSSA.lean) proves for the Lean protocol checker that every
record of an accepted program is written once, calls and loops included (`materialized_ssa`). It needs a
complete resource certificate of the listing, which the last three files cannot get. No Lean module checks the
files of this folder.
