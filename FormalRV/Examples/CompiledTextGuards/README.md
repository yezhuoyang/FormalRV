# Direct QEC text compilation with guarded frames

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`tiny.qec` is compiled directly by `qec_sys`, with `fast.machine` / `slow.machine`
and the corresponding `.sysspec` as required inputs. The outputs retain nested
loop/guard structure, overlapping parity groups, and a conditional frame.

| Machine | Measurement | Decoder | Frame/selector | Classical bandwidth | Written time bounds |
|---|---:|---:|---:|---:|---:|
| fast | 500 ns | 1200 ns | 400 ns | 10 bits/us | 1200–4600 ns |
| slow | 1100 ns | 2500 ns | 1200 ns | 3 bits/us | 2500–11900 ns |

Both use one data qubit. For witness `n=2`, the concrete maximum is two
measurements, one decoder, two frame/selector intervals for the first guard,
and two frame/selector intervals per loop iteration:
`2*measurement + decoder + (2+2*n)*frame`. The two overlapping initial selector
transfers run together and require 8 bits/us on the fast machine and 3 bits/us
on the slow one. Each requested parity retains its separate XOR group.
The printed lower claims use mandatory decoder duration.
These lower bounds are conservative, not tight.

The authored
`fast.sysprog` and `slow.sysprog` retain their original numeric `n=2` clauses as regression
fixtures. The additional `fast.symbolic.sysprog` and `slow.symbolic.sysprog` are fresh direct
compiler outputs from the `.symbolic.sysspec` inputs. They contain both all-count formulas
with explicit units. Their VM witnesses can change without editing either resource claim.

`ParametricResourceSpec` reuses the existing natural index language, lexical scope checker,
named-field/unit validation and budget readers. A gadget's resource expressions use its
formal parameters together with file globals. Compiler scheduling and the independent VM
resolve these quantities separately at each call. Scalar expressions support `+`, truncated
`-`, `*`/`·`, `/`, `%`, powers and parentheses; powers associate to the right. Division by zero
and remainder by zero follow the existing natural evaluator. Numeric machine and factory
inputs retain their existing format. Bounds remain authored inputs; automatic inference of
general resource formulas remains open.

The complete resource checker rejects a machine
with zero decoders or classical bandwidth below the overlapping-selector demand.
The Python guard-path analysis (`python3 -m ftq_vm.guard_paths`) admits the listings
of both machines for loop counts 0–3 on every corresponding syntactic path. The
resource VM refuses these listings as printed (`DUPLICATE_OPERAND`): the selector
groups `c[0:1]` and `c[1]` of the first guard overlap, which the Python analysis
counts as separate traffic (section 8 of
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`). The cases of
`ftq_vm/ocaml/test/cases/compiled_text_guards.cases` hold that refusal for the
four loop counts on both machines and for the controls on aggregate classical
bandwidth, decoder count/latency, guard latency, and omitted decoding, none of
which reaches its own rule in the resource VM.
`ftq_vm/test_compiled_text_guard_repetition.py` adds 32 sampled paths on both machines,
with counts 0, 8, 31, 257, 1024 and 50000. Each 50000-iteration all-taken path executes
100006 physical instructions. Larger-path tests compare exact completion, peak qubits,
instruction count and mandatory traffic/decoder floors with manual formulas; they
are not an exhaustive runtime-path audit.
The compiler retains its existing concrete schedule for runtime guards; no
scheduling optimality claim is made.

Bandwidth uses the current conservative integral reservation convention; exact
fractional bandwidth and continuous idle-protection policy remain separate issues.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
