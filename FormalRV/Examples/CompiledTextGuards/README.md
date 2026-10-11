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
The printed lower claims use mandatory decoder duration. `Resources.lean` proves
both written bounds for every syntactic path at the authored witness `n=2`.
The lower theorem quantifies over independently admitted reorderings and retimings
of each path's complete payloads. These lower bounds are conservative, not tight.

`ParametricResources.lean` extends resource admission and historical SSA to **every
natural loop count and every guard path**, using local contracts instead of enumerating
Boolean assignments. Its bounds are:

| Machine | Peak qubits | Time upper bound | Schedule-independent time lower bound |
|---|---:|---:|---:|
| fast | 1 | `3000 + 800*n ns` | `max(1200, 100*(7+n)) ns` |
| slow | 1 | `7100 + 2400*n ns` | `max(2500, ceil(1000*(7+n)/3)) ns` |

The traffic floor counts two measurement writes, two decoder reads, three initial
selector bits, and one mandatory selector bit per iteration. Conditional frame
traffic is optional and does not inflate this mandatory floor. Every independently
admitted candidate satisfies the same canonical machine checks. The upper bound
uses the concrete emitted schedule; it is not an optimality theorem. The authored
`fast.sysprog` and `slow.sysprog` retain their original numeric `n=2` clauses as regression
fixtures. The additional `fast.symbolic.sysprog` and `slow.symbolic.sysprog` are fresh direct
compiler outputs from the `.symbolic.sysspec` inputs. They contain both all-count formulas
with explicit units. Their VM witnesses can change without editing either resource claim.

`SymbolicSpecification.lean` imports those actual clauses as index expressions and proves
their evaluated upper/lower budgets for every `n`. It reads each machine block from the same
symbolic output, checks its binding to all canonical capacities and timings, and proves that
the instruction body is unchanged from the source-linked quantum/resource family. Every path
has a canonical upper-bound/SSA certificate; lower claims apply to independently admitted
reorderings and retimings. Quantum execution still constructs the actual successful outputs.

`ParametricResourceSpec` reuses the existing natural index language, lexical scope checker,
named-field/unit validation and budget readers. A gadget's resource expressions use its
formal parameters together with file globals. Compiler scheduling and the independent VM
resolve these quantities separately at each call. Scalar expressions support `+`, truncated
`-`, `*`/`·`, `/`, `%`, powers and parentheses; powers associate to the right. Division by zero
and remainder by zero follow the existing natural evaluator. Numeric machine and factory
inputs retain their existing format. Bounds remain authored inputs; automatic inference of
general resource formulas remains open.

`Source.lean` checks every significant input line against the complete QEC AST
and declared code. `Quantum.lean` proves exact execution of the entire guarded
frame suffix for every natural loop count, every scalar environment, and every
input density matrix and record state on either machine. It constructs a single
successful output explicitly. `WholeQuantum.lean` extends this to the complete
program, including both measurements and decoding, still for every natural loop
count. The source measurement reads the declared signed logical row; the physical
measurement uses the independently validated system operand. It constructs all
four unnormalized measurement outputs, including any zero-weight branches.
Syntactic VM paths over-approximate measurement outcomes.

`ResourcePaths.lean` proves that its eight witness paths are exactly the parsed
program's possible syntactic traces, retaining each loop environment and offset.
Each has a canonical lifetime, protocol and machine certificate, declared register
bounds, and historical SSA. `Certificate.end_to_end` joins actual successful
quantum execution to those same resource paths and their upper/lower theorems.
It takes no whole-execution success assumption. `ParametricCertificate.end_to_end`
extends that link to every count: each actual quantum output receives the resource
certificate for its exact history. `ParametricPaths` uses the reusable
`SystemPathPrefix.prepend` rule to keep an arbitrary continuation abstract.
`ParametricState` proves the actual decoded-record and qubit-availability invariant
for one iteration. `ParametricServices` translates one local service proof to each
iteration and composes decoder work, traffic, declarations and SSA facts.
The whole-loop proof reuses these contracts without evaluating every branch choice.

The proof uses `Compile.QecSystemControl.Refines.sound`, which composes local
statement/call contracts through actual QEC and SysProg syntax. Its `guardThen`
rule handles the compiler's flat selector-service prefix and continuation without
assuming the whole caller executes successfully. `QecFrameControl` connects
the existing independently decoded frame receipts to that rule. Local statement
semantics, call binding, and merge-seam context still need proofs for the remaining
R2 branches; this does not assert universal correctness of the OCaml executable.

Negative Lean checks reject a wrong Pauli axis, changed parity grouping, and
an omitted selector syscall. The complete resource checker also rejects a machine
with zero decoders or classical bandwidth below the overlapping-selector demand.
The Python guard-path analysis (`python -m ftq_vm.guard_paths`) admits the listings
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
are not an exhaustive runtime-path audit. The Lean theorem covers all paths.
The compiler retains its existing concrete schedule for runtime guards; no
scheduling optimality claim is made.

The independent import checks the saved large resource component and guarded
resource family.

The readout adapter reuses the existing strict physical reader and restricts its
accepted wire to the actual block width; it does not add undeclared qubits to a
one-qubit program. `QecControlEffects.run_agree` lets local source interpreters grow
without reproving earlier loops or requiring agreement on unrelated instructions.
Bandwidth uses the current conservative integral reservation convention; exact
fractional bandwidth and continuous idle-protection policy remain separate issues.

## Check this example

The local [Resources.lean](Resources.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.CompiledTextGuards.Resources
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
