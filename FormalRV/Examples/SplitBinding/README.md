# Source-bound split and decoder-sensitive schedules

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These three files are actual `Rules2.compile` outputs of the same complete canonical
ZZ-code measurement protocol. Each has explicit machine, gadget, and program contracts.
The program budget is the independently authored 5 qubits / 30,000 ns obligation.

## Source defect and admission rule

The old `Split _site` branch discarded the explicit merge name and returned operands.
A split naming `Other` consumed the carrier belonging to `Seam`. Its physical resource
trace alone could not reveal the wrong source object. The reproduction is recorded in
`compiler/_scratch/resource-review/split-binding-baseline.log`.

`qec_split_binding.ml` now checks the source name and exact operand list against the
active merge before closing it. Factor family, block, logical index, Pauli axis, list
multiplicity, and allocation origin all remain significant. This is the same exact
return contract already required by `TranslationValidation.Protocol.Valid`; it does
not attempt arithmetic-alias or Pauli-product equivalence at the ownership boundary.
The implicit split used by the standalone circuit API still requires a live carrier.

[QecSplitBinding.lean](../../Compile/Admission/QecSplitBinding.lean) proves this named-site predicate and source-grounding
agreement for every environment. Its opaque binding rule consumes the binding once.
Conditional joins retain a binding only when the whole contract, including its physical
payload, agrees on both paths. The many-path theorems construct the same result for an
arbitrary number of unchanged local summaries. The canonical protocol checker supplies
the existing source premises; callers do not reprove them. These are reusable local
rules, not a claim that every compiler context transition already instantiates them.

## Three machines and manual timing

| Case | Preparation latency | Decoder latency | Decoders | Scheduled finish | Peak qubits |
|---|---:|---:|---:|---:|---:|
| split1000 | 1,000 ns | 2,000 ns | 1 | 7,700 ns | 5 |
| split2000 | 2,000 ns | 5,000 ns | 2 | 12,700 ns | 5 |
| split_serial_decoder | 2,000 ns | 5,000 ns | 1 | 14,300 ns | 5 |

All other machine fields agree. The last two cases isolate decoder count.

At time zero the carrier and two check qubits are prepared together, alongside the two
data qubits: peak 5. With preparation latency R, the first H runs at R, the next at
R+100, and the first route at R+200. The next check's H overlaps that route. The first
controlled ladder ends at R+1,100; the second route occupies R+1,100 to R+1,600 and its
CNOT ends at R+1,800. The final two measurements run together until R+2,300, consuming
4 bits/us. Explicit releases follow at R+2,300.

The parent extraction call starts at R+2,300 and lasts R+1,400, ending at 2R+3,700.
The outcome decoder starts at R+2,300. The syndrome decoder is ready at 2R+3,700.
With two decoder slots it starts immediately. With one slot it starts at the maximum
of that readiness time and the outcome decoder's completion. Adding its decoder latency
gives 7,700 / 12,700 / 14,300 ns. The last case must wait 1,600 ns for the occupied slot.

The compiler has moved the destructive split before the parent extraction and decoders;
it does not wait unnecessarily for unrelated classical work. The independent quantum
audit tests that actual chronological order, including interleaved check preparation.
A complete kernel proof of this instruction reordering is still a separate obligation.

## Lean evidence and lower bounds

The three Lean files check exact source text, the complete eight-instruction source
protocol, matching split binding, the actual measured/released carrier, fresh split
records, allocation/record SSA, parameter closure, all machine service axes at every
instant, and the authored resource specification. Their resource certificates are for
the full scheduled program, not only its surfaceRound call.

`every_schedule_lower_bounds` reuses `ProgramResourceBounds.every_schedule_work_floor`.
The two required decoder operations contribute 4,000 or 10,000 decoder-ns. Independently
admitted reorderings/retimings of those instructions therefore need at least 4,000 ns,
5,000 ns, or 10,000 ns respectively, and at least two data qubits. A valid original
schedule supplies a non-vacuous witness. These floors do not assume the compiler's
start times and are not claimed to be tight. They concern the fixed compiled SysProg
instructions; they are not a universal lower bound over alternative QEC implementations.

## Independent tests

`VM_AUDIT.json` records hashes, all resource/service observations, and a quantum comparison
using `( |00>|0_ref> + |11>|1_ref> ) / sqrt(2)`. The ideal simulator executes the actual
scheduled gates, measurement branches and partial traces at explicit releases. The
retained XOR outcome implements logical Z measurement on that encoded entangled input.
This floating-point audit is independent evidence, never a Lean premise or a fault model.

Controls reject too few decoders, insufficient qubits, routing bandwidth, or classical
bandwidth. A CZ-to-CNOT mutation still passes resource admission but fails the quantum
audit by creating a nonzero code syndrome. Compiler tests reject wrong names, altered
factor fields, missing/duplicate yields, missing bindings, and repeated split. Generic
Lean controls also reject a changed physical payload behind an unchanged source name.

Reproduce from the repository root, with the OCaml toolchain on PATH:

```text
cd compiler
dune exec --build-dir _build_system_contracts test/split_binding.exe -- ../FormalRV/Examples/SplitBinding
cd ..
lake build FormalRV.Examples.SplitBinding.Controls FormalRV.Examples.SplitBinding.split2000 FormalRV.Examples.SplitBinding.split_serial_decoder
python -m unittest ftq_vm.test_split_binding
python scripts/vm_audits/audit_split_binding.py FormalRV/Examples/SplitBinding/VM_AUDIT.json
```

Universal R2 branch/context induction, general call/loop integration, and full scheduled
quantum interleaving remain open. Source-binding and resource proofs here do not replace
those obligations.

Validation: the final targeted integration build passes 3,820 jobs, including the preceding
encoded-ancilla extraction proofs. The full OCaml suite and all 274 independent VM tests
pass. The new Lean declarations contain no proof escapes and all explicit proof gates pass
with standard Lean axioms. Logs are under `compiler/_scratch/resource-review/split-binding-*`.

The subsequent [channel proof increment](CHANNEL_PROOFS.md) proves the actual seven-operation
seam-check interleaving for every retained syndrome branch, adds generic reset/release
composition rules, and audits the slice under all three machine profiles. It has 34 new
kernel proof gates and brings the independent VM suite to 279 tests. The linked document
states the remaining whole-trace and universal compiler obligations explicitly.

## Check this example

The local [Controls.lean](Controls.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.SplitBinding.Controls
python -m unittest ftq_vm.test_split_binding
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
