# Extraction target resolution

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These are actual `Rules2.compile` outputs from `compiler/test/extraction_targets.ml`.
The source declares zero data qubits, allocates one two-qubit encoded ancilla block,
extracts its YY stabilizer, and decodes the resulting syndrome. Each output embeds its
machine, both generated gadget contracts, and program contract. The adjacent `.machine`
and `.sysspec` are the compiler inputs and are checked against the output by Lean.

## Bug and repair

An extraction with no cached parent metadata previously inherited the last open seam,
or defaulted to consecutive **data** blocks. It ignored the explicit target register.
The reproduced old output accessed `data[0]` despite a declared data width of zero.
It also maintained the encoded ancilla separately, charging a second extraction.

`Qec_extraction_targets.resolve` now selects explicit parents when present; otherwise it
selects the addressed data/encoded-ancilla register or requires an exact active merge name.
Direct block counts must be positive. `Rules2` uses the selected targets for both circuit
lowering and idle exclusion, resolving each encoded block through its allocation map.
Guard joins discard target/name metadata when they cannot retain a live seam.

[ExtractionTargets.lean](../../Compile/Extraction/ExtractionTargets.lean) proves the exhaustive successful resolution cases,
refusal of mismatched merge names and zero counts, source address preservation,
consecutive slot alignment, and distinct direct addresses for every index environment.
These are theorems about the Lean selection rule. Regression tests exercise its OCaml
counterpart; there is no claimed theorem about execution of arbitrary OCaml code.

## Hand calculation and resource proofs

| Quantity | ancilla1000 | ancilla2000 |
|---|---:|---:|
| Ancilla preparation latency | 1,000 ns | 2,000 ns |
| Ancilla bandwidth | 2 qubits/us | 1 qubit/us |
| Decoder latency | 2,000 ns | 4,000 ns |
| One extraction gadget | 2,500 ns | 3,500 ns |
| Complete scheduled runtime | 5,500 ns | 9,500 ns |
| Peak allocated qubits | 3 | 3 |

The program prepares two parent qubits, then runs one gadget. The gadget prepares one
scratch qubit, applies H (100 ns), routes three qubits (500 ns), applies two CY gates
(200 ns each), measures (500 ns), and releases its scratch qubit. The caller releases
the two parent qubits after their final use and decodes one syndrome. Therefore runtime
is `2 * reset + 1,500 + decoder` ns. Parent preparation saturates ancilla bandwidth in
both machines. Routing saturates 6 qubits/us. Three qubits overlap during extraction.
These are verified observations of concrete schedules and upper bounds; no new
schedule-independent optimality/lower-bound theorem is asserted here.

Both Lean resource certificates prove allocation/record SSA, parameter closure, machine
and specification agreement, and **every service axis at every scheduled time**. Factory
and frame services have zero demand in these examples; magic-specific tests elsewhere
exercise their positive demand. `Quantum.lean` also binds the actual check records and
decoder to the source, proves extraction completes before decoding, and checks release.

## Quantum scope and source association

`Source.lean` exports the exact OCaml input AST as data. In particular `eparents = none`
is retained; surface QEC syntax does not print that cache field. The two resource files
prove the significant source text equals the rendering of this AST. They do not claim
that the separate Lean surface reader reconstructs the same hidden metadata. Direct
multi-block AST tests are not presented as surface-syntax round trips.

`Quantum.lean` recognizes the actual physical instructions and checks a disjoint key
layout with targets `ancilla[0:1]` and scratch `ancilla[2]`. It reuses
`SystemCheckAddressing.primitive_branch` and `SystemSurgeryQuantum` to prove the source
YY projector instrument for both outcomes and arbitrary input density matrices. The
second machine has the identical decoded quantum check. The unused surgery-coordinate
placeholder in that shared interface allocates nothing. This is a local extraction
theorem; it does not assert encoded-state preparation or noisy decoder correctness.

## Independent audit and regression controls

`VM_AUDIT.json` records artifact hashes, complete VM admission, and service peaks.
`ftq_vm/test_extraction_targets.py` checks both resource results, 13 negative mutations
covering every active machine parameter and wrong-register lowering, and the actual
YY projector on all four basis vectors plus a complex superposition. A wrong-Pauli
control demonstrates why resource admission alone cannot establish quantum correctness.
Floating-point simulation is only an independent regression oracle, never a Lean premise.

The OCaml regression additionally checks explicit-parent precedence, symbolic direct
addresses, zero-count and unmatched-merge rejection, unallocated targets, independent
nonconsecutive physical mappings, and guard metadata coherence.

Reproduce from the repository root (with the OCaml toolchain on PATH):

```text
cd compiler
dune exec --build-dir _build_system_contracts test/extraction_targets.exe -- ../FormalRV/Examples/ExtractionTargets
cd ..
lake build FormalRV.Examples.ExtractionTargets.Quantum
python -m unittest ftq_vm.test_extraction_targets
python scripts/vm_audits/audit_extraction_targets.py FormalRV/Examples/ExtractionTargets/VM_AUDIT.json
```

The remaining universal compiler boundary is induction over all R2 lowering branches
and scoped context transitions, including source-linked quantum/SSA preservation and
compositional loop/call integration. These examples close the reproduced extraction
selection defect and its local proof obligations, not that entire boundary.

## Check this example

Run the [VM regression](../../../ftq_vm/test_extraction_targets.py) from the repository root:

```sh
python -m unittest ftq_vm.test_extraction_targets
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
