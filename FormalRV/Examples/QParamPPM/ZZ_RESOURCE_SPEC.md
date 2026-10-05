# A compiled program with proved system resource bounds

`ZZResourceCertificate.lean` reads `ZZmerge.sysprog` and proves its whole-program
resource contract. The source measures logical `Z[0] Z[1]` on two Surface-d3 blocks,
then applies the recorded conditional logical X frame on block 1. The declared
witness is `a=0, b=1`; this is a nonempty, 411-operation materialized execution.

| Resource conclusion | Kernel-checked result |
| --- | --- |
| Current schedule's physical qubit peak | 26 total |
| Current schedule's completion | 125950 ns = 125.95 us |
| Storage retained on return | 18 data qubits; no temporary ancillas |
| Authored program budget | 9739 total qubits, 1000000000 ns; satisfied |
| Every admitted schedule's qubit lower bound | 18 total |
| Every admitted retiming's runtime lower bound | 13875 ns = 13.875 us |

The lower bounds are not asserted to be optimal. Retiming may reorder operations
and change starts, but must preserve every other instruction field and operation
multiplicity, and must independently satisfy the strict resource certificate. The
runtime bound follows from the same routing reservations used for admission:
222 routed-qubit transfers with a capacity of 16 qubits/us. It is not obtained by
observing the emitter's chosen completion time.

`ZZPoolCertificate.lean` additionally instantiates the existing persistent-placement
theorem: the current allocation/release order can use 26 homogeneous physical
slots, and cannot use 25. Retained qubits keep their slots. This fixed-order
minimality is distinct from the 18-qubit lower bound across different schedules;
it does not assert geometrical packing or prove a routing implementation.

## The machine being proved against

The `.machine` input and the printed machine declare 9739 qubits, one factory,
one parallel gate, five decoders, 128 bits/us classical bandwidth, and 16 qubits/us
routing bandwidth. Holds are 25 ns for one-qubit gates, 50 ns for two-qubit gates,
550 ns for measurement, 250 ns for reset, 1000 ns for routing, 10000 ns for decode,
135000 ns for magic-state delivery, and 25 ns for frame updates. The cycle metadata
is 1000 ns; explicit instruction times already use ns and are not rescaled.

The original 64 bits/us assumption fails: the final two-bit feedback read during
a 25 ns frame operation requires 80 bits/us under the reservation model. The
example now explicitly assumes 128 bits/us. This is a provisional engineering
choice, not a literature value. The proof rejects 64 bits/us. No magic request
runs in this program; factory preparation/fidelity is not certified by this example.

## What was repaired

R2 previously started distinct parent-code extractions concurrently, solely
because their sites were disjoint. This violated the one-gate machine capacity.
It now places each distinct parent after its predecessor and delays decoding until
all parents finish. Symbolic aliases share the existing distinct-parent prefix
calculation. OCaml controls cover distinct and aliased parents and reject a
return to the previous chronology inversion.

The shared machine binding also accepts positive explicit cycle metadata other
than 1 ns, while rejecting a conflicting printed `cycle_ns`. Instruction holds
remain bound to the machine's nanosecond fields.

## One proof path

1. QParamSys reads the actual file and checks its round trip.
2. `Materialize.materialize_sound` accounts for every call and loop iteration.
3. `VerifiedResources` checks supported primitives, ownership, allocation/release,
   routing, decoding, factory reservations, declared registers, and every capacity.
4. `ProgramResourceBounds.Certificate` binds that execution to the authored machine
   and program budget. Its general theorems supply the upper bounds and all-time
   service limits. The service-area lower bound reuses `BoundsProofs.sum_indicator`.

`ResourceReflection` only caches data to avoid repeating large reductions. Both
the cached trace's materialization equation and the cached ledger's execution
equation are proved in the kernel. Erased trace and falsified peak controls fail.
Other controls reject missing decoding, missing releases, and mismatched cycles.
There are no added axioms, `sorry` proofs, or `native_decide` proofs.

Run from the repository root with the OCaml and Lean toolchains available:

```powershell
python scripts/artifact_checks/check_zz_system_compilation.py --compiler compiler/_build_machine_specs/default/bin/main.exe
./scripts/drivers/CheckZZSystemSpec.ps1
```

The first command compares both checked-in artifacts with fresh machine-dependent
R1/R2 output in a temporary directory. It is a reproducibility check, not a Lean
proof of the OCaml implementation. The second freshly reads and proves the system
artifact; it cannot reuse a stale theorem about a previously loaded file.

This proves resources and protocols of the implementation. A universal QEC-to-system
quantum correctness theorem, physical fault-tolerance assumptions, and complete
DJ/Shor resource certificates remain separate work. The other generated examples
must be regenerated and admitted before making the same claim about them, especially
those retaining opaque idle-extraction or rotation operations.
