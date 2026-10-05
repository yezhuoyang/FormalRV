# Compiled system resource proof corpus

These certificates read the actual `.sysprog` examples, including their machine, factory and
program specifications. Each source `.qppm` carries the same explicit witness as its generated
`.qec` and `.sysprog`. Source bodies are unchanged; fresh machine-dependent lowering reproduces
both generated artifacts. The five Pauli sources are also used by the upstream quantum examples,
but the proofs here concern the QEC/System resource boundary.

| Example | Printed witness | Operations | Peak physical qubits | Completion (ns) | Retiming floors: qubits, ns |
| --- | --- | ---: | ---: | ---: | ---: |
| Pauli/Pauli | n=4 | 1 | 36 | 25 | 36, 25 |
| PauliSeq/PauliSeq | n=4 | 2 | 36 | 50 | 36, 25 |
| PauliLoop/PauliLoop | n=4 | 4 | 36 | 100 | 36, 25 |
| PauliCond/PauliCond | n=4, cst=5 | 2 | 36 | 75 | 36, 25 |
| PauliCall/PauliCall | n=4, cst=5 | 2 | 36 | 75 | 36, 25 |
| QParamPPM/DJ (readout) | n=1, rec=0 | 222 | 17 | 78400 | 9, 7313 |
| QParamPPM/LoopMerge | n=1, base=0 | 411 | 26 | 125950 | 18, 13875 |
| QParamPPM/GadgetLoop | n=1, base=0 | 411 | 26 | 125950 | 18, 13875 |
| QParamPPM/ZZmerge (previous certificate) | a=0, b=1 | 411 | 26 | 125950 | 18, 13875 |

`QParamPPM/DJ` is a measurement/readout example, not the complete Deutsch–Jozsa algorithm
under `Examples/DJ`. The two merge examples retain their loops and calls in the file; the
certified witness executes one outer iteration. `PauliLoop` executes four iterations and the
conditional examples exercise both branch values. No result here quantifies over all source
parameter values. Retiming preserves the instruction multiset and all fields except start times,
and each candidate must independently pass strict admission. The lower bounds need not be tight.

Every example proves its existing authored program target: 9739 total qubits and 1000000000 ns.
The attained values above are separate conclusions, not replacement specifications. All temporary
qubits are explicitly released; only the declared data register remains live on return. The
general certificate supplies every-prefix qubit bounds and all-time service bounds.

## Machine assumptions

The selected files declare a provisional test machine with 9739 qubits, one factory, one gate,
five decoders and 16 qubits/us routing bandwidth. Holds in ns are: gate1q 25, gate2q 50,
measurement 550, reset/allocation 250, route 1000, decoder 10000, magic request 135000 and frame
update 25. Timestamps use ns directly. QEC cycle duration is derived from schedules and primitive
constraints; it is not a machine input.

The Pauli examples retain 64 bits/us classical bandwidth. The measurement examples explicitly
assume 128 bits/us because their two-bit frame read in 25 ns requires 80 bits/us. These are
engineering assumptions, not values inferred from a paper. No magic request executes in this
corpus; factory allocation/release and service tests remain in the FTQVM and CompilerExport
examples. Their implementation/fidelity assumptions are not discharged by an unused contract.

## One proof producer and one resource semantics

`QParamSpecSys/ResourceCertificateCommand.lean` provides:

```lean
namespace MyInstance
sys_certify_resources from "FormalRV/Examples/MyInstance.sysprog"
end MyInstance
```

The command requires a fresh namespace and emits `program`, parsed contract fields, `timing`,
`supply`, `factories`, `budget`, `totals`, `ops`, `ledger`, their exact evaluation equations,
`region`, `execution`, and `certificate`. It fills the existing VerifiedResources,
StructuredResources and ProgramResourceBounds records; it does not introduce another interpreter.
Every equation and admission condition is checked by Lean's kernel. Reflected data are ordinary
definitions, not trusted proofs. The final proof gate rejects disallowed axioms.

The general `every_schedule_operation_floor` theorem complements the service-work bound:
even a frame instruction with zero shared-service weight takes its declared duration. It avoids
inventing a gate or bandwidth charge merely to obtain a nonzero lower bound.

## Bugs exposed by admission

R2 previously emitted an idle extraction and decoder when a symbolic patch count evaluated to
zero. Its inclusive record band could then name a phantom bit. The compiler now emits a static
0/1 loop around that pair and charges its time only when patches exist. Controls cover zero,
one and two idle patches. Positive opaque idle extraction is still unsupported by strict
resource admission; `AdmissionControls.positive_idle_instance_refused` checks the actual
GadgetLoop file at n=2. No idle work is silently discarded to certify that larger instance.

The idle pass also used to subtract the syntactic operand count when two operands aliased the
same block. It now shares extraction's distinct-parent count. A regression checks that measuring
Z[0] Z[0] on a two-block input retains maintenance for the other block, while Z[0] Z[1] excludes
exactly the two explicitly maintained blocks.

The protocol previously let raw `c[...]` measurements control a frame without decoding. Removing
only the readout's classical merge decoder changed 222 operations to 221 and still passed
admission. `Protocol.frameReady` now requires completed decoding in either classical register;
the repaired example proves `missing_classical_decode_refused`. Caller-supplied classical inputs
are explicitly assumed ready at time zero; whole-program certificates have no such inputs.
Other raw classical consumers and unused raw measurement outputs retain their existing policy.

`AdmissionControls` also rejects missing/undeclared witness parameters and an undersized qubit
pool. It checks the named `loadConst` budget for the actual PauliCall instance. Program admission
does not automatically prove every separately authored gadget budget or arbitrary caller frame.

## Reproduce and continue

`ReadoutSemanticBoundary.lean` additionally connects the actual QPPM source, QEC Surface code,
decoder selection and physical frame support to the same 222-operation `Readout.ops` trace.
Its complete partition retains 220 operations before the frame, the frame, and the final release
of six merge-check ancillas. Four kernel controls refuse an erased frame, a wrong Pauli word,
a wrong outcome pair and the omitted classical decoder.

`source_linked_resource_conclusion` joins the existing source/instruction acceptance predicate
with the authored machine, the 17-qubit and 78400-ns bounds, and all modeled service capacities.
The QEC surface association is kernel checked against the actual file; QPPM uses the existing
source-reader elaboration boundary. This is the concrete single loop-body instance at n=1,
rec=0, i=0. The remaining semantic obligation is to instantiate the existing full quantum
instrument theorems and compose the frame and release with the source record observation.
The instruction boundary alone does not establish that full channel equality.

From the repository root with OCaml and Lean available:

```powershell
python scripts/artifact_checks/check_system_corpus_compilation.py --compiler compiler/_build_machine_specs/default/bin/main.exe
./scripts/drivers/CheckSystemCorpus.ps1
./scripts/drivers/CheckZZSystemSpec.ps1
```

The first command recompiles all nine QEC/System pairs in a temporary directory. The Lean runners
force a fresh read of external artifact bytes, which ordinary Lake module caching does not track.
Successful reproducibility is an executable check of the OCaml implementation, not a universal
Lean theorem about it. Current validation logs and input hashes are recorded in
`compiler/_scratch/resource-review/SYSTEM_CORPUS_VALIDATION.json` (historical corpus increment).
The subsequent primitive-machine migration is recorded in
`compiler/_scratch/resource-review/MACHINE_PRIMITIVES_VALIDATION.json`.

See [the proof-agent handoff](PROOF_AGENT_HANDOFF.md) for the next semantic obligation and its
existing bridge APIs. Full algorithm preservation, decoding correctness, physical code distance,
continuous fault-tolerant memory maintenance and factory fidelity remain separate obligations.
