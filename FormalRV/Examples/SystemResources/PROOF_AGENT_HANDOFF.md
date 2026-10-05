# System resource and quantum proof handoff

## Ancilla bandwidth addition

Production machine blocks now require `ancilla_bandwidth` in `qubits/us` (examples explicitly
assume 64). `MachineContract.Supply` has a seventh field, `ancillaQubitsPerUs`, and `Axis.ancilla`
uses the same rounded interval reservation and all-times capacity theorem as the other rates.
`requestAncilla` charges its count over `reset_ns`; `requestMagic` charges newly acquired
workspace over its production interval. Releases retain their existing zero-duration semantics.
See `QParamSpecSys/AncillaBandwidth.lean` for interval and preparation-volume bounds and
`AncillaBandwidthTests.lean` for non-vacuous overload, overlap, release/reuse, and workspace tests.
Do not confuse the new machine assumption with a measured hardware figure or a factory's
internal repeated-preparation proof. No other new machine parameter was added in this increment.

## Latest machine-input correction

`cycle_ns` and `factory_tiles` are now forbidden by the OCaml/Lean machine grammar and strict
machine binding. QEC cycle duration must be derived; no independent cycle header is emitted.
Factory workspace is a physical-qubit requirement in a separate `spec factory` input contract;
R2 requires it for magic requests and preserves explicit workspace allocation/release.
All nine resource instances, the readout boundary, DJ and FTQVM compatibility checks pass again.
The LP2 Shor factory declaration was corrected to its emitted 6-qubit output and 546 workspace.

Validation and exact scope: `compiler/_scratch/resource-review/MACHINE_PRIMITIVES_VALIDATION.json`.
Nineteen listings were regenerated; the remaining two Lookup and three Shor listings received
metadata-only changes with executable lines preserved. Lookup currently refuses the nonlinear
`unaryQROMSegCoh` recursive span. The large Shor regeneration attempt was stopped before correcting
its pending LP2 configuration; no full regeneration or resource proof is claimed for those cases.
Positive idle-maintenance admission and a complete derived-cycle scheduling theorem remain open.

This handoff records a read-only review on 2026-09-07. The working tree is shared and dirty;
coordinate file ownership before editing. The resource agent is freshly validating the corpus and
the protocol repair described below. Use its final validation report, not this document, to decide
which commands completed successfully.

## Follow-up proof implementation

The agent was subsequently assigned a bounded implementation in `ReadoutSemanticBoundary.lean`.
The first file gate kernel-accepted the complete `SystemConsumer` source/physical-instruction
boundary, raw QEC surface association, source and QEC loop shapes, matching parameters and code,
decoded output selection, actual physical frame support, and four mutation refusals. A proposed
empty post-frame suffix correctly failed: the real compiler releases its six merge-check ancillas
**after** the frame. The corrected complete partition retains 220 pre-frame operations, one frame,
and that final release of ancilla identities 1 through 6. No recognizer was weakened.

The final gate, including `source_linked_resource_conclusion`, **passed with exit code 0 and
16 clean proof gates**, with no reported errors. It wrote
`.lake/build/lib/lean/FormalRV/Examples/SystemResources/ReadoutSemanticBoundary.olean` and logs to
`compiler/_scratch/resource-review/readout-semantic-boundary-final.log`. The run took approximately
289.8 seconds wall time (2026-09-07 18:41:13 to 18:46:03 local time). A working-set observation during
the run was 31.6 GiB; avoid duplicate LSP/file-gate elaborations of this example. The expensive
finite predicates are kernel reduced; isolate and reuse their intermediate proofs before scaling
this approach to substantially larger examples. No further rerun is needed unless inputs change.

That joined theorem binds exactly `Readout.ops` to the source/physical-instruction checker,
the authored machine, the concrete **17-qubit / 78400-ns** bound, and every modeled service at
every instant. It reuses `Readout.certificate.machine`, `Readout.actual`, and
`Readout.all_services_fit`; there is no additional resource interpreter.

`SystemConsumer.inputsDecoded` now calls the canonical `Protocol.frameReady` predicate. Its
signature and docstring were preserved; the rebuilt `SystemConsumer` gates passed. This removes
the duplicate decoder-readiness implementation between the resource and consumer validators.

The actual QPPM source is read by the existing `qppm_file_def` elaboration boundary. The actual
QEC text is read by `ArtifactRead.target` and cached as ordinary AST data. The independent
`ArtifactSurface.checkTarget_sound` association is kernel checked against all significant raw
QEC lines, including code declarations, parameters, instruction bodies and resource statements.
Local `ToExpr` instances only support caching; extract that reusable reflection mechanism into
an existing canonical reflection module when a second example needs it. Do not create a second
QEC reader. The source reader remains a trusted elaboration boundary and the result is explicitly
the sole loop-body instance at `n=1, rec=0, i=0`; no general loop or compiler theorem is inferred.

The remaining quantum step is now narrower: instantiate the existing full check/run instrument
theorems on this checked physical spine, including the actual frame and trailing ancilla release,
and relate that composed ideal channel to the source record observation. The boundary theorem
does not itself give an independent full hardware denotation, code distance, noisy decoding,
or fault-tolerance theorem.

## What the current certificates mean

The eight modules here certify five Pauli programs and the explicit Readout, LoopMerge and
GadgetLoop instances. `Readout` refers to `QParamPPM/DJ.sysprog`, the readout-and-correction
example, not the complete Deutsch-Jozsa algorithm under `Examples/DJ`. The printed witnesses are
part of the claim. `n=1` loop instances do not prove arbitrary loop counts.

The canonical chain is:

1. `QParamSys` parses the actual system file and its machine/specification declarations.
2. `Materialize.materialize` expands all executed finite loops and calls at the printed witness.
3. `ResourceReflection` caches data; kernel-checked materialization and lifetime equations bind
   those data back to the computation. The cache is not an axiom or a proof oracle.
4. `VerifiedResources.Certificate` checks the same instruction list for supported primitives,
   factory contracts, lifetimes, releases, protocol readiness and all service capacities.
5. `StructuredResources.FileCertificate` binds the witness, totals, timing header, register bounds
   and materialized trace. `region_ops` proves the two exposed trace fields agree.
6. `ProgramResourceBounds.Certificate` binds the parsed machine, factory contracts and program
   budget to that execution. `upper_bounds` and `all_machine_services` are the shared conclusions.

`ResourceCertificateCommand.sys_certify_resources` constructs these existing records. It supplies
neither missing witness parameters nor substitute budgets. In the reviewed corpus every example
also proves a nonempty exact operation count, actual completion, remaining data ownership and a
`lower_bound_witness` using its admitted emitted trace. No vacuity or trace mismatch was found in
that construction.

Retiming lower bounds quantify over independently resource-admitted candidates whose instructions
form the same multiset after erasing only start times. They are necessary resource bounds, not a
claim that arbitrary permutations preserve the algorithm. They preserve durations, operands,
records and instruction multiplicities. Data-storage bounds and service-area/individual-operation
bounds are not generally optimal.

Unfolding a called gadget includes every operation's cost in the program bound. It does **not**
prove each separately authored gadget budget. Those remain separate obligations. Likewise,
factory implementation reservations, ideal physical service behavior, decoder correctness and
fault suppression are assumptions until separately discharged. The test-machine timings and
bandwidths must not be presented as literature-backed RSA architecture estimates.

## Concrete decoding hole found and reported

Before the current repair, `Protocol.controlReady` allowed any raw-ready `.c` record to control a
frame, even if the record came from a fault-tolerant merge-check measurement. In the actual
`QParamPPM/DJ.sysprog` at `n=1, rec=0`, the decoder starting at **67825 ns** reads **c[0..5]**.
The final frame at **78375 ns** reads **c[4..5]**. Deleting only that decoder changed the actual
materialized trace from **222 to 221 operations**, yet both the full strict region admission and
the protocol check returned true. This was reproduced with `lean_run_code`; no artifact was edited.

The distinguishing mutation was:

```lean
def mutated := ops.filter fun op => !(match op.kind with
  | .decodeSyndrome _ => op.reads.any (fun b => b.reg == .c)
  | _ => false)

#eval (VerifiedResources.certify timing file.env supply factories 9
  (Materialize.asProgram mutated)).isSome
```

The original setup imported `ResourceCertificateCommand`, parsed the actual system file with
`sys_def`, read its machine/spec fields with `sys_contract_fields`, and obtained `ops` from
`Materialize.materialize 4096 file.witness file.gadgets file.body`. The result was `true` before
the repair. This did not establish a source-equivalence claim for the mutation; it showed exactly
that the resource/protocol admission failed to require a source-essential decoder.

The resource agent has now implemented `Protocol.frameReady` and a frame-specific branch of
`recordsOK`: frame inputs in either classical register require decoder completion. Explicit
caller-supplied inputs start with readiness at time zero. Complete program certificates still
start with no external classical inputs. The stronger `frame_inputs_are_decoded` theorem supports
the old syndrome-specific theorem without changing its public signature. The agent is rebuilding
and checking absent/early/completed decoding and explicit-input controls.

Remaining scope: other raw `.c` consumers retain their old policy; unused raw measurement outputs
need not decode. The resource checker alone does not prove the right decoder rounds, the complete
required check band, corrected record values, or that every source-required decode was preserved.
`Compile/SystemSurgery.matchesSource` independently checks exact parent and merge decoder bands
and round counts for its recognized surgery shape. Reuse that provenance check instead of
inventing another syndrome ledger or requiring a decoder on every ordinary output measurement.

## Smallest useful next quantum obligation

Start with **Readout at n=1, rec=0**, already resource-admitted on one Surface [[9,1,3]] block.
It has one logical Z measurement followed by an X frame controlled by its actual result. This is
smaller than a two-parent ZZ merge and directly tests the public-result binding absent from the
existing Steane logical-Y fixture.

Existing modules to reuse:

- `Compile/SystemSurgery`: complete token coverage, signed ordered check recognition, exact
  decoder bands, and `SourceMatch` against a source code and protocol.
- `Compile/SystemExtraction.checked_round_measures_code`: actual CSS extraction token spine and
  the existing per-check Heisenberg theorem. This is an observable result, not by itself a channel
  theorem.
- `Compile/SystemCheckPrimitive.gateWord_matrix` and `gateWord_branch`: independent addressed CNOT
  action, including both operands and a retained surgery carrier for parent checks.
- `Compile/SystemCheckPhase.word_branch`: the phase-aware controlled-X/Y/Z primitive bridge for
  the merge checks. Read its physical primitive contract; do not silently expand its mathematical
  rotation dictionary as if the system program had emitted those additional operations.
- `Compile/SystemSurgeryRun.run_eq_canonical` and
  `QEC/Semantics/CanonicalSurgery.runRepeatedThenParentRounds_eq_source`: compose actual retained
  checks in emitted order and recover the full logical projector instrument under code-state
  stabilization hypotheses.
- `Compile/ValidatedAdaptive`: source measurement-result/conditional-frame binding, existing
  `frameIf` channel and explicit record semantics at the QPPM-to-QEC boundary.
- `Examples/CompilerExport/SurgerySystemCertificate`, `SurgeryRunCertificate`,
  `SurgeryParentPrimitiveCertificate`, and `SurgeryPhasePrimitiveCertificate`: concrete templates.
  They concern a separate Steane logical-Y fixture, not the new Surface resource corpus.

Proposed bounded deliverable:

1. Read/export the **actual** Readout QPPM and QEC ASTs at the declared witness. Reuse existing
   source/target expansion and validation; do not hand-copy the lowering output as a source theorem.
2. Prove an exact decomposition of the existing resource-certified `Readout.ops` into the complete
   surgery trace and its final frame. Every operation must belong to exactly one component. The
   existing surgery recognizer refuses frame instructions; do not filter the frame away and call
   the resulting theorem whole-program correctness.
3. Bind the source Surface code declaration, actual logical-Z support, three merge-check pairs,
   all 24 parent checks, both decoders, split result and all allocation/release operations.
   Expected scalar layout: data base 0, carrier ancilla 0, merge checks starting 1, parent checks
   starting 7, outcome base 0 and syndrome base 0. Check these against the AST before using them.
4. Reuse the check and run theorems to obtain the ideal surgery branch. Then prove the emitted
   frame really reads the final pair c[4], c[5], uses their decoded XOR, and applies the physical
   logical-X support data[0], data[3], data[6] from the same source code.
5. Conclude, for every valid input code state and each public outcome `b`, the actual interpreted
   system branch equals `frameIf Xlogical b (projHalf Zlogical b * rho * projHalf Zlogical b)`,
   with the public result bound to the source output record. Pair that theorem with the existing
   resource certificate: same parsed program, witness, materialized operations and machine.
6. Include counterexamples: wrong final-pair selector, wrong frame support, omitted frame,
   omitted c decoder, swapped CNOT operands, omitted reset/H, and an actual state witnessing that
   the code-state assumptions are satisfiable. Keep branch weight and state disturbance; equality
   of measured observables alone is insufficient.

A Pauli-only source-to-physical-frame support theorem can be an even smaller preliminary task.
It must compare actual source logical factors with all physical frame sites and Pauli annotations;
the one-operation resource proof alone does not check that translation.

After Readout, extend to the two-parent LoopMerge/ZZ case with a proved exact parent schedule,
then GadgetLoop with source/target call-frame agreement, and then instances with multiple loop
trips. Use `QParamSpecSys/Composition` for parametric resource invariants rather than expanding
large programs indefinitely. Runtime guards and magic-state paths need their explicit existing
semantic and factory contracts; do not replace unsupported operations by skips to obtain admission.

A specific next regression is **two sequential ZZ gadget calls with distinct fresh classical
record frames**. Inspect the actual explicit coordinates through `gadget_body_for_export` and
the specialized `surfaceRound` path: the former appears to rebase `CScratch`, whereas the latter
handles `RAnc`/`CSyn` coordinates specially. This is an audit question, not an established bug.
Check source/target call-frame correspondence and physical data, ancilla, syndrome and outcome
identities before generalizing the current one-trip examples. Resource admission alone cannot
prove that a valid physical coordinate is the source's intended logical coordinate.

## Reproduction and acceptance

Run from `C:\Users\yezhu\Documents\FormalRV`:

```powershell
& scripts/drivers/CheckSystemCorpus.ps1
& scripts/drivers/CheckZZSystemSpec.ps1
& scripts/drivers/CheckSystemResources.ps1
```

The corpus script freshly elaborates each file because `sys_def` embeds external file bytes;
an old `.olean` is not evidence that a changed `.sysprog` was checked. The full script also runs
compiler checks. Preserve its explicit machine input and actual source regeneration checks.

For the quantum addition, build the new module's imports, run a fresh `lake env lean` file gate,
and include `#verify_clean` on public conclusions. Accept only the stated ideal-service theorem
with standard Lean axioms, no `sorry`, no added axiom and no assumed whole-program equivalence.
Record source hashes and the exact theorem scope. This gives translation validation of actual
outputs plus quantum/resource composition; it is still not a universal theorem about OCaml R2
or a noisy fault-tolerance guarantee until those further obligations are explicitly discharged.
