# Quantified call contracts and checked small programs

## Borrowed interfaces and machine variation (September 9)

`BorrowedInference` proves an associative region-summary rule exactly equal to the existing
borrowed-input scanner. It includes allocation/workspace identities and released inputs;
it is not a second ownership checker. Summary composition uses resolved identities. Automatic
binding and renaming of arbitrary source scopes remain separate obligations.

`BatchBorrowedFamily` infers no inputs for an empty batch and exactly the data input otherwise.
`BatchStorageFamily` constructs the canonical named lifetime contract for every batch count,
ancilla base, epoch, and admitted machine context. It proves chronological sorting, execution
from inferred inputs, preservation, no returned ancillas, ready outputs, and the authored
space/time budget. The time-budget inequality is explicit and is not an assumed execution fact.

`BatchLocalContract.source_proof` now assembles the existing `CallContractAssembly.LocalProof`
for the actual parsed batch body at every count, ancilla base, and launch epoch, with data input
zero and the original fixture machine. Physical and opaque memory agree on outputs and peak
bounds. Empty calls start with no borrowed data, fixing the mismatch with the earlier body proof
that always retained a caller data qubit. The proof reuses local iteration proofs and does not
execute a whole-loop lifetime or call-memory checker. Its authored budget requires
`count * 1000 <= 1000000000`; resource service admission remains `BatchSourceServices.admitted`.

`MachineBatchFamily` replaces the fixed preparation period with `max(resetNs, gate1qNs)` and
requires preparation bandwidth `ceil(1000/resetNs)` qubits/us for this one-qubit request.
The upper-bound witness is admitted through all six existing service axes. Its lower work
inequality quantifies over independently admitted retimings, not just the emitted schedule.
Three parsed nested examples use periods 400, 900, and 1750 ns and obtain different matching
upper/lower bounds. Details and limits are in `Examples/GadgetServices/MACHINE_VARIANTS.md`.

This closes input/return inference and local physical/opaque contract assembly for this batch.
It does
not establish arbitrary composite-family synthesis, general automatic caller-scope binding,
universal QEC/SSA compiler refinement, or the paper resource theorems. The earlier dated results
below describe the progression to this point.

This checkpoint passes 3840 targeted Lean build jobs and all 214 independent VM tests.
Evidence: `compiler/_scratch/resource-review/inferred-machine-final-checked.log`,
`machine-family-vm-full.log`, and `MACHINE_VARIANTS_AUDIT.json`. The successful Lean target set
includes individual machine-parameter acceptance/refusal proofs, small QEC input readers,
the existing mixed-call regression, and every new inference and varied-machine module.

`QuantifiedCallSynthesis` accepts local contract providers indexed by the actual call arguments,
caller bindings, active stack, timestamp and resolved gadget declaration. A provider can prove a
different amount of work, private memory, instruction list and duration at each parameter point.
The assembler no longer requires equality with one fixed seed trace. It checks argument/span
closure, resolves the actual body, and refuses missing contracts. It never substitutes a physical
or opaque-memory interpreter for a missing local proof.

`SymbolicCallContract.closeProved` constructs the existing `SourceServices.Layout.call` and its
registry. `closeProved_accepted` proves agreement with the existing `CallContractAssembly.closeBody`
path. Every local lifetime, preserved input, returned lease, nested private-memory bound, and
named service contract remains required. This adds a proof-driven constructor, not another VM
resource semantics.

Service admission can now be proved symbolically from interval containment and all-time load
bounds. `parentFits_iterations` admits any natural number of sequential child reservations using
their six service profiles. The caller cannot exploit a child's internal idle gaps. Registered
symbolic source regions can use `SourceLoopAssembly`; ordinary finite source assembly still walks
its trips. `QuantifiedMixedCalls.Batch` proves work `100*n` and its changing reservation interval
for every `n`, including a million-trip application without reducing a million-entry checker.

`SingleGateContractFamily` adapts the existing universally proved single-H implementation. It
reuses its lifetime and opaque-memory proofs; it does not resimulate the gate. The actual mixed
loop in `QuantifiedMixedCalls` has a complete VM certificate constructed through this new path.

## Nested example and independent audit

`Examples/GadgetServices/quantified_nested.sysprog` contains a wrapper calling two batches of
lengths `n` and `m`. Each batch loops over explicit ancilla allocation, an opaque pulse call and
explicit release. Its witness `(3,2,700)` has 15 operations, a physical and reserved peak of two
qubits, and completion at 5700 ns. `QuantifiedNested.lean` proves the full VM certificate, every
service capacity, fresh allocation identities, no live private allocations at completion, an
all-retiming lower bound of 5000 ns, and an all-retiming qubit floor of two.

`quantified_nested_zero.sysprog` removes the launch delay. Its full VM certificate in
`QuantifiedNestedZero.lean` attains both floors: two qubits and 5000 ns. These are authored small
SysProg fixtures, not outputs newly produced by OCaml in this increment.

The cases of `ftq_vm/ocaml/test/cases/quantified_nested.cases` vary both batch counts and epochs,
including empty batches and 1002 iterations. The resource VM refuses leaked ancillas despite
spare capacity (`ANCILLA_LEAK`), a parent ending before a child returns (`CALL_SPAN`) and
insufficient preparation bandwidth (`CAPACITY_NOT_ADMITTED`). Overlapping batches borrowing the
same data qubit despite nonoverlapping internal H gates are refused by the Python VM
(`CALL_OWNERSHIP`); the resource VM validates that listing and counts nothing for it in
`protocol_findings`, one of the rules listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

## Symbolic mixed-batch composition

`CallMemoryIterations` composes local opaque-memory transitions for arbitrary loop lengths.
Call IDs use exact prefix action counts, including iterations with different action counts.
The proof establishes equality with the canonical stable event sort; it does not assume that
concatenation silently renumbers calls. Its current ordering premise requires each raw local
event chunk to be chronological and earlier chunks to precede later chunks in time/rank order.

`ReservationComposition.parentFits_flattened` composes mixed lists of child groups through
proved local reservation envelopes. Envelopes may overlap if their summed profiles fit.
All six service axes use the existing admission theorem. This is a service rule; callers still
need the independent opaque-memory ownership proof.

The `BatchMemoryFamily`, `BatchExecutionFamily`, `BatchSourceFamily`, and `BatchSourceServices`
examples apply these rules to the actual `batch` body in `quantified_nested.sysprog`:

- Source construction is total in the loop count, data identity, ancilla base and start epoch.
  Each iteration retains its allocation, full-span opaque pulse call, and release.
- The opaque memory certificate keeps one caller-owned data qubit; every event prefix uses at
  most two qubits, and no ancilla or active call frame remains after the batch.
- Physical/protocol execution is proved for any count with data qubit zero. Machine admission
  checks all six service axes, with gate and preparation demand nonzero in this fixture.
- The concrete trace has upper time bound `epoch + 1000*n` ns. Every separately admitted
  retiming/permutation of the same instructions needs at least `1000*n` ns; every nonempty
  instance needs at least two physical qubits. The zero-epoch schedule attains these bounds.
  `BatchExecutionFamily.optimal_zero_epoch` supplies an admitted witness with exactly the same
  instructions, completion `1000*n` and peak two, for every positive `n`.
- Allocation identities satisfy SSA for every count and ancilla base. The actual source actions
  and operations are proved equal to the symbolic families. Arithmetic index trees are retained
  exactly as emitted by the canonical materializer.
- The million-trip opaque-memory example applies the universal theorem without evaluating a
  million-entry interpreter or sorting proof.

These are batch-body proofs under an explicit caller-owned input. `BatchLocalContract` now seals
the inferred interface, including the empty batch, into a local contract. `BatchIdentityFamily`
extends it to every borrowed data index; `ResolvedCallFamily` transports it through resolved
caller scopes. The authored runtime-budget condition remains explicit. See
[the caller-scope audit](CALLER_SCOPE_AUDIT.md) for the current assembly and compiler boundaries.
The full wrapper's arbitrary-parameter VM certificate is not claimed by these body theorems.

The independent VM tests also reject a release at 999 ns and a machine whose preparation
latency is increased to 1001 ns without changing the batch schedule. The existing small examples
continue to exercise decoder, routing, classical communication, factory and other machine limits.
The batch validation uses `batch-family-final-lean.log`, `batch-family-vm-full.log`, and
`BATCH_FAMILY_AUDIT.json` under `compiler/_scratch/resource-review/`. All 212 VM tests pass;
seven separately executed nested count/epoch instances match the hand calculations. The final
Lean regression build passes all 3828 jobs, including the new optimality and source admission
proofs, the earlier mixed-loop and nested-wrapper certificates, and the small QEC input readers.

## Input-to-output proof boundary

The existing independent `ArtifactRead` reader now supports direct extraction from a declared
data family as well as merged-block extraction. Undeclared extraction families fail. The printer's
optional resource-count trailer may be absent; when present, it is still checked completely.
`Examples/ScheduledExtraction/InputPrograms.lean` reads all six actual LP2/Steane input files into
their full expected QEC syntax, including extraction and decoder instructions and explicit bands.
Existing guarded and declared-code reader controls still pass.

This does not establish universal OCaml QEC/SSA refinement or full scheduled quantum-channel
correctness. The OCaml pipeline still runs R2 on R1's in-memory QEC AST. The new family engine
requires each provider's quantified local contract; it does not discover arbitrary gadget proofs.
The complete nested wrapper's parent contracts are still constructed once by the canonical finite
composite checker. The symbolic mixed-batch body rules above remove full-loop physical, protocol,
opaque-memory and service rechecking for that body, but do not yet seal every composite gadget
family or establish universal QEC/SSA compiler refinement. No paper resource theorem is claimed.

Validation passed 3828 Lean build jobs, every new proof gate using only standard Lean axioms,
and all 210 VM tests. The fresh OCaml extraction build reproduced 29 artifacts byte for byte.
Twelve fresh positive audits and the negative controls gave their expected results. Logs and
hashes are under `compiler/_scratch/resource-review/`, including
`quantified-families-final-lean2.log`, `quantified-families-vm-final.log` and
`QUANTIFIED_FAMILIES_AUDIT.json`.
