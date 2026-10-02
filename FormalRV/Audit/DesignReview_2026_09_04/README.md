# FormalRV design review — 2026-09-04

**Reverse flag development, 2026-09-24:** four clean helper checks establish
coherent XOR record handling and the matching sign identity, reusing existing
measurement and family proofs. Source admission and whole-step composition
remain open; no additional source specification is counted. See the
[calculation and remaining premises](GidneyReverseFlagCoherence_2026_09_24.md).

**Current integration, 2026-09-24:** [saved-record proof reuse](GidneyPackedRecordsReuse_2026_09_24.md)
is installed in existing modules. Its local record-order check passed;
fresh aggregate validation and census are pending after the expression refactor.
The counts below describe the last validated checkpoint.

**Current status, 2026-09-21:** use the [paper status](
../Semantic/Reports/CHAIN_STATUS_PAPERS.md), [individual specification review](
StrictHoareClosureAudit_2026_09_18.md), and [validation record](FullChainValidation.json).
The add-back repair passed aggregate validation, fresh source bindings and the
implementation census. The Fourier record-origin repair is also validated. The reviewed minimum is
64/152 after declaration-scope correction, including Gidney 46/52; the final Gidney outcome remains open.
GE2021 and CainXu2026 have source-bound top-level outcome proofs. Gidney2025's
final outcome remains open. The user removed mandatory recursive assertion-use
accounting on September 19; do not restore it or redo existing channel proofs.
The third-loop A2 repair was installed on September 18; older unapplied notes
are superseded. The entries below retain historical snapshots.

- [Add-back input repair](GidneyAddBackInputScope_2026_09_21.md): checked missing-input
  diagnosis and full-scope proof using the existing Hoare composition.
- [Fourier record-origin diagnosis](GidneyReadoutRecordOrigin_2026_09_21.md): a
  checked parsed-stage counterexample and the existing lemmas for its repair.

**Historical handoff (2026-09-11):** The X-readout instrument and uniform fixed-word probability proofs pass, but the strengthened parsed outcome adapter fails at `HoareXReadoutOutcomes.lean:51`. The `.prog` has changed; the current tree has no passed aggregate. The previous 4,612-job checkpoint is historical. Gidney full outcome and complete recursive contract coverage/use remain open. See the [next-agent prompt and exact resumption instructions](NextAgentSemanticCompletion_2026_09_11.md).

**Previous coherent lookup/comparator sequence (2026-09-11):** The two actual fourth-loop calls now compose through `Triple.seq`, consuming their parsed Blocks and deriving the full comparator input from the coherent lookup output and frame. Old lookup records are proved irrelevant to the comparator. **Audit.Hoare passes 4,612 jobs**, with 1,187 matching frozen inputs. The earlier coherent prefix, enclosing conditional, later readout/phase tail, coherent parent rows, reverse caller, recursive coverage/use and Gidney outcome remain open. Missing rows remain **CainXu 21 / Gidney2025 5 / GE2021 0**. See [the sequence review](LookupCompareSequence_2026_09_11.md).

**Previous correlated comparator use checkpoint (2026-09-11):** The parsed comparator Block now supplies a rule for off-diagonal pairs and finite sums with independent spectator products. Only its fresh records are discarded. The actual fourth-loop call uses this rule with parent-derived geometry. **Audit.Hoare passes 4,607 jobs**, with 1,182 frozen inputs matching; 22 clean checks and 9 dependency gates cover the four new modules. The lookup input representation, enclosing conditional, reverse caller, full recursive coverage/use and Gidney outcome remain open. Missing rows: **CainXu 21 / Gidney2025 5 / GE2021 0**. See [the correlated-use review](ComparatorCorrelatedUse_2026_09_11.md).

**Previous placed comparator contract checkpoint (2026-09-11):** The parsed comparator assumes/ensures are proved at caller offsets with fixed physical records. The original standalone Block specializes this proof. The actual fourth-loop call supplies the placed contract under every amplitude binder, with guards derived from the parent. **Audit.Hoare passes 4,603 jobs**, with 1,178 frozen inputs matching. Complete correlated input, conditional composition, gUnloop3Step caller, recursive coverage/use and Gidney outcome remain open. Missing rows: **CainXu 21 / Gidney2025 5 / GE2021 0**. See [the placed contract review](ComparatorPlacedBlock_2026_09_11.md).

**Previous comparator placement checkpoint (2026-09-11):** The coherent comparator and parsed lowering support caller offsets, arrays, arguments and sufficient fuel while fixing absolute records. Its actual fourth-loop call has a source-derived guard and coherent action; the preceding parsed lookup supplies fresh carries, flag and records. The standalone Block remains proved. **Audit.Hoare passes 4,601 jobs**, with 1,176 frozen inputs matching. The incoming coherent family, placed Block consumption, enclosing conditional, gUnloop3Step handoff, complete recursive coverage/use and Gidney outcome remain open. Missing rows remain **CainXu 21 / Gidney2025 5 / GE2021 0**. See [the placement review](ComparatorPlacement_2026_09_11.md).

**Previous coherent comparator checkpoint (2026-09-11):** The full parsed `gidneyCompare` Block is proved for arbitrary amplitudes and caller states, with the complete measured carry invariant, correct comparison phase and fresh record mixture. The callee lowering is tied to the canonical `.prog`. **Audit.Hoare passes 4,599 jobs**, with 1,174 frozen inputs; all canonical source hashes match the prior refresh. One complete gadget contract is newly discharged. Higher comparator caller handoffs, recursive coverage/use and Gidney outcome remain open. Missing rows: **CainXu 21 / Gidney2025 5 / GE2021 0**. See [the comparator contract review](ComparatorContract_2026_09_11.md).

**Previous coset contract-use checkpoint (2026-09-11):** CainXu's canonical coset preparation now consumes the parsed `addConstInto` Block with both coherent state handoffs proved through `Triple.seq`. The final program endpoint checks this dependency; child lowering supports arbitrary arrays. **Audit.Hoare passes 4,587 jobs**, with 1,162 frozen inputs matching. No new source row or complete gadget is counted. Missing rows remain **CainXu 21 / Gidney2025 5 / GE2021 0**. The remaining recursive contracts and Gidney's coherent outcome are open. See [the coset handoff review](CosetConstAddUse_2026_09_11.md). Earlier checkpoints below are historical.

**Previous constant-addition checkpoint (2026-09-11):** CainXu `addConstInto` now has a parsed coherent source contract and a universal implementation proof. Its actual coset call lowering, child guard and Block are supplied; the complete parent state handoff remains open. **Audit.Hoare passes 4,585 jobs**, with all 29 affected readers refreshed and 1,160 frozen inputs matching. Missing source rows: **Gidney2025 5 / CainXu 21 / GE2021 0**. Full recursive use and Gidney's coherent outcome remain open. See [the constant-addition review](CoherentConstAdd_2026_09_11.md). Earlier checkpoints below retain their historical counts.

**Previous modular-loop checkpoint (2026-09-11):** the local `.prog` rows now specify modular accumulation. The source-bound scalar invariant and arithmetic/readout/add-back caller pass Lean checks (4,005-job target). **Audit.Hoare passes 4,584 jobs**, with all 37 source readers refreshed. Higher parent no-wrap restrictions, quantum loop composition and coherent outcome remain open. See `FourthLoopModular_2026_09_11.md` in the design-review directory. The checkpoints below are historical.

**Previous arithmetic checkpoint:** the actual fourth-step arithmetic/readout calls and their handoff into add-back are proved. The source declares missing workspace initialization and cleanup. **Audit.Hoare passes 4,583 jobs**, with all 37 affected source readers refreshed and 1,159 frozen inputs matching. Full fourth-step/loop composition, parent handoffs, coherent outcome and recursive coverage/use remain open. Missing rows remain Gidney 5 / CainXu 22. See [current arithmetic notes](FourthLoopArithmetic_2026_09_10.md). The window checkpoint below is historical.

Previous checkpoint: [fourth-loop window handoffs](FourthLoopWindow_2026_09_10.md).

**Previous fourth-loop window checkpoint:** both parsed copy calls have source-writer
handoffs checked through the shared cascade contract (16 clean checks, five
dependency gates). Updated scalar admission contributes 19 clean checks and five
gates. **Audit.Hoare passes 4,580 jobs**, after refreshing all 37 affected source
readers. The parsed input has a nonzero witness and rejects corrupted padding.
See the [window review](FourthLoopWindow_2026_09_10.md). The full fourth-loop
implementation, parent quantum handoffs, coherent outcome and recursive coverage/use remain open.

The architectural review and earlier authorized refactor are recorded in
[Implementation.md](Implementation.md). Measurements below describe their
historical working tree, including pre-existing uncommitted changes.

CainXu and GE2021 have proved canonical semantic endpoints under their documented
source requirements. CainXu's standalone `cxModExp` contract follows from its own
parsed guard and is consumed by the canonical endpoint. Complete recursive source
coverage and contract consumption remain open across the papers. Older reports
describe their dated snapshots.

HEAD at completion: `ab44c79e8a649221f8a6125a87601cd715ece68e`; this hash does **not** identify
the extensively modified working tree. Validation completed on 2026-09-04, America/Los_Angeles.

The question is whether a human can identify and trust the intended claim, and whether an agent can
extend the system without redefining its meaning or reproving the same facts.

## Review files

- [SemanticSourceValidation.json](SemanticSourceValidation.json): historical successful
  `.prog` audit build, selected source/proof hashes, and precise remaining scope.
- [Architecture.md](Architecture.md): start here; overall critique, prioritized findings, target design and migration sequence.
- [Compiler.md](Compiler.md): OCaml frontend, transformations, emitters, and correspondence with Lean.
- [ProofArchitecture.md](ProofArchitecture.md): semantic and specification interfaces, composition, and reuse.
- [ExamplesAndClaims.md](ExamplesAndClaims.md): worked examples and the path to end-to-end Shor/resource claims.
- [Inventory.json](Inventory.json): reproducible source/import/build-entry measurements.
- [Validation.md](Validation.md): checks actually performed and their limits.
- [Implementation.md](Implementation.md): initial changes, source corrections, proved chains, and open endpoints.
- [HoareExpansion.md](HoareExpansion.md): ten additional gadget contracts, legacy removals, and proof-scope review.
- [HoareExpansionValidation.json](HoareExpansionValidation.json): follow-up build, checks, and selected input hashes.
- [TableContracts.md](TableContracts.md): lookup-table stride correction and missing arithmetic/phase contracts.
- [ArtifactPropagation.md](ArtifactPropagation.md): checked PPM propagation and downstream reader failures.
- [GidneyHoareImplementation.md](GidneyHoareImplementation.md): exact loop invariant and legacy endpoint reuse.
- [HoareIndependentReview.md](HoareIndependentReview.md): review of the new interfaces, fixes, and remaining limits.
- [HoareValidation.json](HoareValidation.json): successful fresh build, check counts, and selected input hashes.
- [RepairPass.md](RepairPass.md): current GE2021 table/encoding fixes, regression proofs,
  and remaining positive-success obligations.
- [RepairValidation.json](RepairValidation.json): successful source and proof integration
  checks, exact input hashes, and the failed GE2021 PPM propagation check.
- [CompilerBoundaryRepair.md](CompilerBoundaryRepair.md): the varying temporary-site
  allocation boundary that currently blocks verified GE2021 artifact regeneration.
- [AuthorComparisonRepair.md](AuthorComparisonRepair.md): primary-source attribution and
  the distinction between repository defects and the published construction.
- [TableContractRepair.md](TableContractRepair.md): exact modular tables, phase packing,
  exponent order, and deterministic construction.
- [EncodingRepair.md](EncodingRepair.md): actual finite-coset and runway diagnostic proofs.
- [SuccessBoundPass.md](SuccessBoundPass.md): historical analytic success theorem and
  checked complete GE2021 counterexample before the current repair.
- [CONTINUE_SUCCESS_PROOF.md](CONTINUE_SUCCESS_PROOF.md): historical handoff and proof owners
  before the positive source theorem; use the continuation above for current status.
- [SuccessBoundValidation.json](SuccessBoundValidation.json): source-fresh success-pass
  validation and source hashes; earlier manifests remain historical snapshots.

Findings distinguish confirmed behavior from architectural risk, known limitations, and migration
residue. A source reference is evidence about the current implementation; an old audit comment is
not, by itself, evidence that a defect remains. Counts and reachability do not establish proof
soundness or semantic relevance. A successful axiom check does not establish satisfiable hypotheses
or correspondence with a source file on disk.

- [Readout declaration-scope correction](GidneyReadoutDeclarationScope_2026_09_21.md)

- [Coherent third-loop proof reuse](GidneyThirdLoopCoherentReuse_2026_09_21.md)
