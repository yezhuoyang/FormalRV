> **Superseded (2026-09-11, later):** the local repair, the first-loop caller, and the full aggregate described below as unfinished are now validated (4615 jobs, 1190 frozen inputs), and a `gQftStage` row was added and proved. Resume from `XReadoutOutcomeAndQftStage_2026_09_11.md` and the current `CHAIN_STATUS_PAPERS.md`; the "immediate task" below is closed. The remaining-work list still applies.

# Handoff: finish all three papers' source semantic proofs

Copy this document into the next coding agent's initial prompt. Work in the existing shared
checkout; preserve all current edits. Continue implementing and validating the proofs until
the completion criteria below hold. Do not stop at another conditional final theorem.

## Goal and non-negotiable requirements

Prove the semantic correctness of the actual parsed QParam programs for GE2021,
Gidney2025, and CainXu2026, including their final QParamSpec outcome claims and complete
recursive contract coverage and use.

**ALL PROOF OBLIGATIONS MUST BE EXPLICITLY DEFINED IN QParamSpec IN THE `.prog` SOURCES.**
Bind each spec to its actual parsed gadget/program. Stronger coherent behavior, measurement
outcomes, arithmetic/table assumptions, initialization, cleanup, and contracts needed to
express loop invariants and parent handoffs must not exist only as informal promises or
extra Lean correctness hypotheses. Derive technical side conditions from the explicit source
contracts. Generic mathematical lemmas and proved calculus adapters may live in Lean; they
must not substitute for missing source obligations.

The targets in the current tree are:

- `FormalRV/Audit/GidneyEkera2021/GE2021.prog`
- `FormalRV/Audit/GidneyEkera2021/GE2021.draft_critiqr.prog`
- `FormalRV/Audit/GidneyEkera2021/GE2021.shared.prog` (shared circuit source)
- `FormalRV/Audit/Gidney2025/Gidney2025.prog`
- `FormalRV/Audit/CainXu2026/CainXu2026.prog`

The checkout root is `C:/Users/yezhu/Documents/FormalRV`. Earlier conversation paths used
older subfolders; use the canonical files above. **`.qppm` is another agent's responsibility.**
Do not switch to PPM generation or compiler work to claim this task complete.

Preserve the language and reuse the existing semantic backbone. Source/spec bug fixes are
authorized when justified by the intended computation. Record the counterexample, correction,
and effect on the claimed result. Distinguish bugs in our formal transcription from bugs in
the published paper; do not attribute blame without evidence. Never weaken a success bound,
add an impossible guard, or assume the desired channel merely to make the theorem pass.

No `sorry`, `admit`, new axioms, `native_decide`, circular correctness assumptions, or replacement
quantum interpreters. Remove redundant legacy wrappers after checking users. Keep detailed
design/bug notes and accurate proof boundaries.

## Permitted proof path and Hoare rules

Use `FormalRV.QParamSpec.Hoare` over the existing `BaseCom` and `c_eval`.
`Triple P C Q` means every input matrix satisfying P is mapped by C to a matrix satisfying Q.

1. **Sequence: `Triple.seq` / `InvariantTriple.seq`.**
   From `{P} C1 {Q}` and `{Q} C2 {R}`, derive `{P} C1;C2 {R}`.
   Prove each actual caller handoff from the preceding postcondition. Do not pass that handoff
   or the callee's implementation correctness as an unresolved final hypothesis.
2. **Bounded loops: `Triple.range`, `Triple.forRange`.**
   Exhibit an invariant I(k), prove entry, every executed step
   `{I(k)} body(k) {I(k+1)}`, and exit. Carry all relevant quantum correlations, work rails,
   flags, accumulated records, and future fresh records. A scalar recurrence or layout proof
   alone is not the quantum loop invariant.
3. **Consequence: `Triple.conseq`.** Prove precondition implication and postcondition implication.
   Use this for source-context specialization and derived bounds, without adding hidden premises.
4. **Frame: `Triple.frame` and maintained locality/frame lemmas.** Prove preservation of the
   frame. Quantum offsets and absolute physical record positions must be handled separately.
   Do not assume that syntactically unnamed wires are fresh or independent spectators.
5. **Measurement and recorded conditionals:** reuse the maintained measured-cell, release,
   and branch lemmas with the real `BaseCom.meas`/`c_eval` semantics. Both projected branches,
   their weights, recorded values, and subsequent corrections matter. Do not replace a
   quantum measurement by a classical if on an assumed outcome. Branch states can be
   subnormalized; do not silently renormalize each branch. If a generic rule is missing,
   prove it from the existing semantics and clearly state its conditions.
6. **Marginal composition: `Triple.of_marginal_row`, `Triple.marginal_range`.**
   These are proved adapters of the same calculus. Use the existing `forgetRest` and prove
   the required commutation/locality/absorption facts. A record later read by a phase
   correction cannot simply be discarded.
7. **Leaf and transport rules:** `Triple.skip`, `Triple.exactState`, `Triple.of_eval_eq`,
   `existsPre`, `forallPost`, and existing coherent-family rules are allowed with their
   proved premises. Reuse maintained leaf semantics to discharge parsed specs. Raw channel
   lemmas are implementation evidence, not permission to bypass child source contracts.

The key interfaces are:

- `BlockAt` / `Block` in `QParamSpec/Hoare/Parsed.lean`: parsed quantum assumes/ensures.
- `SemanticAt` in `QParamSpec/Hoare/Semantic.lean`: exact parsed assertions, `ValidState`
  preservation, quantum/classical postconditions, and parsed outcomes on the SAME run.
- `PreparedAt` is restricted to one prepared input, including implicit zero spectators.
  It does **not** imply a universal caller contract without an additional proof.
- Legacy `specTriple` does **not** cover the `outcomes` column. A passing quantum Block
  alone is insufficient for a success theorem.
- Basis support does **not** determine coherent relative phases. Use explicit amplitude
  source rows and the maintained polarization/coherent frame interfaces when required.

Inspect actual proof use as well as dependency gates. Mentioning a parsed contract,
extracting it into an unused variable, or having it somewhere in a dependency closure is
not a substitute for composing its semantic postcondition into the parent.

## Verified progress before the interrupted continuation

The last successful full aggregate was **`FormalRV.Audit.Hoare`: 4,612 jobs, 1,187 frozen
inputs**. It predates the current readout source edit. Evidence:

- `tmp/lookup-compare-sequence-validation.json`
- `tmp/lookup-compare-sequence-inputs.json`
- `tmp/lookup-compare-sequence-aggregate.log`
- `FormalRV/Audit/DesignReview_2026_09_04/LookupCompareSequence_2026_09_11.md`

At that checkpoint:

- GE2021's canonical source endpoint and critique-source endpoint were checked under their
  parsed requirements. Start at `GidneyEkera2021/HoareSourceSemantic.lean` and
  `HoareContractChainMeasured.lean`; `HoareSourceWitness.lean` includes the nonempty N=437
  witness. Reinspect signatures instead of relying on old status prose.
- CainXu's `HoareSemanticDischarge.parsed_program_semantic` supplies all top-level callee
  implementations, including `cxModExp`, under the parsed top guard, parameter/array binding,
  and record-base correspondence. These source-admission/binding premises remain explicit.
  Complete recursive source-contract coverage/use is still unfinished.
- Gidney's coherent comparator Block is proved. The actual adjacent fourth-loop lookup and
  comparator compose through `HoareLoop4LookupCompare.parsed_sequence`, using both parsed
  child Blocks, deriving comparator input, and retaining spectator correlations. This is
  only that two-call sequence; it does not prove the earlier coherent prefix or enclosing
  conditional and phase-correction tail.
- Numerous arithmetic, preparation, readout, swap, first-loop and third-loop source support
  contracts are proved. Several remain basis-support results, not coherent parent results.
- **Gidney2025's full coherent outcome is still unproved. Complete recursive contract
  coverage and semantic consumption remain open for the three-paper task.**

Do not equate source-row presence, proved implementation, caller consumption, and full
outcome. Do not claim the old “half the gadgets” milestone without a fresh implementation census.

## Current unfinished changes: resume here first

The interrupted continuation strengthened Gidney's `mxDescending` source row:

```text
∀ x < 2^W . ∀ mr < 2^W .
  requires  [the existing stride, bounds, and data/record separation conditions]
  assumes   |0> on the record band, |x> on the strided data band
  ensures   |0> on the strided data band
  outcomes  Pr[c[cb, cb + W) = mr] = 1 / 2^W
```

This excerpt explains the edit; the actual parsed `.prog` is authoritative. Circuit bodies,
grammar, and resource expressions were unchanged. `mr` is independent of `x`.

Gidney source SHA256 changed from
`2a9ed1942e29bf6b678f018c46b41aa5f8e62aae904f69be9a6c3dc11668b073` to
`0af7c8bbbb7462c883b4fc150138555c695dcae040d1b17b45e867adacd1e3a1`.
See `tmp/x-readout-source-change.json`. **Do not rerun `tmp/repair_x_readout_source.py`**:
it is a one-time mutation script expecting the old source.

Changed/new proof files:

- **New `Gidney2025/HoareXReadoutInstrument.lean`: checked successfully**, including
  17 clean-proof checks and four dependency gates in the targeted build log. It reuses
  `MeasuredUncompute.phaseRelease_pair` and canonical `Triple.range` to prove:
  `chain_pair` (exact recorded cross-term action), `chain_family` (arbitrary finite coherent
  input), `pair_probability`, and `probability_on_cells` (uniform record probability times
  input trace for every matrix supported on a fixed input word and clean records).
  Branch assignments reuse `QParam.Ex1W.bandOverW`; no new evaluator was added.
- **New `Gidney2025/HoareXReadoutOutcomes.lean`: NOT yet compiling.** It keeps the public
  semantic theorem namespace `HoareReadoutContracts`, pins the new parsed outcome, and
  attempts `mx_semantic` / `mx_parsed_contract` with reset and probability together.
- `HoareReadoutContracts.lean`: retains source-bound geometry, lowering, support and
  `mx_blockAt`. Its old reset-only semantic wrappers moved to the new outcomes module.
- `SemanticProof.lean`: binder pin updated to x/mr; removed unused legacy
  `mx_obligation`, `mxDescending_correct`, and its prepared-only satisfiability wrapper.
  Related obsolete prose was adjusted.
- `HoareLoop1ReadoutContract.lean`: imports the new outcomes module and attempts to supply
  `SemanticAt` under both binders for the actual call. **Not yet validated.**
- `HoareLoop3Contract.lean`: removed the deleted wrapper from an `avoids` gate.

The latest targeted command completed with **exit 1**, not success:

```powershell
$env:LEAN_NUM_THREADS='2'
C:/Python314/python.exe -X utf8 scripts/build/build_hoare.py `
  --target FormalRV.Audit.Gidney2025.HoareXReadoutOutcomes `
  --source-directory FormalRV/Audit/Gidney2025
```

Log: **`tmp/x-readout-source-check.log`**. The build reached job 3,858/3,858 and failed in
`HoareXReadoutOutcomes.lean:51`:

```text
'change' tactic failed:
1 / SExpr.evalF gDefs F c ((SExpr.lit 2).pow (.var "W")) = ...
is not definitionally equal to
SExpr.evalF gDefs F c ((SExpr.lit 1).div ((SExpr.lit 2).pow (.var "W"))) = ...
```

Consequently `mx_semantic` and `mx_parsed_contract` fail clean-proof checks through the
compiler's error placeholder. No explicit `sorry` was introduced. `mx_outcomes_pin` passes.
The immediate task is a local evaluator-unfolding proof repair. Inspect the existing
mutually defined `SExpr.evalF` division arm (`QParamExpr.lean:387`) and evaluator lemmas;
do not guess that `evalF_div_any` exists. `evalF_pow_two_var` already handles natural
exponents through the real `toI`/integer-power semantics. Do not alter the claim to fix this.

The targeted refresh selected three source readers:
`Resource.Bindings`, `SemanticProof`, and `Semantic.MzOutcomes`. The instrument and its
dependencies built, but the caller and full aggregate have not been rechecked. No own build
is still running: session 96696 was polled to its final exit 1 during handoff preparation.
Do not kill unrelated Lean/editor processes.

After fixing the adapter, build the actual first-loop caller. Note that
`HoareLoop1AdderReadout.parsed_pair` extracts `_rows₂` and uses another shared quantum
support chain; the newly supplied probability postcondition is not thereby propagated
through the entire parent. Audit this use explicitly.

**Important remaining readout boundary:** uniform probabilities on fixed data words do
not characterize the coherent measurement instrument. The raw `chain_family` theorem
is proved, but callers needing its record-dependent phases still require adequate explicit
QParamSpec source obligations and contract consumption. Do not claim this gap closed.
The source language's current ket/outcome forms need careful use; do not describe a
classical mixture of recorded branches as a single pure output ket. Tomographic probes or
an explicit coherent composite correction contract are possible directions, not completed work.

## Remaining work after the local repair

1. Complete Gidney's coherent arithmetic/readout handoffs, the fourth-loop conditional and
   phase/release suffix, and coherent parent contracts/invariants. Existing `gLoop1`,
   `gLoop3`, `gLoop4Step` and `gLoop4` support facts cannot silently become amplitude facts.
2. Complete reverse-loop admission and phase input for the corrected vent call. Preserve
   the already-proved identity between its reverse-indexed record and forward helper readout.
3. Complete `gOnePrime`, the executed prime loop, and the tail implementation. Existing
   `gPrimes` composition still needs the executed prime implementation. Recheck documented
   tail record/table selection bugs: X-readout masks versus dlog Z records, and accumulated
   prime contributions versus prime-zero data.
4. Bind intended ANF/table arithmetic to executed arrays and source guards. Existing dummy
   resource/admission witnesses are not semantic table witnesses. Recheck the documented
   overlap at address 4112 before introducing table premises; preserve nonempty admission.
5. Prove the Fourier/readout and instance/`ehLogD` connection, then the exact parsed Gidney
   final success bound. `FullSemanticCorrectness.lean` taking an outcome hypothesis is not
   the completed implementation theorem.
6. Complete all reachable source rows AND their implementation proofs AND their actual
   recursive use for all three papers. Reaudit GE2021/CainXu endpoints for hidden admission,
   frame, binding and coherence assumptions; preserve already-proved implementation work.

Latest checked missing-source inventory (presence only): GE2021 0 of 33 reachable;
CainXu2026 21 of 50; Gidney2025 5 of 48. Source edits above add no gadget or spec, so these
counts are unchanged structurally, but refresh the checked inventory after further edits.

Gidney missing rows:
`gQftStage`, `gUnloop3Rounds`, `gUnloop3Round`, `gUnloop3HalfA`, `gUnloop3HalfB`.

CainXu missing rows:
`cxMultiplication`, `cxIQFTRead`, `mulAccConstLow`, `mulAccConst`, `cxMultiplyAdd`,
`ctrlAddConst`, `relocMajChain`, `relocUmaChainRev`, `cxLaAt`, `unaryQROMSegCoh`,
`cxUnlookup`, `cxPhaseFixup`, `qclaPRounds`, `qclaGRounds`, `qclaCRounds`,
`qclaPRoundsInv`, `qclaPLevel`, `qclaGLevel`, `qclaCLevel`, `qclaCRoundsInv`,
`qclaGRoundsInv`.

## Reuse these proof owners; avoid duplication

- `QParamSpec/Hoare/{CoherentPairs,CoherentFrame,BasisSpectator,MarginalComposition,
  PreparedFrame,ResetFrame,MeasuredUncompute,MeasuringRow,PairSupport}.lean`.
- `Gidney2025/HoareLookupCoherentUse.lean`, `HoareLookupInput.lean`:
  parsed lookup Block to off-diagonal pairs, constructed spectators, and coherent families.
- `HoareCompareCoherentUse.lean`, `HoareCompareInput.lean`, `HoareCompareContract.lean`:
  corresponding comparator rules and derived rail/freshness admission.
- `HoareLoop4LookupCompare.lean`: actual source extraction, lowering, state handoff,
  old-record locality, and canonical two-call composition.
- `HoareReadoutFrame.lean`, `HoareAdderReadoutChain.lean`: shared retained-cell handoffs;
  extend these interfaces where appropriate instead of duplicating them per caller.
- `HoareVent.lean` and `VentContractRegression.lean`: explicit coherent source correction
  and a normalized counterexample to an incorrect replacement.
- CainXu `HoareModExpDischarge`, `HoareLoadedComposition`, `HoareLoadedModExp`,
  `HoareCosetConstAdd`, and `HoareConstAddUse`: reuse existing proved implementation paths.

## Validation and completion criteria

Read the latest applicable `AGENTS.md` and Lean skill. Use `rg` before inventing helpers.
Preserve the dirty shared tree; no reset, clean, stage, commit, or unrelated deletion.
Use PowerShell with `login:false`, Lean 4.29.1, and `LEAN_NUM_THREADS=2`.
Run only one cache-mutating build at a time. Redirect large build output to `tmp` logs.

After `.prog` changes, plain Lake success can replay stale IO-generated source bindings.
Run the maintained source-refresh tool before accepting the aggregate:

```powershell
C:/Python314/python.exe -X utf8 scripts/build/build_hoare.py `
  --source-directory FormalRV/Audit/Gidney2025
```

The default target is `FormalRV.Audit.Hoare`. Refresh each changed paper's directory.
The previous full Gidney refresh selected 37 readers; derive the current list with `--list`
rather than hardcoding it. `tmp/complete_loop4_refresh.py` shows how a previously validated
subset can be excluded safely from duplicate refreshes, but its old inputs are not reusable
without adaptation. Freeze and rehash the entire aggregate import closure and canonical
source bytes; do not reuse the old 1,187-input manifest as current validation.

Require all of the following before reporting completion:

- Every reachable gadget has an adequate explicit parsed source contract, including the
  coherent behavior and outcomes its callers need.
- Every such contract is discharged under its source premises for the actual parsed body.
- Parents consume children through the canonical rules, with all entry/step/exit, frame,
  branch, record and table handoffs proved, including recursive callers.
- All three actual programs establish their exact parsed final quantum/classical outcome
  rows and physical validity, with no assumed gadget correctness or final probability.
- Parameter/environment/array correspondence is explicit; genuine source requirements
  have nonempty admissible witnesses and do not hide correctness conclusions.
- `Audit.Hoare` passes after source refresh; relevant `#verify_clean` and `#chain_gate`
  checks pass. Inspect theorem signatures and actual proof use, not merely theorem names.
- Update `FullChainValidation.json`, `CHAIN_STATUS_PAPERS.md`, the Gidney gap map and
  detailed design notes. Preserve historical checkpoints but clearly identify current state.

Continue working toward this complete result. Report honest partial progress at checkpoints;
do not call a conditional chain, a source-presence census, or a collection of raw semantic
lemmas “all three proofs complete.”
