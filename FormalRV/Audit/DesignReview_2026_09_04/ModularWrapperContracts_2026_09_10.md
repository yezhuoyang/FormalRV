# Modular wrapper contracts and record separation — 2026-09-10

Two additional canonical Gidney2025 `.prog` rows have universal local support
contracts: `gidneyModAddSub` and `gidneyModAddBackRec`. Their implementation
proofs consume the existing child source contracts. Add-back supplies both
intermediate state handoffs, including preservation of its fresh persistent
record until the final measurement. These results do not establish Gidney's
full coherent outcome or complete recursive contract use.

## Validation

The targeted wrapper check passed **3,877 jobs**, exit 0, in
`mod-wrappers-back-source-check-2.log`. The complete **`Audit.Hoare` check
passed 4,529 jobs**, exit 0, in `mod-wrappers-fresh-aggregate-check-1.log`,
after refreshing all **36 reachable Gidney source readers**. Both parent-guard
regressions passed in that aggregate. The final checked source inventory is
`mod-wrappers-final-source-survey.json`. All **42 selected frozen inputs** in
`mod-wrappers-validation-inputs.json` still match.

The parsed program bodies, gadget bodies, parameters, width declarations and
numeric definitions are compared with the start of this continuation in
`mod-wrappers-source-preservation.log`. The active-source comparison in
`mod-wrappers-existing-source-preservation.json` permits exactly two new specs
and one added separation clause in each of `gLoop3Step` and `gLoop3`.

## Proof ownership

| File | Responsibility |
| --- | --- |
| `Gidney2025/HoareModAddSub.lean` | Binds the subtraction-stage source row and actual wrapper call; derives the child's width and record conditions; consumes `gidneyAddNoCarry`'s source Block |
| `Gidney2025/HoareConstAddCaller.lean` | Instantiates `conditionalAddPNC`'s source Block; preserves separate future records through preparation, measured addition and unpreparation |
| `Gidney2025/HoareModAddBackChain.lean` | Composes wrap-bit copy, the conditional-adder source contract and flag release through `Triple.seq`; supplies both state handoffs |
| `Gidney2025/HoareModAddBackSource.lean` | Interprets the new add-back source guard, binders and writers; binds the actual parsed call; pins the empty outcome column; proves a nonvacuous admission example |
| `Gidney2025/HoareLoop3RecordGuard.lean` | Checks the new separation clauses in both parent rows, derives the physical bound, proves an admitted step layout and rejects an overlapping one |
| `Gidney2025/Semantic/FlagRelease.lean` | Owns five existing definitions/lemmas extracted unchanged from `Semantic/ModAddBackRow.lean`, retaining their fully qualified names |

`Audit.Hoare` imports the new endpoints. Dependency gates require the child source
Blocks and state-handoff lemmas, and exclude the old whole conditional-wrapper
mixture theorem. The release proof reuses the maintained `MxLC_release` theorem;
no basic channel or quantum semantics was added.

## What the contracts establish

`gidneyModAddSub(bits, cb)` calls `gidneyAddNoCarry(bits+1, cb)`. It preserves
the addend, replaces the target with `(a+b) % 2^(bits+1)`, and clears the carry
rail. It consumes `bits` fresh measurement slots. The input `a` must already be
the caller's encoded subtraction word: the wrapper itself performs no negation.

`gidneyModAddBackRec(bits, p, rOff, cb)` begins with clean read and carry rails,
a clean flag, clean child scratch records and a separate clean persistent
record. It copies the target's top bit to the flag; the conditional-adder row
establishes `(b + bit(b,bits)*p) % 2^(bits+1)`; the release clears the flag.
The persistent record remains zero through the conditional-adder call and is
written only by the final release. The postcondition deliberately does not claim
that measured records are zero.

These Blocks apply to arbitrary matrices supported on each stated input
assertion. They do not specify relative phases between different operand
binders. In particular, the persistent release may carry a phase correlated
with the old wrap bit. A full caller proof must retain that correlation until
its later correction; support alone cannot supply it.

## Review findings and fixes

1. **Missing arithmetic wrapper contracts — fixed locally.** The two reachable
   gadgets had no source rows. Both now have parsed pre/post assertions and
   proved implementations using their child contracts. This is more than a
   source-coverage entry.
2. **Future measurement records were an unproved handoff — fixed inside add-back.**
   A bound on `cb+rOff` does not prove that this wire is still zero when the
   measurement runs. The new caller frame proof preserves it through all three
   conditional-adder stages. The source guard keeps it outside child scratch.
3. **Third-loop record guards allowed live-data overlap — separation repaired.**
   `gLoop3Step` and `gLoop3` previously bounded scratch from above without placing
   it after the power-product workspace. Both now require
   `ppBase + 2^(2*w3) ≤ cb`. The step regression rejects `cb=0`, `w3=1`,
   `ell=2`, `helpBase=0`, `addrBase=12`, `ppBase=14`, `rslot=8`; its subtraction
   scratch would begin at wire 1. A separate example admits `cb=18`, `rslot=26`.
   This is a defect in the formal source's admission conditions, not evidence
   by itself of an error in the published paper.
4. **The parent input handoff is still incomplete.** The existing `gLoop3Step`
   input does not explicitly supply all fresh carries/flags/records needed by
   the new child contracts. The enclosing loop must establish their actual
   values and retain the relevant readout correlations. The guard repair is
   not a proof of that state handoff.
   Its current postcondition is also too weak for arithmetic composition: it
   returns the address and promises clean power-product/read/flag workspace,
   but says nothing about the updated helper target or its relation to the
   residue and discrete-log windows. The new arithmetic child rows cannot
   reach the parent's exponentiation claim until this information is carried
   in the parent source interface and the enclosing loop invariant.
5. **A cost witness is not semantic admission.** In `Resource/Loop3.lean`,
   `gLoop3Step_column_is_satisfiable` and `gLoop3_column_is_satisfiable` conclude
   `SpecCost`. That judgment checks pricing and the resource expression, not
   the source `requires` or quantum `assumes`. Their historical documentation
   claiming every precondition was checked must not be used as evidence of
   semantic admission. The new `admitted_layout` proves the actual parsed
   guard. The old cost witnesses remain cost evidence only.
6. **Release reuse pulled in unrelated arithmetic — refactored.** The needed
   release theorem was in a large full-wrapper proof module. `flagW`,
   `releaseCell`, `cx_lower`, `release_lower` and `MxLC_release` now have one
   owner in `Semantic/FlagRelease.lean`. Their declaration text and documentation
   were preserved, and the old module imports that owner. No duplicate
   implementation or compatibility alias was introduced.
7. **Do not add unnecessary modulus bounds.** Add-back's constant may exceed
   the word modulus. The source and proof reduce the result modulo the width;
   the admission example uses `p=5` at width 2.
8. **Keep source and outcome columns pinned.** Both parsed endpoints identify
   the actual gadget and lowering and prove `outcomes = Outcomes.none`, so a
   future probabilistic source clause cannot silently escape these endpoints.
9. **Source readers require refresh.** `.prog` reads are elaborator IO and are
   not tracked by ordinary Lean dependency hashes. The final build refreshes
   reachable Gidney readers using `scripts/build/build_hoare.py`.

## Remaining work

The source-presence inventory is **GE2021 33/0, CainXu 50/22, Gidney 50/5**
(reachable gadgets / missing rows). It does not count implementation proofs or
caller applications.

Gidney's five missing rows are `gQftStage`, `gUnloop3Rounds`, `gUnloop3Round`,
`gUnloop3HalfA` and `gUnloop3HalfB`.

CainXu's 22 missing rows are `addConstInto`, `cxMultiplication`, `cxIQFTRead`,
`mulAccConstLow`, `mulAccConst`, `cxMultiplyAdd`, `ctrlAddConst`, `relocMajChain`,
`relocUmaChainRev`, `cxLaAt`, `unaryQROMSegCoh`, `cxUnlookup`, `cxPhaseFixup`,
`qclaPRounds`, `qclaGRounds`, `qclaCRounds`, `qclaPRoundsInv`, `qclaPLevel`,
`qclaGLevel`, `qclaCLevel`, `qclaCRoundsInv` and `qclaGRoundsInv`.

Next, provide the shifted arithmetic callers' full state and record handoffs,
then strengthen the measured arithmetic interface with its actual off-diagonal
action. Use the existing measured-uncompute and coherent-family interfaces to
carry the wrap/readout phase into the reverse corrections. Complete recursive
coverage/use and Gidney's coherent outcome remain open. The `.qppm` and compiler
workstreams were not edited in this continuation.
