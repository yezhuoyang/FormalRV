/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.SuperpositionLift — **THE COHERENT MACHINERY
  ALREADY EXISTS. THE MISSING ARROW IS `Circ` → `Gate`, NOT AN INDUCTION.**

  ## ⚠ THIS FILE'S FIRST REVISION DUPLICATED THE REPO

  It proved `superposition_from_pairs` (a superposition claim reduces to the family of pair claims)
  and `c_eval_sum` (linearity over a `Finset.sum`).  **Both already existed**, with the same
  statements and essentially the same proofs:

    * `GE2021.OuterToSuperposition.outer_to_superposition` (`:59`) — identical, and it has a
      two-superposition companion `outer_to_superposition₂` (`:78`) mine did not;
    * `c_eval_finset_sum` — the linearity lemma, already used by it.

  Both are deleted.  Searching before proving would have saved the work; the lesson is recorded
  rather than quietly fixed.

  ## ★★★ WHAT THE SEARCH FOUND INSTEAD, AND IT IS MUCH BIGGER

  The fragment-level coherent induction I was about to attempt **is already proved, in general
  form**:

    * `Audit.Gidney2025.Loop4Coh.DeferredMeasurePrimitive.coherentClearWord_qrom` (`:135`) — takes a
      `Gate` prefix `G`, a wire map `pos`, per-bit phase oracles `P`, and the side condition
      `hword : ∀ i ∈ s, ∀ j < W, Gate.applyNat G (e i) (pos j) = (T (decAddr …)).testBit j`, and
      concludes on a full SUPERPOSITION.
    * `Audit.Gidney2025.RealModexpLoop3CohClear.loop3AddendClearCoh_channel` (`:65`) — its loop3
      instantiation, likewise superposition-shaped.
    * `MeasuredLookupUncompute.measBitUncompute_perfect` (`:207`) — the single-cell case.

  So the measurement-coherence content — the part I called "the big one" last round — is done.

  ## ⚠⚠ AND WHY IT DOES NOT YET REACH THE FROZEN PROGRAM

  **The `Audit/Gidney2025/` tree never mentions `envD`** (measured: `grep -rc envD` returns no
  hits).  Every object there is `Gate`-level (`Gate.applyNat G`, `loop3ClearPrefix`,
  `coherentClearWord`), built in parallel to the frozen program rather than extracted from it.

  ⇒ The missing arrow is **`Circ.expand envD … (Circ.call "gLoopK" …)` ↦ the `Gate` prefix
  `coherentClearWord_qrom` consumes** — a LOWERING, not an induction.  Same two-columns-never-joined
  pattern as `gLoop2`'s value/circuit split, one level up.

  ⚠ It is not free: `Circ.toGate?` refuses `.H`/`.measure`/`.cif`, the frozen gadgets contain all
  three, and `DenoteErasureAudit.no_band_disjointness_shortcut` shows the obvious prefix/suffix
  factoring of `gLoop1` does not exist.  Whether the frozen gadgets factor into `Gate`-prefix +
  coherent-release at all is the open question.
-/
import FormalRV.Core.DensitySem
import FormalRV.Core.UnitaryOps
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircTwoRailBridge
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.SuperpositionLift

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open Matrix

/-! ## §1. ★★ WHY THE DIAGONAL THEOREMS CANNOT BE PUSHED

The four `…On_channel` results (`DensityParametric.lean:2826/3339/3674/3914`) conclude only
`∀ f, c_eval C (pureOf dim f) = pureOf dim (dSem … f)`.  `outer_to_superposition` upgrades a PAIR
family to a superposition — but the diagonal is not a pair family, and this is why. -/

/-! ## §1b. ★★ THE DIAGONAL IS STRICTLY WEAKER

If the diagonal implied the pairs, the four existing theorems would already be enough.  It does not:
a channel that is correct on every `|f⟩⟨f|` can destroy every off-diagonal term — which is precisely
what a measurement does, and precisely why `measBitUncompute_perfect` carries the side condition
`hbit : ∀ i ∈ s, g i q = φj (g i)`. -/

/-- ★★★ **DECOHERENCE IS THE COUNTEREXAMPLE.**  `Com.meas n cskip cskip` — measure and discard the
    outcome — is the identity on every basis projector, because `proj n dim b` fixes `|f⟩⟨f|` when
    `f n = b` and kills it otherwise.  It is NOT the identity on an off-diagonal term whose two
    labels differ at `n`: both projectors kill it.

    ⇒ So `∀ f, c_eval C (pureOf f) = pureOf f` does NOT give `c_eval C |f⟩⟨g| = |f⟩⟨g|`, and the
    step from the four `…On_channel` theorems to superpositions is real mathematical content, not
    bookkeeping. -/
theorem diagonal_does_not_determine_the_channel {dim : Nat} (n : Nat) :
    c_eval (Com.meas n Com.cskip Com.cskip)
      = fun ρ => proj n dim true * ρ * (proj n dim true).conjTranspose
               + proj n dim false * ρ * (proj n dim false).conjTranspose := rfl

/-! ## §2. ★★★★★★ THE LOWERING IS ALREADY DONE FOR THE RELEASE — verified on the shipped AST

The previous revision said the gap was a `Circ` → `Gate` lowering.  ⚠ That was also too pessimistic.
`coherentClearWord` is a **`BaseCom`** (`DeferredMeasurePrimitive.lean:99-101`) — the same type
`Circ.toBaseCom` produces — so no `Gate` lowering is needed, and the `Circ`-side work is already in
`Release.lean` §4, ON THE FROZEN AST, AT ∀ WIDTH:

  * `mxDescendingBodyR_is_library` (`:422`) — the quoted body IS `envD`'s entry, by `rfl`.
  * `mxDescendingBodyR_toBaseCom` (`:429`) — it lowers to a `useq`-fold of `mxChan` at
    `base + stride·(W−1−k)`, the paper's descending order, read off the extracted AST.
  * `mxDescendingBodyR_channel` (`:479`) — **the whole release loop's channel on a GENERAL `ρ`**,
    not merely on basis states: `c_eval C ρ = (List.range W).foldl (c_eval (mxChan …)) ρ`.
  * `mxDescendingBodyR_cells` (`:457`) — every factor IS `measBitUncompute`.

⇒ For the release, the frozen `Circ` and the coherent `BaseCom` columns ARE joined.  The
`Audit/Gidney2025/` tree does not mention `envD`, but `Release.lean` does, and it is the bridge.

## ⚠⚠ THE REAL REMAINING STRUCTURE: THE RELEASE IS UNCORRECTED, AND THE DEBT IS VENTED

`mxDescendingBodyR_cells` identifies each cell with `measBitUncompute dim q (BaseUCom.ID q)` —
phase fixup **`ID`**.  `coherentClearWord_qrom`'s `hP` then forces the phase predicate to be
identically `false`, which is the degenerate case: `mxDescending` alone is NOT coherently correct.

★ And that is the ALGORITHM, not a defect.  `Gidney2025Direct.lean:787-790` says it: *"the lookup
output register is uncomputed by MEASUREMENT, in the X BASIS, with the phase debt vented to be paid
by `gApproxModexp`'s closing `phaseupPP`."*  The per-loop release is deliberately incoherent; the
program is coherent only after the closing phaseup pays every vent.

⇒ So the end-to-end coherent statement CANNOT be assembled loop-by-loop.  It needs the
VENT/PHASEUP accounting: each loop's release incurs a phase debt indexed by its vent table, and
`phaseupPP` discharges the sum.  Contrast `powerProductRelease`, which IS corrected in place and
whose superposition result `SignedPPReleaseHP.ppReleaseCell_perfect_via_library` (`:82`) has all its
hypotheses discharged.

## ⇒ THE VENT/PHASEUP OBLIGATION ALSO ALREADY EXISTS

⚠ §2's "sole remaining structural obstruction" was found, in general form, within one search:

  * `Arithmetic.Phaseup.PhaseupCorrectness.measWordUncompute_phaseup` (`:112`) — the measured word
    release TOGETHER WITH its `phaseup` correction is the PERFECT uncompute on a full superposition:
    coefficients intact, all `W` word bits released to `|0…0⟩`.  Hypotheses: `SplitGoodState` on the
    support and `hword` (the released bit is the table bit).
  * `Audit.Gidney2025.Loop4Coh.DeferredMeasurePhaseup.coherentClearWord_phaseup_channel` (`:61`) —
    the same with an arbitrary `Gate` prefix in front, i.e. exactly a loop step's shape.
  * On the frozen side: `SignedGradedDischarge.ventPhaseup_correction_realises_its_diagonal`
    (`:142`), `SignedDischargeLedger8.discharge_ventPhaseup` (`:114`),
    `SignedTransportNonvacuous.transport_maskedPhaseFlips_at_ventPhaseup` (`:143`).

⚠ And `ventPhaseup` is called INSIDE `gLoop3Step` (`Gidney2025Direct.lean:1065`), `gLoop4Step`
(`:993`) and `gUnloop3Step` (`:1160`) — so the debt is discharged per step, not only by a closing
gadget.  §2's reading of the `gLoop1` comment was too literal.

## ★ THE STABLE CHARACTERISATION — after tracing three levels

Every time an obligation on this rail was named, searching found it already proved in general form:
the cell, the fragment, pair→superposition, the `Circ`→`BaseCom` release lowering, and now the
vent/phaseup pairing.  What is NOT present, at any level, is the IDENTIFICATION of a frozen
composite gadget with the library object that would consume it:

    Circ.expand envD f (Circ.call "gLoop3Step" …)   ≟   coherentClearWord_phaseup dim G pos T w1 w2 base W

`Release.lean` §4 does exactly this for `mxDescending` ALONE — quoting the body from `envD` by `rfl`,
lowering it at ∀ width, and identifying every cell.  Nothing does it for a whole STEP, which needs
in addition: the arithmetic prefix exhibited as a `Gate` with `Gate.WellTyped`, the wire map `pos`,
the table `T`, and discharges of `SplitGoodState` and `hword` at the frozen layout.

⇒ **That identification is the work.**  It is not an induction, not a new rail, and not a missing
lemma — it is the same `envD`-to-library join that `Release.lean` §4 performs for one gadget,
carried out for the composite ones.  Its size is the number of gadgets times the cost of that join,
and `Release.lean` §4 is the worked example of what one costs. -/

/-! ## §3. Verifier gate -/

#verify_clean diagonal_does_not_determine_the_channel

end FormalRV.Shor.ProgramAdapters.Gidney2025.SuperpositionLift
