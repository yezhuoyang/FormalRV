/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest
  ═══════════════════════════════════════════════════════════════════════════════
  ★ CERTIFICATE tier.  **THE SEMANTIC CONTENT TEST FOR PARAMETER-ONLY OBLIGATIONS.**

  `GadgetSpecLedger` §6 records a content-free obligation by hand, and the only mechanical thing in
  its neighbourhood asks whether a spec is closable by `fun _ => rfl`.  That is a SYNTACTIC PROXY
  and it leaks in both directions:

  * it MISSES every obligation that needs a witness — an `∃`-statement is not `rfl`-closable, yet
    `MaskedPhaseFlipsPhaseFires` is still true of everything, because the prover supplies the table;
  * it MISSES every obligation that needs `omega` — `RunwayPiecesAdjacent` is a linear identity
    about `runwayPieceBase`, not a fact about any gadget.

  ## The test this module uses instead

  `GadgetSpecs`' header fixes the tier discipline: *"no `Circ`, no `Gate`, no `BaseCom`.  A
  specification of a gadget is a statement about MACHINE STATES (`Nat → Bool`)."*  So the obvious
  test — *exhibit a circuit that FAILS the spec* — is **not implementable at this tier**: there is
  no circuit to exhibit, and a "does it mention a circuit?" guard has no signal, because the module
  is circuit-free by construction.  The test has to be pushed onto the only things a spec at this
  tier can see, its parameters:

      **NAME A PARAMETER TUPLE THAT FAILS IT.**

  That yields a classification of every `def _ : Prop` in the spec column, decided by where a
  machine state appears:

  | class | machine state | who can falsify it |
  |---|---|---|
  | **A** | an ARGUMENT (`f g : Nat → Bool`) | a GADGET — its output supplies `g` |
  | **B** | bound INSIDE the body | nobody, but it constrains a class-A RELATION (legitimate anti-vacuity) |
  | **C** | absent entirely | only the PARAMETERS |

  Measured over `GadgetSpecs`, `GadgetSpecLedger`, `IQFTStageSpec`, `Spec` and `Chain`:
  **38 mention a circuit, 24 are class A, 19 are class B, and 53 are class C.**

  A class-C obligation is sound only if some parameter tuple fails it.  If none does, it is a
  tautology occupying a spec slot, and no environment — correct or broken — can ever be rejected by
  it.  §2/§3 adjudicate `GadgetSpecs` and `GadgetSpecLedger`; §5 adjudicates `Spec` and `Chain`.
  There is no third state, and that is the point.

  ## ⚠ THE FINDING: THREE OF FIVE REPAIRS INHERITED THE DISEASE

  `badSpecs` records `RelocUsesHighScratch` as content-free and cites
  `RelocHighScratchIsOutsideTheAddend` as its repair.  **The repair is content-free too** (§2.6),
  and so is the repair's own non-vacuity clause (§2.7).  Of the five repairs this column wrote,
  THREE are content-free and TWO are sound — the table records both, because an audit that only
  reports hits is not an audit:

  | broken obligation (in `badSpecs`) | its "repair" | verdict on the repair |
  |---|---|---|
  | `RelocUsesHighScratch` | `RelocHighScratchIsOutsideTheAddend` | CONTENT-FREE (§2.6) |
  | — | `RelocHighScratchRulesOutInsideTheBand` | CONTENT-FREE (§2.7) |
  | `MaskedPhaseFlipsNeedsPhaseClause` | `MaskedPhaseFlipsPhaseFires` | CONTENT-FREE (§2.12) |
  | `MeasuredLegSpec` (prover-chosen) | `MeasuredLegClearsItsWire` | ⚠ **NOT a defect** — see below |
  | `ControlDisciplineIrrelevant` (RETIRED) | `ControlDisciplineIrrelevantOfRuns` | ⚠ **NOT a defect** — see below |

  ⇒ recording a spec as bad and writing a replacement is not evidence the replacement is better.
  The replacement needs the same test, and until this module none was applied to it.

  ## ⚠★★★★★★ THE SHARPENED RULE — CHECK THE DISCHARGE, NOT THE SHAPE

  **A free higher-order parameter is NOT by itself a defect.**  An obligation whose shape admits a
  trivialising instantiation is defective only when the repo's ACTUAL discharge is that trivial one.
  This module got that wrong twice before it was caught, and both corrections are recorded here
  rather than quietly edited away:

  * `ControlDisciplineIrrelevantOfRuns` — §2.9 proves `r₁ := r₂` discharges it, which is true and
    which is NOT the whole story: `GriffithsNiu.controlDisciplineIrrelevantOfRuns_discharged`
    (`GriffithsNiu.lean:94-116`, kernel-clean) discharges it at **two genuinely distinct runs** —
    the coherent `liftedTwoRegQFT` against the semi-classical `semiClassicalTwoRegIQFT`, welded by
    the Born bridge.  That is the semi-classical ≡ coherent QFT equivalence, i.e. real content.
    ⇒ this obligation is **sound**; §2.9 records only that its shape is permissive.
  * `MeasuredLegClearsItsWire` — §2.8 proves `post := fun _ => True` discharges it, and
    `CertInstances.lean:4554` ALREADY proves `¬ (∀ A post act, MeasuredLegClearsItsWire post act)`:
    the repo shipped the negative control before this module existed.  ⇒ sound; only the shape is
    permissive.  I filed it as content-free without grepping the discharge — the exact error this
    rule exists to stop.
  * `IQFTStageSpec.ReadIndexIsBitReversed` — its `idx` is a free function, but
    `ReadIndexMap.readIndex_unique` proves any `idx` satisfying it agrees with `readIndexMap` on
    `[0, a+b)`.  The obligation PINS the map.  A characterisation + uniqueness pair is correct
    design, not a prover-chosen defect.

  ⇒ before calling an obligation prover-chosen, `grep` its discharge and read it.  The shape is a
  reason to look; the discharge is the verdict.

  ## ⚠ THREE CLAIMS ARE REFUTED HERE

  * `MaskedPhaseFlipsPhaseFires` (`GadgetSpecLedger` §2a) says it "is FALSE of a gadget whose table
    lookup returns `0` everywhere — which is the defect this repo shipped".  §2.12 proves it at
    EVERY parameter tuple, so it is false of nothing: `tbit` is existentially quantified, the prover
    picks the table, and the shipped table never enters.
  * `RelocHighScratchRulesOutInsideTheBand` (`GadgetSpecs` §15) says "unlike the original it
    distinguishes a correct layout from a broken one".  §2.7 proves it at every tuple.
  * ★ `e_gRunwayAdd.frame` asserted that consecutive runway pieces "SHARE ONE WIRE — the carry
    hand-off", and that "a spec asserting strict disjointness would be FALSE", marked
    `.discharged`.  §2a MEASURES the shipped object: the pieces are DISJOINT and exactly adjacent.

  ## What this module does NOT claim

  A `LIVE` verdict says the obligation excludes SOME parameter tuple.  It does not say the
  obligation is strong, and it does not say the shipped environment is anywhere near the excluded
  region — §3 records the refuting tuple so that can be judged.  Class-C obligations are LAYOUT AND
  ARITHMETIC PRECONDITIONS at best; none of them constrains what a gadget computes.  That is class
  A's job, and `GadgetAntiVacuityArith` / `GadgetAntiVacuityChannel` are where the circuit-level
  anti-vacuity actually lives.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecLedger
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain
import FormalRV.Shor.Program.GE2021IdealQFT
import FormalRV.Shor.Program.GidneyWeld
import FormalRV.Verifier.ProofGate
import Mathlib.Tactic.Ring

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest

open GadgetSpecs GadgetSpecLedger

universe u

/-! ## §1. THE TEST -/

/-- A parameter-only obligation is **LIVE** when some parameter tuple FAILS it: it really does
exclude something. -/
def Live {P : Sort u} (S : P → Prop) : Prop := ∃ p, ¬ S p

/-- …and **CONTENT-FREE** when every tuple satisfies it.  No environment, correct or broken, can be
rejected by such an obligation. -/
def ContentFree {P : Sort u} (S : P → Prop) : Prop := ∀ p, S p

/-- The two verdicts are exclusive — so "adjudicated" is a real status, not a label. -/
theorem contentFree_not_live {P : Sort u} (S : P → Prop) : ContentFree S → ¬ Live S :=
  fun h ⟨p, hp⟩ => hp (h p)

/-- …and every obligation is adjudicated into exactly one of them: there is no third state. -/
theorem live_or_contentFree {P : Sort u} (S : P → Prop) : Live S ∨ ContentFree S := by
  by_cases h : ∀ p, S p
  · exact Or.inr h
  · exact Or.inl (by push_neg at h; exact h)

/-! ## §2. CONTENT-FREE VERDICTS — true at EVERY parameter tuple

Each of these occupies a slot in the gadget spec column while excluding nothing. -/

/-- §2.1 — a linear identity about `cuccaroTriple`'s own definition. -/
theorem cuccaroTriplesOverlap_is_content_free : ContentFree CuccaroTriplesOverlap := by
  intro q k; simp [cuccaroTriple]; omega

/-- §2.2 — literally `x ≥ x`.  Already in `badSpecs`; reproved here under the uniform test. -/
theorem relocUsesHighScratch_is_content_free :
    ContentFree (fun p : Nat × Nat => RelocUsesHighScratch p.1 p.2) := by
  intro p; unfold RelocUsesHighScratch; omega

/-- §2.3 — a linear identity about `runwayPieceBase`'s own definition. -/
theorem runwayPiecesAdjacent_is_content_free :
    ContentFree (fun p : Nat × Nat => RunwayPiecesAdjacent p.1 p.2) := by
  intro p q; simp [runwayPieceBase]; ring

/-- §2.4 — `⌈bits/gSep⌉ > 0` whenever `bits, gSep > 0`.  Pure `Nat` division.

⚠ `GadgetAntiVacuityArith` §2 already records that this obligation "does not rule out the
identity".  It is weaker than that: it never guarded anything, because no `(bits, gSep)` fails it. -/
theorem runwayHasAPiece_is_content_free :
    ContentFree (fun p : Nat × Nat => RunwayHasAPiece p.1 p.2) := by
  rintro p hg hb; exact Nat.div_pos (by omega) hg

/-- §2.5 — restates `mulAccStepConst`'s definition.  Already in `badSpecs`. -/
theorem mulAccUsesShiftedConstant_is_content_free :
    ContentFree (fun p : Nat × Nat => MulAccUsesShiftedConstant p.1 p.2) := by
  intro p i; rfl

/-- §2.6 — ★ **THE REPAIR OF A CONTENT-FREE OBLIGATION IS ITSELF CONTENT-FREE.**
`i < n → addBase + n ≠ addBase + i` is `i < n → n ≠ i`. -/
theorem relocHighScratchIsOutsideTheAddend_is_content_free :
    ContentFree (fun p : Nat × Nat => RelocHighScratchIsOutsideTheAddend p.1 p.2) := by
  rintro p i hi; omega

/-- §2.7 — ★ and so is the repair's own NON-VACUITY clause.  Its docstring claims it
"distinguishes a correct layout from a broken one"; it distinguishes nothing. -/
theorem relocHighScratchRulesOutInsideTheBand_is_content_free :
    ContentFree (fun p : Nat × Nat => RelocHighScratchRulesOutInsideTheBand p.1 p.2) := by
  rintro p hn h; exact absurd (h 0 hn) (by omega)

/-- §2.8 — ⚠ **THE SHAPE IS PERMISSIVE, BUT THE OBLIGATION IS SOUND.**  `post := fun _ => True`
discharges it for every `act` — that is all this theorem records.

⚠ **NOT a defect.**  `CertInstances.lean:4554` already proves
`¬ (∀ A post act, MeasuredLegClearsItsWire post act)`, i.e. the repo ships the negative control
showing some `(post, act)` FAILS it, and `:4541-4549` discharges it at a real invariant.  An earlier
revision of this module filed it as content-free; that was WRONG and is retracted in the header. -/
theorem measuredLegClearsItsWire_admits_the_trivial_choice (A : Type) :
    ContentFree (fun act : A → A => MeasuredLegClearsItsWire (fun _ => True) act) := by
  intro act a _; trivial

/-- §2.9 — ⚠ **THE SHAPE IS PERMISSIVE, BUT THE OBLIGATION IS SOUND.**  Both runs are free
parameters, so `r₁ := r₂` discharges it — that is what this theorem records, and it is all it
records.

⚠ **DO NOT READ THIS AS A DEFECT.**  `GriffithsNiu.controlDisciplineIrrelevantOfRuns_discharged`
(`GriffithsNiu.lean:94-116`, kernel-clean) discharges the SAME obligation at two genuinely distinct
runs — the coherent `liftedTwoRegQFT` against the semi-classical `semiClassicalTwoRegIQFT`, joined
by the Born bridge — which is the semi-classical ≡ coherent QFT equivalence.  An earlier revision of
this module listed it as a "repair that inherited the disease"; that was WRONG and is retracted in
the header.  The lesson is the sharpened rule: check the discharge, not the shape. -/
theorem controlDisciplineIrrelevantOfRuns_admits_the_trivial_choice
    (S : Type) (k : Nat) (dist : S → Fin (2 ^ k) → Real) :
    ContentFree (fun r : S => ControlDisciplineIrrelevantOfRuns k dist r r) := by
  intro r x; rfl

/-- §2.10 — a closed `Prop` with no parameters at all; its own docstring says it is "deliberately
abstract — nothing about `Circ`". -/
theorem diagonalityAlone_is_content_free : DiagonalityAloneDoesNotDetermineTheGadget :=
  ⟨⟨id, fun _ => 0⟩, ⟨id, fun _ => 1⟩, fun _ => rfl, fun _ => rfl,
   fun h => absurd (congrFun h (fun _ => true)) (by norm_num)⟩

/-- §2.11 — with every table bit clear the accumulated angle is `0`, by construction of
`MaskedPhaseFlipsAngle`.  A fact about the spec's own helper. -/
theorem maskedPhaseFlipsSilentOnClearTable_is_content_free :
    ContentFree (fun p : Nat × Nat × Nat =>
      MaskedPhaseFlipsSilentOnClearTable p.1 p.2.1 p.2.2) := by
  rintro ⟨kH, pL, pH⟩ f nL
  induction nL with
  | zero => rfl
  | succ n ih =>
    show MaskedPhaseFlipsAngle kH pL pH (fun _ _ => false) f n + _ = 0
    rw [ih]
    have h : ∀ m, mpfRowAngle pL pH (fun _ _ => false) f n m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ k ihk =>
        show mpfRowAngle pL pH _ _ n k + _ = 0
        rw [ihk]; simp [mpfStepAngle]
    rw [h]; ring

/-- §2.12 — ★ **THE EXISTENTIAL ESCAPE, REFUTED AT ITS OWN DOCSTRING.**

`MaskedPhaseFlipsPhaseFires` is documented as an existence claim that "cannot be closed by `rfl`,
and is FALSE of a gadget whose table lookup returns `0` everywhere — which is the defect this repo
shipped".  Both halves of that are true of the STATEMENT and neither rescues it: `tbit` is
existentially quantified, so the prover supplies an all-ones table and the SHIPPED table never
enters.  The obligation holds at every parameter tuple, hence is false of no gadget whatsoever. -/
theorem maskedPhaseFlipsPhaseFires_is_content_free :
    ContentFree (fun p : Nat × Nat × Nat × Nat =>
      MaskedPhaseFlipsPhaseFires p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨kL, kH, pL, pH⟩
  refine ⟨fun _ _ => true, fun _ => true, ?_⟩
  have hrow : ∀ mL n, mpfRowAngle pL pH (fun _ _ => true) (fun _ => true) mL n
      = (n : Real) * Real.pi := by
    intro mL n; induction n with
    | zero => simp [mpfRowAngle]
    | succ k ih =>
      show mpfRowAngle pL pH _ _ mL k + mpfStepAngle pL pH _ _ mL k = _
      rw [ih]; simp [mpfStepAngle]; ring
  have hang : ∀ m, MaskedPhaseFlipsAngle kH pL pH (fun _ _ => true) (fun _ => true) m
      = (m : Real) * ((2 ^ kH : Nat) : Real) * Real.pi := by
    intro m; induction m with
    | zero => simp [MaskedPhaseFlipsAngle]
    | succ k ih =>
      show MaskedPhaseFlipsAngle kH pL pH _ _ k + mpfRowAngle pL pH _ _ k (2 ^ kH) = _
      rw [ih, hrow]; push_cast; ring
  rw [hang]
  have h1 : (0:Real) < ((2 ^ kL : Nat) : Real) := by positivity
  have h2 : (0:Real) < ((2 ^ kH : Nat) : Real) := by positivity
  have := Real.pi_pos
  positivity

/-- §2.13 — the SPAN clause added alongside `RunwayPiecesAdjacent`.  It is the CORRECT fact — the
clause it replaces asserted the opposite and was recorded as discharged — and it is STILL
content-free, because at this tier it is arithmetic about `runwayPieceBase`.

⚠ Recorded as content-free deliberately: being TRUE and being a SPEC are different properties, and
the whole point of this module is that the ledger stopped distinguishing them.  The statement with
real content is the circuit-level support computation in §2a. -/
theorem runwayPiecesDoNotOverlap_is_content_free :
    ContentFree (fun p : Nat × Nat => RunwayPiecesDoNotOverlap p.1 p.2) := by
  rintro p q; simp only [RunwayPiecesDoNotOverlap, runwayPieceBase]; ring_nf; omega

/-! ### §2a. ★ THE CIRCUIT-LEVEL FACT THE PARAMETER TIER CANNOT STATE

`e_gRunwayAdd.frame` asserted that consecutive runway pieces "SHARE ONE WIRE — the carry hand-off",
and that "a spec asserting strict disjointness would be FALSE".  It was marked `.discharged`, citing
`RunwayPiecesAdjacent` — which only ever gave the STRIDE, never the SPAN, so it could not support
the claim in either direction.

MEASURED on the SHIPPED object: `cuccaroAdder n q` spans `q … q+2n`, i.e. `2n+1` wires and not
`2n+2`, because its chains use the triples `(q+2k, q+2k+1, q+2k+2)` for `k < n` and the top wire is
`q+2(n-1)+2`.  At stride `2*pieceLen+1` the pieces therefore TILE with no overlap.  There is no
carry hand-off between pieces, and that independence is exactly what makes the runway addition
constant-depth.

⚠ `#guard` is Lean's compiled evaluator: it creates no declaration, is invisible to `#verify_clean`,
and is EVIDENCE, not proof — the same status `GadgetSpecLedger` §7a gives its own guards.  A `by rfl`
proof is not available: `List.mergeSort` is well-founded recursion and does not reduce
definitionally. -/

open FormalRV.Shor.Program FormalRV.Shor.Program.GateLang

/-- The wire support of an instantiated gadget body, de-duplicated and sorted. -/
private def wireSupport (fuel : Nat) (c : Circ) : List Nat :=
  ((GidneyWeld.flatC GidneyPrograms.arrs []
      (Circ.instantiate GE2021IdealQFT.idealEnv GidneyPrograms.arrs fuel [] c)).flatMap
    (fun i => match i with
      | .X q => [q] | .CX a b => [a, b] | .CCX a b c => [a, b, c]
      | .mz q => [q] | .meas q => [q] | .H q => [q] | .Rz q _ => [q]
      | _ => [])).eraseDups.mergeSort (· ≤ ·)

-- ⚠ THE EXPORT IS NON-EMPTY. Under-fuelling `Circ.instantiate` is SILENT (at fuel 0 it is the
-- identity), and an empty export would make every guard below vacuously true.
#guard wireSupport 12 (Circ.call "cuccaroAdder" [.lit 2, .lit 0] MapExpr.idM) ≠ []

-- Piece 0 spans `2*pieceLen+1 = 5` wires, NOT the `2*pieceLen+2 = 6` the old docstring claimed.
#guard wireSupport 12 (Circ.call "cuccaroAdder" [.lit 2, .lit 0] MapExpr.idM) = [0, 1, 2, 3, 4]

-- Piece 1, at stride `2*pieceLen+1 = 5`, starts exactly one above where piece 0 ends.
#guard wireSupport 12 (Circ.call "cuccaroAdder" [.lit 2, .lit 5] MapExpr.idM) = [5, 6, 7, 8, 9]

-- ★ THE REFUTATION: the two supports do not intersect. There is no shared carry wire.
#guard (wireSupport 12 (Circ.call "cuccaroAdder" [.lit 2, .lit 0] MapExpr.idM)).inter
         (wireSupport 12 (Circ.call "cuccaroAdder" [.lit 2, .lit 5] MapExpr.idM)) = []

-- ★ …so the two-piece runway touches `2 * 5 = 10` distinct wires, not the 9 an overlap would give.
#guard (wireSupport 14 (Circ.call "gRunwayAdd" [.lit 4, .lit 2, .lit 2, .lit 0] MapExpr.idM)).length = 10

/-! ## §3. LIVE VERDICTS — the refuting parameter tuple, named

These are genuine LAYOUT and ARITHMETIC PRECONDITIONS: a wrong environment fails them.  They still
say nothing about what a gadget computes. -/

/-- §3.1 — fails when two Cuccaro wires coincide. -/
theorem cuccaroDistinct_fails_at_3_3_7 : ¬ CuccaroDistinct 3 3 7 := by
  simp [CuccaroDistinct]

/-- §3.2 — fails when the control sits inside the addend band. -/
theorem prepMaskedDisjoint_fails_at_5_5_3 : ¬ PrepMaskedDisjoint 5 5 3 := by
  intro h; exact absurd (h 0 (by norm_num)) (by norm_num)

/-- §3.3 — fails when the constant has no inverse mod `2^bits`. -/
theorem mulInPlaceNeedsInverse_fails_at_2_2_4 : ¬ MulInPlaceNeedsInverse 2 2 4 := by
  simp [MulInPlaceNeedsInverse]

/-- §3.4 — fails at even `N`, where no inverse mod `2^bits` exists. -/
theorem cinvExists_fails_at_3_2 : ¬ cinvExists 3 2 := by
  rintro ⟨c, hc⟩; norm_num at hc; omega

/-- §3.5 — fails when the window's source and target bands coincide.

⚠ The refuting tuple is DEGENERATE (all bases zero).  This obligation is live, but the shipped
environment is far from the excluded region, so it is doing very little work. -/
theorem copyWindowDisjoint_fails_at_2_0_0_0 : ¬ CopyWindowDisjoint 2 0 0 0 := by
  intro h; exact absurd (h 0 0 (by norm_num) (by norm_num)) (by simp [copySrc, copyTgt])

/-! ### §3a. The same five, under the uniform `Live` test. -/

theorem cuccaroDistinct_is_live :
    Live (fun p : Nat × Nat × Nat => CuccaroDistinct p.1 p.2.1 p.2.2) :=
  ⟨(3, 3, 7), cuccaroDistinct_fails_at_3_3_7⟩

theorem prepMaskedDisjoint_is_live :
    Live (fun p : Nat × Nat × Nat => PrepMaskedDisjoint p.1 p.2.1 p.2.2) :=
  ⟨(5, 5, 3), prepMaskedDisjoint_fails_at_5_5_3⟩

theorem mulInPlaceNeedsInverse_is_live :
    Live (fun p : Nat × Nat × Nat => MulInPlaceNeedsInverse p.1 p.2.1 p.2.2) :=
  ⟨(2, 2, 4), mulInPlaceNeedsInverse_fails_at_2_2_4⟩

theorem cinvExists_is_live : Live (fun p : Nat × Nat => cinvExists p.1 p.2) :=
  ⟨(3, 2), cinvExists_fails_at_3_2⟩

theorem copyWindowDisjoint_is_live :
    Live (fun p : Nat × Nat × Nat × Nat => CopyWindowDisjoint p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  ⟨(2, 0, 0, 0), copyWindowDisjoint_fails_at_2_0_0_0⟩

/-! ## §4. THE CONTRADICTED DOCSTRINGS, as standalone statements

Stated separately so they cannot be lost in a docstring edit. -/

/-- ★ `MaskedPhaseFlipsPhaseFires` is claimed to be FALSE of a zero-table gadget.  It is true at
every parameter tuple, so it is false of NO gadget. -/
theorem maskedPhaseFlipsPhaseFires_is_false_of_nothing :
    ∀ kL kH ppLow ppHigh, MaskedPhaseFlipsPhaseFires kL kH ppLow ppHigh :=
  fun kL kH pL pH => maskedPhaseFlipsPhaseFires_is_content_free (kL, kH, pL, pH)

/-- ★ `RelocHighScratchRulesOutInsideTheBand` is claimed to "distinguish a correct layout from a
broken one".  It holds of every layout. -/
theorem relocHighScratchRulesOutInsideTheBand_distinguishes_nothing :
    ∀ n addBase, RelocHighScratchRulesOutInsideTheBand n addBase :=
  fun n a => relocHighScratchRulesOutInsideTheBand_is_content_free (n, a)

/-! ## §5. THE OTHER TWO SPEC MODULES — `Spec.lean` and `Chain.lean`

§2–§4 adjudicate `GadgetSpecs` and `GadgetSpecLedger`.  These are the parameter-only obligations of
the READ column, proved under the same test.

⚠ **TWO KINDS LIVE HERE AND THEY MUST NOT BE CONFLATED.**

* A **NEGATIVE CONTROL** of the form `¬ Spec <degenerate argument>` is SUPPOSED to be universally
  true — that is what makes it a control.  Recording it as "content-free" would be a category
  error.  The only criticism available is presentational: writing it as a PARAMETERISED `def`
  advertises a dependence on parameters that its extension does not have.  §5b are these.
* An **OBLIGATION** presented as constraining the read is fatal if universally true.  §5a are these,
  and `CircuitControlTargetDistinct` is the one that matters: it is one of the three
  circuit ↔ schedule BRIDGE obligations, and `expWire` cancels from both sides of its disequality,
  so it holds at every `(expWire, lo, hi)` and bridges nothing. -/

open Spec in
/-! ### §5a. OBLIGATIONS that constrain nothing -/

/-- §5.1 — ★ **A BRIDGE OBLIGATION THAT DOES NOT BRIDGE.**  `expWire` cancels, leaving `t < hi →
t ≠ hi`. -/
theorem circuitControlTargetDistinct_is_content_free :
    ContentFree (fun p : Nat × Nat × Nat => Chain.CircuitControlTargetDistinct p.1 p.2.1 p.2.2) := by
  rintro p t _ h; omega

/-- §5.2 — holds at EVERY `ReadSchedule`: `m < numMults` and `i < wExp` already force
`m*wExp + i < numMults*wExp`, so the obligation restates `LadderPairs`' own bounds. -/
theorem respectsBlocks_is_content_free :
    ContentFree (fun s : Spec.ReadSchedule => Spec.RespectsBlocks s) := by
  rintro s m i t ⟨hi, hm, _, _⟩
  simp only [Spec.ReadSchedule.globalIdx, Spec.ReadSchedule.nExp]
  calc m * s.wExp + i < m * s.wExp + s.wExp := by omega
    _ = (m + 1) * s.wExp := by ring
    _ ≤ s.numMults * s.wExp := Nat.mul_le_mul_right _ (by omega)

/-- §5.3 — holds at EVERY `ReadSchedule`, by `m := g / wExp`, `i := g % wExp`.

⚠ Its docstring says "a read that silently skipped a group would satisfy every bound above; this is
what rules that out".  It rules out nothing: no schedule fails it, including `wExp = 0`, where
`nExp = 0` makes it vacuous. -/
theorem coversExponent_is_content_free :
    ContentFree (fun s : Spec.ReadSchedule => Spec.CoversExponent s) := by
  intro s g hg
  simp only [Spec.ReadSchedule.nExp] at hg
  have hw : 0 < s.wExp := by
    rcases Nat.eq_zero_or_pos s.wExp with h | h
    · rw [h, Nat.mul_zero] at hg; omega
    · exact h
  refine ⟨g / s.wExp, g % s.wExp, ?_, Nat.mod_lt _ hw, ?_⟩
  · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
  · simp only [Spec.ReadSchedule.globalIdx]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod g s.wExp

/-! ### §5b. NEGATIVE CONTROLS — universally true BY DESIGN

These are correct as controls.  They are recorded here only so that the census cannot count them as
outstanding work, and so that no future reader mistakes their universality for a defect. -/

/-- §5.4 — a control: the off-by-one index never satisfies `EmittedPhaseIsIQFT`. -/
theorem emittedPhaseRulesOutOffByOne_is_a_control :
    ContentFree (fun g : Nat => Chain.EmittedPhaseRulesOutOffByOne g) := by
  intro g h; exact absurd h.1 (by omega)

/-- §5.5 — a control: at `t := hi` the inclusive bound collapses, so its negation is a tautology. -/
theorem controlTargetRulesOutInclusiveBound_is_a_control :
    ContentFree (fun p : Nat × Nat => Chain.ControlTargetRulesOutInclusiveBound p.1 p.2) := by
  rintro p h; exact absurd (h p.2 le_rfl) (by omega)

/-- §5.6 — a control: a fold that FLIPS wire `w` fails `LadderFoldMatchesSchedule`'s first clause. -/
theorem ladderFoldRulesOutPermuting_is_a_control :
    ContentFree (fun p : Nat × Real × Real =>
      Chain.LadderFoldRulesOutPermuting p.1 p.2.1 p.2.2) := by
  rintro p h
  have := congrFun (h.1 (fun _ => false)) p.1
  simp at this

/-- §5.7 — a control: `emits := True` cannot match `LadderPairs`, which fails at
`t := globalIdx m i`. -/
theorem emitsExactlyRulesOutEverything_is_a_control :
    ContentFree (fun s : Spec.ReadSchedule => Chain.EmitsExactlyRulesOutEverything s) := by
  intro s h
  have := (h 0 0 (s.globalIdx 0 0)).mp trivial
  exact absurd this.2.2.2 (by omega)

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.contentFree_not_live
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.live_or_contentFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.cuccaroTriplesOverlap_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.runwayPiecesAdjacent_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.runwayHasAPiece_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.runwayPiecesDoNotOverlap_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.relocHighScratchIsOutsideTheAddend_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.relocHighScratchRulesOutInsideTheBand_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.measuredLegClearsItsWire_admits_the_trivial_choice
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.controlDisciplineIrrelevantOfRuns_admits_the_trivial_choice
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.maskedPhaseFlipsSilentOnClearTable_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.maskedPhaseFlipsPhaseFires_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.maskedPhaseFlipsPhaseFires_is_false_of_nothing
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.relocHighScratchRulesOutInsideTheBand_distinguishes_nothing
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.cuccaroDistinct_is_live
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.copyWindowDisjoint_is_live

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.circuitControlTargetDistinct_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.respectsBlocks_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.coversExponent_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.emittedPhaseRulesOutOffByOne_is_a_control
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.controlTargetRulesOutInclusiveBound_is_a_control
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.ladderFoldRulesOutPermuting_is_a_control
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.emitsExactlyRulesOutEverything_is_a_control
