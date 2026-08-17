/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest
  ═══════════════════════════════════════════════════════════════════════════════
  ★ CERTIFICATE tier.  **THE SEMANTIC CONTENT TEST FOR PARAMETER-ONLY OBLIGATIONS.**

  `GadgetSpecLedger` §6 detects a content-free obligation by asking whether it is closable by
  `fun _ => rfl`.  That is a SYNTACTIC PROXY and it leaks in both directions:

  * it MISSES every obligation that needs a witness — an `∃`-statement is not `rfl`-closable, yet
    `MaskedPhaseFlipsPhaseFires` is still true of everything, because the prover supplies the table;
  * it MISSES every obligation that needs `omega` — `RunwayPiecesAdjacent` is a linear identity
    about `runwayPieceBase`, not a fact about any gadget.

  ## The test this module uses instead

  `GadgetSpecs`' header fixes the tier discipline: *"no `Circ`, no `Gate`, no `BaseCom`.  A
  specification of a gadget is a statement about MACHINE STATES (`Nat → Bool`)."*  So the handoff's
  proposed test — *exhibit a circuit that FAILS the spec* — is **not implementable at this tier**:
  there is no circuit to exhibit.  The test has to be pushed onto the only things a spec at this
  tier can see, its parameters:

      **NAME A PARAMETER TUPLE THAT FAILS IT.**

  That yields a three-way classification of every `def _ : Prop` in the spec column, decided by
  where a machine state appears:

  | class | machine state | who can falsify it |
  |---|---|---|
  | **A** | an ARGUMENT (`f g : Nat → Bool`) | a GADGET — its output supplies `g` |
  | **B** | bound INSIDE the body | nobody, but it constrains a class-A RELATION (legitimate anti-vacuity) |
  | **C** | absent entirely | only the PARAMETERS |

  Measured over `GadgetSpecs`, `GadgetSpecLedger`, `IQFTStageSpec`, `Spec` and `Chain`:
  **38 mention a circuit, 24 are class A, 19 are class B, and 53 are class C.**

  A class-C obligation is sound only if some parameter tuple fails it.  If none does, it is a
  tautology occupying a spec slot, and no environment — correct or broken — can ever be rejected by
  it.  §2 and §3 adjudicate; there is no third state, and that is the point.

  ## ⚠ THE FINDING: THE REPAIRS INHERITED THE DISEASE

  `badSpecs` records `RelocUsesHighScratch` as content-free and cites
  `RelocHighScratchIsOutsideTheAddend` as its repair.  **The repair is content-free too** (§2.6),
  and so is the repair's own non-vacuity clause (§2.7).  The same happened three more times:

  | broken obligation (in `badSpecs`) | its "repair" | verdict on the repair |
  |---|---|---|
  | `RelocUsesHighScratch` | `RelocHighScratchIsOutsideTheAddend` | CONTENT-FREE (§2.6) |
  | — | `RelocHighScratchRulesOutInsideTheBand` | CONTENT-FREE (§2.7) |
  | `MaskedPhaseFlipsNeedsPhaseClause` | `MaskedPhaseFlipsPhaseFires` | CONTENT-FREE (§2.12) |
  | `MeasuredLegSpec` (prover-chosen) | `MeasuredLegClearsItsWire` | PROVER-CHOSEN (§2.8) |
  | `ControlDisciplineIrrelevant` (prover-chosen) | `ControlDisciplineIrrelevantOfRuns` | PROVER-CHOSEN (§2.9) |

  ⇒ recording a spec as bad and writing a replacement is not evidence the replacement is better.
  The replacement needs the same test, and until this module none was applied to it.

  ## ⚠ TWO DOCSTRINGS ARE REFUTED HERE

  * `MaskedPhaseFlipsPhaseFires` (`GadgetSpecLedger:268-273`) says it "is FALSE of a gadget whose
    table lookup returns `0` everywhere — which is the defect this repo shipped".  §2.12 proves it
    at EVERY parameter tuple, so it is false of nothing.  `tbit` is existentially quantified: the
    prover picks the table and the shipped table never enters.
  * `RelocHighScratchRulesOutInsideTheBand` (`GadgetSpecs:479-482`) says "unlike the original it
    distinguishes a correct layout from a broken one".  §2.7 proves it at every tuple.

  ## What this module does NOT claim

  A `LIVE` verdict says the obligation excludes SOME parameter tuple.  It does not say the
  obligation is strong, and it does not say the shipped environment is anywhere near the excluded
  region — §3 records the refuting tuple so that can be judged.  Class-C obligations are LAYOUT AND
  ARITHMETIC PRECONDITIONS at best; none of them constrains what a gadget computes.  That is class
  A's job, and `GadgetAntiVacuityArith` / `GadgetAntiVacuityChannel` are where the circuit-level
  anti-vacuity actually lives.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecLedger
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

/-- …and an obligation with an inhabited parameter type is adjudicated into exactly one of them. -/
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

/-- §2.8 — **PROVER-CHOSEN.**  `post` is a free parameter, so `post := fun _ => True` discharges
the obligation for EVERY `act`.  This is the repair of `Chain.MeasuredLegSpec`, which `badSpecs`
already records as prover-chosen. -/
theorem measuredLegClearsItsWire_is_prover_chosen (A : Type) :
    ContentFree (fun act : A → A => MeasuredLegClearsItsWire (fun _ => True) act) := by
  intro act a _; trivial

/-- §2.9 — **PROVER-CHOSEN.**  Both runs are free parameters, so `r₁ := r₂` discharges it.  This is
the repair of `Spec.ControlDisciplineIrrelevant`, which `badSpecs` already records as
prover-chosen — the "one observable applied to TWO runs" restructuring did not fix that. -/
theorem controlDisciplineIrrelevantOfRuns_is_prover_chosen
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

These are the two places where an obligation's prose asserts the opposite of what the obligation
says.  Stated separately so they cannot be lost in a docstring edit. -/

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

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.contentFree_not_live
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.cuccaroTriplesOverlap_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.runwayPiecesAdjacent_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.runwayHasAPiece_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.relocHighScratchIsOutsideTheAddend_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.relocHighScratchRulesOutInsideTheBand_is_content_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.measuredLegClearsItsWire_is_prover_chosen
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest.controlDisciplineIrrelevantOfRuns_is_prover_chosen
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
