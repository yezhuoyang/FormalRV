/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.SeamParameterMismatch
  ════════════════════════════════════════════════════════════════
  ⚠★★★★★★ **DEFECT REGISTER — THE CAPSTONE'S TWO HALVES DESCRIBE DIFFERENT PROBLEM INSTANCES.**

  `Seam/RouteBCapstone.ge2021_program_record_band_success`, and therefore
  `Seam/FrozenChannelSeam` and `Seam/SeamDisagreement` which extend it, relate

  * a CIRCUIT-side quantity — `recycledRealGoodMass S wEmax wMmax cm rest N nWin …`, whose good
    controls live in `Fin (2 ^ kctrl S wEmax)` — to
  * a PROGRAM-side quantity — `∑ x ∈ Good, progBandDist … 500 6 …`, whose outcomes live in
    `Fin (2 ^ 6)`, the frozen program's record band —

  through a reference `Q : Fin (2 ^ 6) → ℝ` that is a FREE PARAMETER, constrained by nothing.

  This module proves the three facts that make that a defect rather than a generality.

  ## §1–§2  THE INSTANCES ARE DIFFERENT

  The frozen program's shipped environment `fullEnvG` is `N = 15`, `bits = 6` — a toy.  The only
  `EHWeldSetting` in the repo for which `EHNoWrap` is proved is
  `EHResourcePhysNonvacuous.witnessS`, at `N = 3599`, `bits = 414`.  `15 ≠ 3599`, by `rfl` on both
  sides.  Nothing in the repo relates them.

  ## §3  THE WIDTHS ARE DIFFERENT, SO THE GOOD SETS ARE TYPE-DISJOINT

  `kctrl witnessS 9 = 12` (`BandDefectAtWitness.kctrl_witnessS`) while the record band is `6` wide
  (`RecordBandSeam.ge2021_record_band_values`).  So the circuit's good controls are a
  `Finset (Fin (2 ^ 12))` and the seam's `Good` is a `Finset (Fin (2 ^ 6))` — different types, with
  no map between them anywhere in the repo.

  ## §4  ⚠ AND THAT MAKES THE SEAM HYPOTHESIS COLLAPSIBLE

  Because `Q` is free, it may be instantiated to the program's own band distribution.  At `Q := P`
  and `δ := 0` the disagreement bound is discharged for free, and the remaining hypothesis `hQ` is —
  modulo the already-proved Route-B floor — the conclusion itself.  §4 proves exactly that.

  ⇒ **The capstone has no content until `Q` is independently characterised at MATCHED parameters.**
  That is the real remaining obligation on the seam side, and §5 names it.

  ⚠ SCOPE.  None of this makes the capstone FALSE — it is a correct implication, and its hypotheses
  are satisfiable.  What §4 shows is that one satisfying instantiation is circular, so "the seam is
  one scalar away" must not be read as "the seam is nearly discharged".  Recorded as theorems because
  this repo has shipped the wrong-band and two-lookalikes failures before.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.SeamDisagreement
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.BandDefectAtWitness
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamParameterMismatch

open FormalRV.Shor.Program.GateLang (GExpr)
open FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam (ge2021RecordBandWidth)
open FormalRV.Shor.ProgramAdapters.GE2021SeamDisagreement (disagreementMass)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4 (kctrl)
open FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous (witnessS)

set_option autoImplicit false

/-! ## §1. THE FROZEN PROGRAM'S INSTANCE -/

/-- The modulus the frozen program actually factors, read off `fullEnvG`. -/
def ge2021ProgramN : Nat :=
  (GExpr.var "N").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG []

/-- The frozen program's register width, read off `fullEnvG`. -/
def ge2021ProgramBits : Nat :=
  (GExpr.var "bits").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG []

/-- **The frozen program is a TOY: `N = 15`, `bits = 6`** — by `rfl` against the shipped env. -/
theorem ge2021_program_instance : ge2021ProgramN = 15 ∧ ge2021ProgramBits = 6 := ⟨rfl, rfl⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamParameterMismatch.ge2021_program_instance

/-! ## §2. THE ANALYTIC WITNESS'S INSTANCE, AND THE MISMATCH -/

/-- **The only setting with `EHNoWrap` proved is `N = 3599`, `bits = 414`.** -/
theorem witnessS_instance : witnessS.N = 3599 ∧ witnessS.bits = 414 := ⟨rfl, rfl⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamParameterMismatch.witnessS_instance

/-- ⚠★★★★★★ **THE TWO HALVES FACTOR DIFFERENT NUMBERS.**

The program side is `N = 15`; the analytic side is `N = 3599`.  Nothing in the repo relates them, so
the capstone's circuit-side floor and its program-side band are about different problem instances. -/
theorem the_two_halves_are_different_instances :
    ge2021ProgramN ≠ witnessS.N ∧ ge2021ProgramBits ≠ witnessS.bits := by
  rw [ge2021_program_instance.1, ge2021_program_instance.2, witnessS_instance.1,
      witnessS_instance.2]
  exact ⟨by norm_num, by norm_num⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamParameterMismatch.the_two_halves_are_different_instances

/-! ## §3. THE GOOD SETS ARE TYPE-DISJOINT -/

/-- ⚠★★★★★ **THE CONTROL WIDTH AND THE RECORD-BAND WIDTH DIFFER: `12` vs `6`.**

So the circuit's good controls inhabit `Fin (2 ^ 12)` and the seam's `Good` inhabits `Fin (2 ^ 6)`.
They are not the same type, and no map between them exists in the repo — which is why `Q` had to be
a free parameter in the first place. -/
theorem control_width_differs_from_record_band_width :
    kctrl witnessS 9 = 12 ∧ ge2021RecordBandWidth = 6 ∧ kctrl witnessS 9 ≠ ge2021RecordBandWidth := by
  refine ⟨FormalRV.Audit.GidneyEkera2021.BandDefectAtWitness.kctrl_witnessS,
    (FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.ge2021_record_band_values).2, ?_⟩
  rw [FormalRV.Audit.GidneyEkera2021.BandDefectAtWitness.kctrl_witnessS,
    (FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.ge2021_record_band_values).2]
  norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamParameterMismatch.control_width_differs_from_record_band_width

/-! ## §4. ⚠★★★★★★ THE SEAM HYPOTHESIS COLLAPSES AT `Q := P` -/

/-- **At `Q := P` the disagreement mass is zero** — the program agrees with itself everywhere. -/
theorem disagreementMass_self {k : Nat} (P : Fin (2 ^ k) → ℝ) (Good : Finset (Fin (2 ^ k))) :
    disagreementMass P P Good = 0 :=
  FormalRV.Shor.ProgramAdapters.GE2021SeamDisagreement.disagreementMass_eq_zero_of_agree
    P P Good (fun _ _ => rfl)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamParameterMismatch.disagreementMass_self

/-- ⚠★★★★★★ **THE SEAM IS CONTENT-FREE AT `Q := P`, `δ := 0`.**

Both seam inputs are then discharged without saying anything about the program:
* `hdis` holds by `disagreementMass_self`;
* `hQ` reads `recMass ≤ ∑ x ∈ Good, P x`, from which the capstone's conclusion follows by
  transitivity with the already-proved Route-B floor — i.e. `hQ` IS the conclusion.

⇒ A satisfying instantiation of the seam exists that proves nothing.  So the seam's remaining
obligation is not "bound one scalar" but "characterise `Q` independently, at parameters matched to
the program" — §5. -/
theorem seam_is_content_free_at_Q_eq_P {k : Nat} (P : Fin (2 ^ k) → ℝ)
    (Good : Finset (Fin (2 ^ k))) (recMass floor : ℝ) (hfloor : floor ≤ recMass)
    (hQ : recMass + 0 ≤ ∑ x ∈ Good, P x) :
    disagreementMass P P Good ≤ 0 ∧ floor ≤ ∑ x ∈ Good, P x := by
  refine ⟨le_of_eq (disagreementMass_self P Good), ?_⟩
  rw [add_zero] at hQ
  linarith

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamParameterMismatch.seam_is_content_free_at_Q_eq_P

/-! ## §5. THE OBLIGATION THAT WOULD RESTORE CONTENT -/

/-- **`Q` MUST BE THE CIRCUIT'S OWN OUTCOME DISTRIBUTION, TRANSPORTED TO THE PROGRAM'S BAND.**

Stated as a named obligation so the free parameter cannot be silently instantiated to the program
itself: `Q` must be the pushforward of the recycled circuit's record-band distribution along a map
`ι` from the program's band indices to the circuit's control indices.

⚠ `control_width_differs_from_record_band_width` shows no such `ι` can exist at
`(witnessS, wEmax = 9)` versus the frozen program's band — `12 ≠ 6`.  So discharging this obligation
requires FIRST reconciling the two parameter sets, which is a change to the objects, not a proof. -/
def ReferenceIsTheCircuitDistribution {k kc : Nat}
    (Q : Fin (2 ^ k) → ℝ) (circDist : Fin (2 ^ kc) → ℝ) (ι : Fin (2 ^ k) → Fin (2 ^ kc)) : Prop :=
  ∀ x, Q x = circDist (ι x)

/-- ⚠★★★★ **AND THE OBLIGATION IS NOT VACUOUS FOR LACK OF MAPS** — it is unsatisfiable only because
    the WIDTHS differ, not because the shape is unreachable.  At equal widths the identity works.

    ⇒ The fix is to match parameters, not to weaken the obligation. -/
theorem referenceIsTheCircuitDistribution_at_equal_widths {k : Nat} (Q : Fin (2 ^ k) → ℝ) :
    ReferenceIsTheCircuitDistribution Q Q id :=
  fun _ => rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamParameterMismatch.referenceIsTheCircuitDistribution_at_equal_widths

end FormalRV.Shor.ProgramAdapters.GE2021SeamParameterMismatch
