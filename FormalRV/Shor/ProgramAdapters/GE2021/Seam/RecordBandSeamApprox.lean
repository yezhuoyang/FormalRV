/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.RecordBandSeamApprox
  ══════════════════════════════════════════════════════════════
  ★★★★★ **THE PROGRAM SEAM, IN THE APPROXIMATE FORM THE REST OF THE CHAIN USES.**

  `Seam/RecordBandSeam` fixed two defects in the seam (wrong band; a pointwise obligation that
  provably demanded certain success) and replaced it with the GOOD-MASS form

      RecordBandGoodMass … recMass  :=  recMass ≤ ∑ x ∈ Good, progBandDist … x .

  Discharging that against the recycled circuit as an EXACT identity runs into the same wall the
  oracle preparation does: `FormalRV/Shor/CFS/EHOracleRealization.lean` proves the welded object is
  only `modDev`-close to the ideal, never equal (truncated readout + carried mask seed).  So the seam
  must be stated the way everything else in the chain is stated — with a deviation carried.

  §1 gives the approximate hypothesis: the program's band distribution agrees with the reference off
  a BAD set.  §2 proves the good-mass bound transfers, losing only the reference's mass on
  `Good ∩ Bad`.  §3 shows `Bad = ∅` recovers the exact case, so nothing regresses.

  This mirrors `Audit/…/ApproxPrepTransfer` at the level of OUTCOME DISTRIBUTIONS rather than state
  vectors, so the two compose: bad-set weight upstream becomes bad-set outcome mass here.

  ⚠ SCOPE.  This does not discharge the seam.  It puts the seam in a form that CAN be discharged
  against a welded circuit, and isolates the quantity that must be bounded: the reference's outcome
  mass on `Good ∩ Bad`.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.RecordBandSeam
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeamApprox

open FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam (RecordBandGoodMass progBandDist)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE APPROXIMATE HYPOTHESIS -/

/-- **The program's outcome distribution agrees with the reference OFF a bad set.**

`Bad` is where the welded circuit's truncation and carried seed can move outcome mass. -/
def BandAgreesOffBad {k : Nat} (P Q : Fin (2 ^ k) → ℝ) (Bad : Finset (Fin (2 ^ k))) : Prop :=
  ∀ x, x ∉ Bad → P x = Q x

/-! ## §2. ★★★★★ THE GOOD-MASS BOUND TRANSFERS, LOSING ONLY `Good ∩ Bad` -/

/-- **★★★★★ APPROXIMATE SEAM TRANSFER.**

If the reference `Q` clears a floor `r` on `Good`, the program `P` agrees with `Q` off `Bad`, `P` is
nonnegative, and `Q`'s mass on `Good ∩ Bad` is at most `δ`, then `P` clears `r − δ` on `Good`.

⇒ The seam no longer needs an exact identity — only agreement away from a controlled bad set. -/
theorem goodMass_ge_of_bandAgreesOffBad {k : Nat} (P Q : Fin (2 ^ k) → ℝ)
    (Good Bad : Finset (Fin (2 ^ k)))
    (hagree : BandAgreesOffBad P Q Bad)
    (hPnn : ∀ x, 0 ≤ P x)
    (r δ : ℝ) (hQ : r ≤ ∑ x ∈ Good, Q x)
    (hbad : ∑ x ∈ Good.filter (· ∈ Bad), Q x ≤ δ) :
    r - δ ≤ ∑ x ∈ Good, P x := by
  classical
  have hsplitP := Finset.sum_filter_add_sum_filter_not Good (· ∈ Bad) P
  have hsplitQ := Finset.sum_filter_add_sum_filter_not Good (· ∈ Bad) Q
  -- off the bad set the two agree
  have hoff : ∑ x ∈ Good.filter (fun x => ¬ (x ∈ Bad)), P x
      = ∑ x ∈ Good.filter (fun x => ¬ (x ∈ Bad)), Q x := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    exact hagree x (Finset.mem_filter.mp hx).2
  -- the program's mass on the bad part is nonnegative
  have hPbad : 0 ≤ ∑ x ∈ Good.filter (· ∈ Bad), P x :=
    Finset.sum_nonneg (fun x _ => hPnn x)
  linarith [hsplitP, hsplitQ, hoff, hPbad, hQ, hbad]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeamApprox.goodMass_ge_of_bandAgreesOffBad

/-- **★★★★★ …AND THAT IS `RecordBandGoodMass` AT `recMass := r − δ`.**

The approximate hypothesis therefore discharges the repaired seam, with the deviation explicit. -/
theorem recordBandGoodMass_of_bandAgreesOffBad {D : Nat} (c : FormalRV.Framework.BaseCom D)
    (lo k : Nat) (hfit : lo + k ≤ D) (rho : FormalRV.Framework.DensityMat D)
    (Good Bad : Finset (Fin (2 ^ k))) (Q : Fin (2 ^ k) → ℝ)
    (hagree : BandAgreesOffBad (progBandDist c lo k hfit rho) Q Bad)
    (hPnn : ∀ x, 0 ≤ progBandDist c lo k hfit rho x)
    (r δ : ℝ) (hQ : r ≤ ∑ x ∈ Good, Q x)
    (hbad : ∑ x ∈ Good.filter (· ∈ Bad), Q x ≤ δ) :
    RecordBandGoodMass c lo k hfit rho Good (r - δ) :=
  goodMass_ge_of_bandAgreesOffBad _ Q Good Bad hagree hPnn r δ hQ hbad

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeamApprox.recordBandGoodMass_of_bandAgreesOffBad

/-! ## §3. THE EXACT CASE IS `Bad = ∅` -/

/-- ★★★ **NOTHING REGRESSES** — at `Bad = ∅` the hypothesis is pointwise equality on the whole band,
    and the loss `δ` may be taken to be `0`. -/
theorem bandAgreesOffBad_empty_is_pointwise {k : Nat} (P Q : Fin (2 ^ k) → ℝ)
    (h : BandAgreesOffBad P Q (∅ : Finset (Fin (2 ^ k)))) : ∀ x, P x = Q x := by
  intro x; exact h x (by simp)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeamApprox.bandAgreesOffBad_empty_is_pointwise

/-- …and the loss vanishes there. -/
theorem bad_mass_empty {k : Nat} (Q : Fin (2 ^ k) → ℝ) (Good : Finset (Fin (2 ^ k))) :
    ∑ x ∈ Good.filter (· ∈ (∅ : Finset (Fin (2 ^ k)))), Q x = 0 := by
  classical
  simp

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeamApprox.bad_mass_empty

/-- ⚠ **THE LOSS IS REAL** — `δ` cannot be dropped in general: a program can put all its mass on the
    bad part of `Good` and clear no floor at all. -/
theorem the_loss_cannot_be_dropped :
    ¬ (∀ (P Q : Fin (2 ^ 1) → ℝ) (Good Bad : Finset (Fin (2 ^ 1))),
        BandAgreesOffBad P Q Bad → (∀ x, 0 ≤ P x) →
          (1 : ℝ) ≤ ∑ x ∈ Good, Q x → (1 : ℝ) ≤ ∑ x ∈ Good, P x) := by
  intro h
  classical
  have hc := h (fun _ => 0) (fun _ => 1) Finset.univ Finset.univ
    (fun x hx => absurd (Finset.mem_univ x) hx) (fun _ => le_refl 0) (by norm_num)
  norm_num at hc

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeamApprox.the_loss_cannot_be_dropped

end

end FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeamApprox
