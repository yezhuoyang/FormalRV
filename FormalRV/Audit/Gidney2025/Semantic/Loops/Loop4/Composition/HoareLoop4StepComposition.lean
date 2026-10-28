import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepChannel
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddConsume

/-!
# Fourth-step branch definitions and phase cancellation

This module defines the fourth step's branches and proves their algebraic phase cancellation. `tailCommand`,
`finalBranch`, `conditionalBranch` and `flagBranches` are the branches, `branchPhase` the signs accumulated
before the two vents, and `outputDensity` the exact record distribution; `all_phases_cancel` is the
cancellation. It contains no proof that uses callee-body locality, and none of the claims that depended on
such proofs; it does not prove the whole-parent composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepComposition

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCZ FormalRV.QParamSpec.BasisAsc
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.Basis (mix cEval_mix)
open HoareAddNoCarryCoherent (recs mem_recs XCov_of_avoids)
open HoareLoop4StepCoherent HoareLoop4StepChannel HoareLoop4StepLowering
open HoareLoop4StepCells (Layout lk relW relWH)
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareXReadoutInstrument (phase)
open HoareLoop1Coherent (superOf_congr_amp)

noncomputable def tailCommand (v : String → Nat) (tb : Nat → Nat) : BaseCom (v "dim") :=
  .useq (ppLCmd v) (.useq (ppHCmd v) (.useq (phaseACmd v tb) (.useq (phaseBCmd v tb)
    (.useq (relLCmd v) (.useq (relHCmd v) (copyCmd v))))))

/-- The signs accumulated before the two vents, including the conditional comparison. -/
noncomputable def branchPhase (v : String → Nat) (tanf : Nat → Nat)
    (sp : Nat → Bool) (a r m1 m m2 : Nat) : ℂ :=
  phase (v "accBase") 3 (v "f" + 1) m1 (g3 v tanf sp a r) *
    phase (flag v) 1 1 m (g6 v tanf sp a r m1) *
    (if m = 0 then 1 else
      HoareCompareSweep.comparisonPhase (v "f" + 1) (t2 v tanf r) (accOut v tanf a r) *
        phase (v "accBase") 3 (v "f" + 1) m2 (g8 v tanf sp a r m1))

section Avoids
variable (v : String → Nat) (h : Layout v)

include h


end Avoids

section Tail
variable {ι : Type} (v : String → Nat) (h : Layout v) (tanf tb : Nat → Nat)
  (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (a r : ι → Nat)

include h


omit S α sp a r in
theorem all_phases_cancel (hA : VentLaw v tanf tb (v "tOff"))
    (hB : VentLaw v tanf tb (v "tOff" + 2 ^ v "w4"))
    (sp : Nat → Bool) (a r s m1 m m2 : Nat) (hm : m < 2)
    (ha : a < v "trunc") (hs : s < v "trunc")
    (hfirst : t1 v tanf r = (2 ^ (v "f" + 1) - s) % 2 ^ (v "f" + 1))
    (hsecond : t2 v tanf r = 2 ^ (v "f" + 1) - (v "trunc" - s)) :
    branchPhase v tanf sp a r m1 m m2 *
      (∏ b ∈ Finset.range (v "f" + 1), if m1.testBit b then
        ventSign v tb (v "tOff" * 4096) b (g13 v tanf sp a r m1 m m2) else 1) *
      (∏ b ∈ Finset.range (v "f" + 1),
        if (if m = 0 then false else m2.testBit b) then
          ventSign v tb ((v "tOff" + 2 ^ v "w4") * 4096) b
            (g13 v tanf sp a r m1 m m2) else 1) = 1 := by
  have h1 := first_vent_cancel v h tanf tb hA sp a r m1 m m2 hm
  by_cases hm0 : m = 0
  · subst m
    simpa [branchPhase, g6_phase v tanf sp a r h, Nat.zero_testBit] using h1
  · have hm1 : m = 1 := by omega
    subst m
    have hf := flag_compare_cancel v h tanf sp a r s m1 ha hs hfirst hsecond
    have h2 := second_vent_cancel v h tanf tb hB sp a r m1 m2
    simp only [branchPhase, Nat.one_ne_zero, if_false]
    have alg (A B C D E F : ℂ) : A * B * (C * D) * E * F =
        (A * E) * (B * C) * (D * F) := by ring
    rw [alg, h1, hf, h2]
    norm_num


end Tail

/-! The second lookup, comparator and readout run only on flag outcome one. -/

noncomputable def finalBranch {ι : Type} (v : String → Nat) (tanf : Nat → Nat)
    (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (a r : ι → Nat)
    (m1 m m2 : Nat) : DensityMat (v "dim") :=
  (1 / 2 : ℂ) ^ relW v • mix (v "dim") (recs (relBase v) (relW v))
    ((1 / 2 : ℂ) ^ relWH v • mix (v "dim") (recs (relBase v + relW v) (relWH v))
      (superOf (v "dim") S α (fun x ↦ g16 v tanf (sp x) (a x) (r x) m1 m m2)))

noncomputable def conditionalBranch {ι : Type} (v : String → Nat) (tanf : Nat → Nat)
    (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (a r : ι → Nat)
    (m1 m : Nat) : DensityMat (v "dim") :=
  if m = 0 then finalBranch v tanf S α sp a r m1 0 0 else
    (1 / 2 : ℂ) ^ lk v • mix (v "dim") (recs (tailBase v) (lk v))
      ((1 / 2 : ℂ) ^ (v "f" + 1) • mix (v "dim")
        (HoareCompareSweep.releaseRecords (v "f" + 1) (cmpBase v) (v "f" + 1))
        ((1 / 2 : ℂ) ^ (v "f" + 1) • ∑ m2 ∈ Finset.range (2 ^ (v "f" + 1)),
          finalBranch v tanf S α sp a r m1 1 m2))

section Conditional
variable {ι : Type} (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (tb : Nat → Nat)
  (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (a r : ι → Nat)
  (hA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff"))
  (hB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ v "w4"))
  (s : ι → Nat) (ha : ∀ x ∈ S, a x < v "trunc") (hs : ∀ x ∈ S, s x < v "trunc")
  (hfirst : ∀ x ∈ S, t1 v (arrAt aenv "Tanf") (r x) =
    (2 ^ (v "f" + 1) - s x) % 2 ^ (v "f" + 1))
  (hsecond : ∀ x ∈ S, t2 v (arrAt aenv "Tanf") (r x) =
    2 ^ (v "f" + 1) - (v "trunc" - s x))

include h hA hB s ha hs hfirst hsecond


end Conditional

noncomputable def flagTail (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  .useq (hCmd v) (.useq (measCmd v) (.useq (fixCmd v)
    (.useq (condCmd v aenv) (tailCommand v tb))))

noncomputable def mx1Tail (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  .useq (cxFCmd v) (.useq (condAddCmd v) (flagTail v aenv tb))

noncomputable def subTail (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") := .useq (mx1Cmd v) (mx1Tail v aenv tb)

section PrefixAvoids
variable (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (tb : Nat → Nat)
include h


end PrefixAvoids

noncomputable def flagBranches {ι : Type} (v : String → Nat) (tanf : Nat → Nat)
    (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (a r : ι → Nat)
    (m1 : Nat) : DensityMat (v "dim") :=
  (1 / 2 : ℂ) ^ v "f" • mix (v "dim") (recs (nextBase v) (v "f"))
    ((1 / 2 : ℂ) • ∑ m ∈ Finset.range 2, conditionalBranch v tanf S α sp a r m1 m)

/-- Exact record distribution; the conditional arm's unused records stay zero. -/
noncomputable def outputDensity {ι : Type} (v : String → Nat) (tanf : Nat → Nat)
    (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (a r : ι → Nat) :
    DensityMat (v "dim") :=
  (1 / 2 : ℂ) ^ lk v • mix (v "dim") (recs (v "cb") (lk v))
    ((1 / 2 : ℂ) ^ v "f" • mix (v "dim") (recs (recordBase v) (v "f"))
      ((1 / 2 : ℂ) ^ (v "f" + 1) • ∑ m1 ∈ Finset.range (2 ^ (v "f" + 1)),
        flagBranches v tanf S α sp a r m1))

section Whole
variable {ι : Type} (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (tb : Nat → Nat)
  (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (a r : ι → Nat)
  (hA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff"))
  (hB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ v "w4"))
  (s : ι → Nat) (ha : ∀ x ∈ S, a x < v "trunc") (hs : ∀ x ∈ S, s x < v "trunc")
  (hfirst : ∀ x ∈ S, t1 v (arrAt aenv "Tanf") (r x) =
    (2 ^ (v "f" + 1) - s x) % 2 ^ (v "f" + 1))
  (hsecond : ∀ x ∈ S, t2 v (arrAt aenv "Tanf") (r x) =
    2 ^ (v "f" + 1) - (v "trunc" - s x))

include h hA hB s ha hs hfirst hsecond


end Whole

#verify_clean all_phases_cancel

end FormalRV.Audit.Gidney2025.HoareLoop4StepComposition
