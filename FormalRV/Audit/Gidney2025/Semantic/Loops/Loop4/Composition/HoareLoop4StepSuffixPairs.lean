import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepProducts
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictSuffix

/-!
# Fourth-loop step suffix on one pair of labels

This module carries the fourth-loop step's products, the two phaseup grids and the releases on one pair of
labels. The data labels return, multiplied by the grids' coefficients on the product labels (`suffix_pair`,
with `ventPhase` the coefficient); `products_pair`, `vent_loop_pair` and `releases_pair` treat the three
stages.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf cifKappa cif_pair_channel)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4StepCoherent (bands split_geo)
open HoareLoop4StepChannel (ventSign)
open HoareUnloop3StepCells (forgetLin)
open ReadoutGraphSupport (evalLin pair_of_two_family range_phase_pair)
open scoped BigOperators ComplexOrder

/-- A whole phaseup grid on a pair: its coefficient. -/
theorem vent_loop_pair (v : String → Nat) (h : Layout v) (tb : Nat → Nat) (rec base : Nat)
    (hc : v "cb" ≤ rec) (hr : rec + (v "f" + 1) ≤ v "dim") (f g : Nat → Bool) :
    c_eval (phaseCom v tb rec base) (outerOf (v "dim") f g) =
      FormalRV.Shor.ProgramAdapters.ParityGridPair.mppKappa (phaseMask v tb base) (v "ppBase") (v "ppBase" + 2 ^ half v) rec
        (v "f" + 1) (2 ^ half v) (2 ^ rest v) f g • outerOf (v "dim") f g := by
  obtain ⟨_, _, _, _, _, hpc⟩ := split_geo v h
  exact HoareLoop4PhaseConsume.vent_grid_pair v tb rec base (by omega) hr f g

/-- Both product calls on a pair, through their parsed rows. -/
theorem products_pair (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (f g : Nat → Bool)
    (hf : ∀ j < 2 ^ v "w4", f (v "ppBase" + j) = false)
    (hg : ∀ j < 2 ^ v "w4", g (v "ppBase" + j) = false) :
    c_eval (.useq (ppLCmd v) (ppHCmd v)) (outerOf (v "dim") f g) =
      outerOf (v "dim") (productsLabel v f) (productsLabel v g) := by
  have hp := pair_of_two_family (evalLin (.useq (ppLCmd v) (ppHCmd v))) LinearMap.id f g
    id (productsLabel v) (fun _ ↦ 1) (fun β ↦ by
      have := products_family c v h hv Finset.univ β (fun z ↦ if z then g else f)
        (fun z _ j hj ↦ by cases z <;> simp [hf j hj, hg j hj])
      simpa only [mul_one, id] using this)
  simpa using hp

/-- The release records of the fourth-loop step. -/
noncomputable def relRecs (v : String → Nat) : List Nat :=
  (HoareProductFamilyConsume.above (v "dim") (relBase v)).filter
    (fun q ↦ decide (q < relBase v + relW v + relWH v))

/-- Both releases undo both products on a pair, through their parsed rows. -/
theorem releases_pair (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (f g : Nat → Bool)
    (hpf : ∀ j < 2 ^ v "w4", f (v "ppBase" + j) = false)
    (hpg : ∀ j < 2 ^ v "w4", g (v "ppBase" + j) = false)
    (hzf : ∀ q, relBase v ≤ q → q < relBase v + relW v + relWH v → f q = false)
    (hzg : ∀ q, relBase v ≤ q → q < relBase v + relW v + relWH v → g q = false) :
    forgetRest (v "dim") (relRecs v) (c_eval (.useq (relLCmd v) (relHCmd v))
      (outerOf (v "dim") (productsLabel v f) (productsLabel v g))) =
      forgetRest (v "dim") (relRecs v) (outerOf (v "dim") f g) := by
  have hp := pair_of_two_family ((forgetLin (v "dim") (relRecs v)).comp
      (evalLin (.useq (relLCmd v) (relHCmd v)))) (forgetLin (v "dim") (relRecs v)) f g
    (productsLabel v) id (fun _ ↦ 1) (fun β ↦ by
      have := releases_products_family c v h hv Finset.univ β (fun z ↦ if z then g else f)
        (fun z _ j hj ↦ by cases z <;> simp [hpf j hj, hpg j hj])
        (fun z _ q hq hd ↦ by cases z <;> simp [hzf q hq hd, hzg q hq hd])
      simpa only [mul_one, id] using this)
  simpa using hp

/-- The two phaseup grids' coefficients on a pair of product labels. -/
noncomputable def ventPhase (v : String → Nat) (tb : Nat → Nat) (f g : Nat → Bool) : ℂ :=
  FormalRV.Shor.ProgramAdapters.ParityGridPair.mppKappa (phaseMask v tb (v "tOff" * 4096)) (v "ppBase")
      (v "ppBase" + 2 ^ half v) (recordBase v + v "f") (v "f" + 1) (2 ^ half v) (2 ^ rest v) f g *
    FormalRV.Shor.ProgramAdapters.ParityGridPair.mppKappa (phaseMask v tb ((v "tOff" + 2 ^ v "w4") * 4096)) (v "ppBase")
      (v "ppBase" + 2 ^ half v) (mx2Base v) (v "f" + 1) (2 ^ half v) (2 ^ rest v) f g

/-- Both products, both vent loops and both releases on a pair: the data labels return,
multiplied by the recorded vent phases of the product labels. -/
theorem suffix_pair (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (tb : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (f g : Nat → Bool)
    (hpf : ∀ j < 2 ^ v "w4", f (v "ppBase" + j) = false)
    (hpg : ∀ j < 2 ^ v "w4", g (v "ppBase" + j) = false)
    (hzf : ∀ q, relBase v ≤ q → q < relBase v + relW v + relWH v → f q = false)
    (hzg : ∀ q, relBase v ≤ q → q < relBase v + relW v + relWH v → g q = false) :
    forgetRest (v "dim") (relRecs v)
      (c_eval (.useq (.useq (.useq (ppLCmd v) (ppHCmd v))
          (.useq (phaseACmd v tb) (phaseBCmd v tb))) (.useq (relLCmd v) (relHCmd v)))
        (outerOf (v "dim") f g)) =
      forgetRest (v "dim") (relRecs v)
        (ventPhase v tb (productsLabel v f) (productsLabel v g) • outerOf (v "dim") f g) := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := bands v h
  obtain ⟨hq1, hq2, hq3⟩ := pow_pos3 v
  have hbd := h.band_dim
  have hA : recordBase v + v "f" + (v "f" + 1) ≤ v "dim" := by omega
  have hB : mx2Base v + (v "f" + 1) ≤ v "dim" := by omega
  have hpp := products_pair c v h hv f g hpf hpg
  have hrel := releases_pair c v h hv f g hpf hpg hzf hzg
  simp only [c_eval_useq] at hpp hrel ⊢
  rw [hpp]
  unfold phaseACmd phaseBCmd
  rw [vent_loop_pair v h tb _ _ (by omega) hA]
  simp only [c_eval_smul]
  rw [vent_loop_pair v h tb _ _ (by omega) hB]
  simp only [c_eval_smul, FormalRV.QParamSpec.BasisForget.forgetRest_smul, smul_smul]
  rw [hrel]
  rfl

#verify_clean vent_loop_pair
#verify_clean products_pair
#verify_clean releases_pair
#verify_clean suffix_pair

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
