import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxBasis
import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxRun3

/-!
# The mask on the lane input family

Gidney2025's `scatter_step` at the lane label: the mask's framed row at the table summing each
cleared spectator word's members (`scatter_stepL`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ApproxFramed
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs)
open PrimesFramed (PT mem_PT)
open ScatterBandFramed (lin lout wire inKet outKet)
open FormalRV.QParam.Ex1W (hBandComW)

/-- the spectator word of a lane input member's label -/
noncomputable def wInL (u : String → Nat) (x : Nat × Nat) : Nat := wIn u (zc u x.1, x.2)

/-- the mask's amplitude table at the lane label -/
noncomputable def αsL (c : Ctx) (u : String → Nat) (n : Nat) : ℂ :=
  ∑ x ∈ A0 u with wInL u x = n, ainAmp c u x

section scatterL
variable (F0 : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (L : ALay u)
include hu L

omit L in
theorem vals_sL : ScatterBandFramed.Vals (u "dim") (u "accBase") (u "maskBits")
    (OnePrimeFramed.ampC c (αsL c u)) :=
  ⟨hu "accBase", hu "maskBits", hu "dim"⟩

omit hu in
theorem hfit_sL : ∀ i, i < u "maskBits" → wire (u "accBase") i < u "dim" := by
  have G := L.G
  have := G.acc_res; have := G.res_help; have := G.help_top; have := G.top_dim; have := G.mb_f
  intro i hi; unfold wire; omega

theorem vin_sL :
    Ket.toVec gDefs F0 (OnePrimeFramed.ampC c (αsL c u)) (u "dim") inKet =
      ∑ x ∈ A0 u, ainAmp c u x • f_to_vec (u "dim") (labA u (zc u x.1) x.2 0 0) := by
  rw [ScatterBandFramed.vec_in F0 _ _ _ _ (vals_sL c u hu)]
  simp only [OnePrimeFramed.ampC_lookup]
  rw [show (∑ z ∈ Finset.range (2 ^ u "dim"), αsL c u z •
      f_to_vec (u "dim") (lin (u "dim") (u "accBase") (u "maskBits") z)) =
      ∑ x ∈ A0 u, ainAmp c u x •
        f_to_vec (u "dim") (lin (u "dim") (u "accBase") (u "maskBits") (wInL u x)) from
    regroup (A0 u) _ (wInL u) (fun x _ ↦ Finset.mem_range.mpr (bitWord_lt _ _)) _ _]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  congr 1
  exact f_to_vec_congr _ _ _ (fun q hq ↦ lin_labA u L (zc u x.1) x.2 q hq)

theorem vout_sL :
    Ket.toVec gDefs F0 (OnePrimeFramed.ampC c (αsL c u)) (u "dim") outKet =
      ∑ t ∈ PT u, aoutAmp c u t • f_to_vec (u "dim") (labA u (zc u t.1) t.2.1 0 t.2.2) := by
  rw [ScatterBandFramed.vec_out F0 _ _ _ _ (vals_sL c u hu)]
  simp only [OnePrimeFramed.ampC_lookup]
  set r : ℂ := (Real.sqrt ((2 : ℝ) ^ u "maskBits") : ℂ) with hr
  have e1 : ∀ z, (∑ s ∈ Finset.range (2 ^ u "maskBits"), (αsL c u z / r) •
      f_to_vec (u "dim") (lout (u "dim") (u "accBase") (u "maskBits") z s)) =
      αsL c u z • ∑ s ∈ Finset.range (2 ^ u "maskBits"),
        r⁻¹ • f_to_vec (u "dim") (lout (u "dim") (u "accBase") (u "maskBits") z s) := by
    intro z
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun s _ ↦ ?_)
    rw [smul_smul, div_eq_mul_inv]
  simp_rw [e1]
  rw [show (∑ z ∈ Finset.range (2 ^ u "dim"), αsL c u z • ∑ s ∈ Finset.range (2 ^ u "maskBits"),
      r⁻¹ • f_to_vec (u "dim") (lout (u "dim") (u "accBase") (u "maskBits") z s)) =
      ∑ x ∈ A0 u, ainAmp c u x • ∑ s ∈ Finset.range (2 ^ u "maskBits"),
        r⁻¹ • f_to_vec (u "dim") (lout (u "dim") (u "accBase") (u "maskBits") (wInL u x) s) from
    regroup (A0 u) _ (wInL u) (fun x _ ↦ Finset.mem_range.mpr (bitWord_lt _ _)) _
      (fun z ↦ ∑ s ∈ Finset.range (2 ^ u "maskBits"),
        r⁻¹ • f_to_vec (u "dim") (lout (u "dim") (u "accBase") (u "maskBits") z s))]
  simp only [A0, PT, Finset.sum_product]
  refine Finset.sum_congr rfl (fun z _ ↦ Finset.sum_congr rfl (fun y _ ↦ ?_))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun s hs ↦ ?_)
  rw [smul_smul, show f_to_vec (u "dim") (lout (u "dim") (u "accBase") (u "maskBits")
      (wInL u (z, y)) s) = f_to_vec (u "dim") (labA u (zc u z) y 0 s) from
    f_to_vec_congr _ _ _ (fun q hq ↦ lout_labA u L (zc u z) y s q (Finset.mem_range.mp hs) hq)]
  congr 1

/-- ★ the mask on the input family, through its framed row -/
theorem scatter_stepL :
    c_eval (hBandComW (u "dim") (wire (u "accBase")) (u "maskBits"))
        (superOf (u "dim") (A0 u) (ainAmp c u) (fun x ↦ labA u (zc u x.1) x.2 0 0)) =
      superOf (u "dim") (PT u) (aoutAmp c u) (fun t ↦ labA u (zc u t.1) t.2.1 0 t.2.2) := by
  have h := vals_sL c u hu
  have B := ScatterBandFramed.blockAt 0 _ _ _ _ h (hfit_sL u L)
  have hρ : AssertionHolds gDefs 0 (OnePrimeFramed.ampC c (αsL c u)) (u "dim")
      ScatterBandFramed.row.assumes
      (superOf (u "dim") (A0 u) (ainAmp c u) (fun x ↦ labA u (zc u x.1) x.2 0 0)) := by
    unfold AssertionHolds
    rw [ScatterBandFramed.row_assumes]
    change satisfiesKetStab gDefs 0 _ (u "dim") inKet _
    rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (ScatterBandFramed.wires_in 0 _ _ _ _ h),
      vin_sL 0 c u hu L, superOf_eq_ket]
  have hp := B _ hρ
  change satisfiesKetStab gDefs 0 _ (u "dim") outKet _ at hp
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (ScatterBandFramed.wires_out 0 _ _ _ _ h),
    vout_sL 0 c u hu L] at hp
  rw [hp, superOf_eq_ket]

end scatterL

#verify_clean scatter_stepL

end FormalRV.Audit.Gidney2025Fixed.Lanes
