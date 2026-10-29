import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ApproxBlock

/-!
# The mask on the approximate modexp's input family

This module runs the mask on the approximate modexp's input family through the mask's framed row only
(`scatter_step`). The input family is the mask's family at the table `αs` summing each spectator word's
members, and the mask's output family, regrouped (`regroup`), is the family over spectator, exponent and
mask words.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.ApproxFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs)
open PrimesFramed (PT mem_PT)
open ScatterBandFramed (lin lout wire inKet outKet)
open TailFramed (tamp)
open FormalRV.QParam.Ex1W (hBandComW)

/-- a family indexed by its members, regrouped by a word of each member -/
theorem regroup {M : Type*} [AddCommMonoid M] [Module ℂ M] {ι : Type*} (S : Finset ι)
    (T : Finset Nat) (w : ι → Nat) (hw : ∀ x ∈ S, w x ∈ T) (a : ι → ℂ) (G : Nat → M) :
    ∑ z ∈ T, (∑ x ∈ S with w x = z, a x) • G z = ∑ x ∈ S, a x • G (w x) := by
  simp_rw [Finset.sum_smul]
  rw [← Finset.sum_fiberwise_of_maps_to hw (fun x ↦ a x • G (w x))]
  refine Finset.sum_congr rfl (fun z _ ↦ Finset.sum_congr rfl (fun x hx ↦ ?_))
  rw [(Finset.mem_filter.mp hx).2]

/-- the spectator word of an input member's label -/
noncomputable def wIn (u : String → Nat) (x : Nat × Nat) : Nat :=
  bitWord (labA u x.1 x.2 0 0) (u "dim")

/-- the mask's amplitude table: each spectator word's members summed -/
noncomputable def αs (c : Ctx) (u : String → Nat) (n : Nat) : ℂ :=
  ∑ x ∈ A0 u with wIn u x = n, tamp c u x

section scatter
variable (F0 : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (L : ALay u)
include hu L

omit L in
theorem vals_s : ScatterBandFramed.Vals (u "dim") (u "accBase") (u "maskBits")
    (OnePrimeFramed.ampC c (αs c u)) :=
  ⟨hu "accBase", hu "maskBits", hu "dim"⟩

omit hu in
theorem hfit_s : ∀ i, i < u "maskBits" → wire (u "accBase") i < u "dim" := by
  have G := L.G
  have := G.acc_res; have := G.res_help; have := G.help_top; have := G.top_dim; have := G.mb_f
  intro i hi; unfold wire; omega

theorem vin_s :
    Ket.toVec gDefs F0 (OnePrimeFramed.ampC c (αs c u)) (u "dim") inKet =
      ∑ x ∈ A0 u, tamp c u x • f_to_vec (u "dim") (labA u x.1 x.2 0 0) := by
  rw [ScatterBandFramed.vec_in F0 _ _ _ _ (vals_s c u hu)]
  simp only [OnePrimeFramed.ampC_lookup]
  rw [show (∑ z ∈ Finset.range (2 ^ u "dim"), αs c u z •
      f_to_vec (u "dim") (lin (u "dim") (u "accBase") (u "maskBits") z)) =
      ∑ x ∈ A0 u, tamp c u x •
        f_to_vec (u "dim") (lin (u "dim") (u "accBase") (u "maskBits") (wIn u x)) from
    regroup (A0 u) _ (wIn u) (fun x _ ↦ Finset.mem_range.mpr (bitWord_lt _ _)) _ _]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  congr 1
  exact f_to_vec_congr _ _ _ (fun q hq ↦ lin_labA u L x.1 x.2 q hq)

theorem vout_s :
    Ket.toVec gDefs F0 (OnePrimeFramed.ampC c (αs c u)) (u "dim") outKet =
      ∑ t ∈ PT u, aoutAmp c u t • f_to_vec (u "dim") (labA u t.1 t.2.1 0 t.2.2) := by
  rw [ScatterBandFramed.vec_out F0 _ _ _ _ (vals_s c u hu)]
  simp only [OnePrimeFramed.ampC_lookup]
  set r : ℂ := (Real.sqrt ((2 : ℝ) ^ u "maskBits") : ℂ) with hr
  have e1 : ∀ z, (∑ s ∈ Finset.range (2 ^ u "maskBits"), (αs c u z / r) •
      f_to_vec (u "dim") (lout (u "dim") (u "accBase") (u "maskBits") z s)) =
      αs c u z • ∑ s ∈ Finset.range (2 ^ u "maskBits"),
        r⁻¹ • f_to_vec (u "dim") (lout (u "dim") (u "accBase") (u "maskBits") z s) := by
    intro z
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun s _ ↦ ?_)
    rw [smul_smul, div_eq_mul_inv]
  simp_rw [e1]
  rw [show (∑ z ∈ Finset.range (2 ^ u "dim"), αs c u z • ∑ s ∈ Finset.range (2 ^ u "maskBits"),
      r⁻¹ • f_to_vec (u "dim") (lout (u "dim") (u "accBase") (u "maskBits") z s)) =
      ∑ x ∈ A0 u, tamp c u x • ∑ s ∈ Finset.range (2 ^ u "maskBits"),
        r⁻¹ • f_to_vec (u "dim") (lout (u "dim") (u "accBase") (u "maskBits") (wIn u x) s) from
    regroup (A0 u) _ (wIn u) (fun x _ ↦ Finset.mem_range.mpr (bitWord_lt _ _)) _
      (fun z ↦ ∑ s ∈ Finset.range (2 ^ u "maskBits"),
        r⁻¹ • f_to_vec (u "dim") (lout (u "dim") (u "accBase") (u "maskBits") z s))]
  simp only [A0, PT, Finset.sum_product]
  refine Finset.sum_congr rfl (fun z _ ↦ Finset.sum_congr rfl (fun y _ ↦ ?_))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun s hs ↦ ?_)
  rw [smul_smul, show f_to_vec (u "dim") (lout (u "dim") (u "accBase") (u "maskBits")
      (wIn u (z, y)) s) = f_to_vec (u "dim") (labA u z y 0 s) from
    f_to_vec_congr _ _ _ (fun q hq ↦ lout_labA u L z y s q (Finset.mem_range.mp hs) hq)]
  congr 1

/-- the mask on the input family, through its framed row -/
theorem scatter_step :
    c_eval (hBandComW (u "dim") (wire (u "accBase")) (u "maskBits"))
        (superOf (u "dim") (A0 u) (tamp c u) (fun x ↦ labA u x.1 x.2 0 0)) =
      superOf (u "dim") (PT u) (aoutAmp c u) (fun t ↦ labA u t.1 t.2.1 0 t.2.2) := by
  have h := vals_s c u hu
  have B := ScatterBandFramed.blockAt 0 _ _ _ _ h (hfit_s u L)
  have hρ : AssertionHolds gDefs 0 (OnePrimeFramed.ampC c (αs c u)) (u "dim")
      ScatterBandFramed.row.assumes
      (superOf (u "dim") (A0 u) (tamp c u) (fun x ↦ labA u x.1 x.2 0 0)) := by
    unfold AssertionHolds
    rw [ScatterBandFramed.row_assumes]
    change satisfiesKetStab gDefs 0 _ (u "dim") inKet _
    rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (ScatterBandFramed.wires_in 0 _ _ _ _ h),
      vin_s 0 c u hu L, superOf_eq_ket]
  have hp := B _ hρ
  change satisfiesKetStab gDefs 0 _ (u "dim") outKet _ at hp
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (ScatterBandFramed.wires_out 0 _ _ _ _ h),
    vout_s 0 c u hu L] at hp
  rw [hp, superOf_eq_ket]

end scatter

end FormalRV.Audit.Gidney2025.ApproxFramed
