import FormalRV.QParamSpec.Triple.SpecTripleCallFrame
import FormalRV.QParamSpec.Hoare.Measure.MeasuringRow
import FormalRV.QParamSpec.Hoare.Physical

/-!
# A cell list that covers the register pins the state

A basis writer's assertion is support on its cells (`satCells`).  When the cells name every wire
below `dim` with the bit of one assignment `f`, the support is one-dimensional:

* `satCells_cover_smul`: such a state is a multiple of `|f⟩⟨f|`;
* `satCells_cover_pure`, `valid_satCells_cover`: with unit trace it is `|f⟩⟨f|`.

No range or consistency condition on the list is needed: a cell outside the register makes the
projector zero (`cellsProj_eq_zero_of_out`), which unit trace excludes.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj cellsInd cellsInd_eq_one_iff
  cellsInd_eq_zero_of_ne_one star_cellsInd cellsProj_cons cellsProj_mul_f_to_vec entries_of_stab
  expand_outerOf labelOf)
open FormalRV.QParamSpec.CallFrame (satCells)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open Matrix

/-- A cell on a wire outside the register makes the cell projector zero. -/
theorem cellsProj_eq_zero_of_out {dim : Nat} :
    ∀ (L : List (Nat × Bool)) (p : Nat × Bool), p ∈ L → dim ≤ p.1 → cellsProj dim L = 0
  | [], _, hp, _ => absurd hp (by simp)
  | a :: L, p, hp, hge => by
      rw [cellsProj_cons]
      rcases List.mem_cons.mp hp with hpa | hp'
      · have hge' : dim ≤ a.1 := by rw [← hpa]; exact hge
        have hz : BaseUCom.proj a.1 dim a.2 = 0 := pad_u_ill_typed _ hge'
        rw [hz, Matrix.zero_mul]
      · rw [cellsProj_eq_zero_of_out L p hp' hge, Matrix.mul_zero]

/-- A state stabilised by in-range cells that name every wire below `dim` with the bit of `f` is a
multiple of `|f⟩⟨f|`; the multiple is the sum of its entries. -/
theorem satCells_cover_smul {dim : Nat} (L : List (Nat × Bool)) (f : BasisFn)
    (hL : ∀ p ∈ L, p.1 < dim) (hcov : ∀ q, q < dim → (q, f q) ∈ L)
    (ρ : DensityMat dim) (h : satCells dim L ρ) :
    ρ = (∑ i, ∑ j, ρ i j) • (f_to_vec dim f * (f_to_vec dim f)ᴴ) := by
  have hP := cellsProj_mul_f_to_vec dim L hL
  have h' : cellsProj dim L * ρ * (cellsProj dim L)ᴴ = ρ := h
  have hvec : ∀ i : Fin (2 ^ dim), cellsInd L (labelOf dim i) = 1 →
      f_to_vec dim (labelOf dim i) = f_to_vec dim f := by
    intro i hi
    rw [cellsInd_eq_one_iff] at hi
    exact f_to_vec_congr dim _ _ (fun q hq ↦ hi (q, f q) (hcov q hq))
  have hterm : ∀ i j : Fin (2 ^ dim),
      ρ i j • outerOf dim (labelOf dim i) (labelOf dim j) =
        ρ i j • (f_to_vec dim f * (f_to_vec dim f)ᴴ) := by
    intro i j
    by_cases hij : cellsInd L (labelOf dim i) = 1 ∧ cellsInd L (labelOf dim j) = 1
    · show ρ i j • (f_to_vec dim (labelOf dim i) * (f_to_vec dim (labelOf dim j))ᴴ) = _
      rw [hvec i hij.1, hvec j hij.2]
    · have hz : ρ i j = 0 := by
        have he := entries_of_stab dim _ _ hP ρ h' i j
        rw [star_cellsInd] at he
        rcases not_and_or.mp hij with hi | hj
        · rw [cellsInd_eq_zero_of_ne_one _ _ hi, zero_mul, zero_mul] at he; exact he
        · rw [cellsInd_eq_zero_of_ne_one _ _ hj, mul_zero, zero_mul] at he; exact he
      rw [hz, zero_smul, zero_smul]
  calc ρ = ∑ i, ∑ j, ρ i j • outerOf dim (labelOf dim i) (labelOf dim j) := expand_outerOf dim ρ
    _ = ∑ i, ∑ j, ρ i j • (f_to_vec dim f * (f_to_vec dim f)ᴴ) :=
        Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ hterm i j))
    _ = (∑ i, ∑ j, ρ i j) • (f_to_vec dim f * (f_to_vec dim f)ᴴ) := by
        simp only [Finset.sum_smul]

/-- ★ **Cells that cover the register pin a unit-trace state.**  `L` names every wire below `dim`
with the bit of `f`; a state of trace `1` stabilised by `L` is `|f⟩⟨f|`.  No range or consistency
hypothesis on `L`: a cell outside the register, or one against `f`, leaves only the zero matrix. -/
theorem satCells_cover_pure {dim : Nat} (L : List (Nat × Bool)) (f : BasisFn)
    (hcov : ∀ q, q < dim → (q, f q) ∈ L)
    {ρ : DensityMat dim} (htr : Matrix.trace ρ = 1) (h : satCells dim L ρ) :
    ρ = f_to_vec dim f * (f_to_vec dim f)ᴴ := by
  have hL : ∀ p ∈ L, p.1 < dim := by
    intro p hp
    by_contra hge
    have hz : cellsProj dim L = 0 := cellsProj_eq_zero_of_out L p hp (Nat.le_of_not_lt hge)
    have h' : cellsProj dim L * ρ * (cellsProj dim L)ᴴ = ρ := h
    rw [hz, Matrix.zero_mul, Matrix.zero_mul] at h'
    rw [← h', Matrix.trace_zero] at htr
    exact zero_ne_one htr
  have hs := satCells_cover_smul L f hL hcov ρ h
  have ht : Matrix.trace (f_to_vec dim f * (f_to_vec dim f)ᴴ) = 1 := trace_pureOf dim f
  have h1 : (∑ i, ∑ j, ρ i j) = 1 := by
    have e := congrArg Matrix.trace hs
    rw [Matrix.trace_smul, ht, smul_eq_mul, mul_one, htr] at e
    exact e.symm
  calc ρ = (∑ i, ∑ j, ρ i j) • (f_to_vec dim f * (f_to_vec dim f)ᴴ) := hs
    _ = f_to_vec dim f * (f_to_vec dim f)ᴴ := by rw [h1, one_smul]

/-- The same for a valid state. -/
theorem valid_satCells_cover {dim : Nat} (L : List (Nat × Bool)) (f : BasisFn)
    (hcov : ∀ q, q < dim → (q, f q) ∈ L)
    {ρ : DensityMat dim} (hv : ValidState ρ) (h : satCells dim L ρ) :
    ρ = f_to_vec dim f * (f_to_vec dim f)ᴴ :=
  satCells_cover_pure L f hcov hv.2 h

end FormalRV.QParamSpec.Hoare

#verify_clean FormalRV.QParamSpec.Hoare.satCells_cover_smul
#verify_clean FormalRV.QParamSpec.Hoare.satCells_cover_pure
#verify_clean FormalRV.QParamSpec.Hoare.valid_satCells_cover
