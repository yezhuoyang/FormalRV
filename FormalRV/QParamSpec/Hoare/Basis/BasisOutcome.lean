import FormalRV.QParamSpec.Hoare.Measure.MeasuringRow

/-!
# Born marginals from deterministic measurement rows

This module transports deterministic measurement rows to the Born marginal of a coherent caller; the
rows include arbitrary spectators. Positivity of the channel's dual rules out uncontrolled
off-diagonal contributions, and no basis-to-superposition shortcut is assumed. The main results are
`mul_cellsProj_eq_of_basis_action`, `record_marginal_of_full_basis_rows` and
`sum_bandReadsProb_eq_trace`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open scoped BigOperators Classical ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail (strideWires bitWord_lt)
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open Matrix

/-- Matrix actions agreeing on every admitted basis label agree on its cell subspace. -/
theorem mul_cellsProj_eq_of_basis_action {dim : Nat} (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < dim) (E Q : Square dim)
    (h : ∀ a : Nat → Bool, (∀ p ∈ L, a p.1 = p.2) →
      E * f_to_vec dim a = Q * f_to_vec dim a) :
    E * cellsProj dim L = Q * cellsProj dim L := by
  apply ext_of_mul_basis
  intro j
  rw [basis_vector_eq_f_to_vec_nat_to_funbool, Matrix.mul_assoc, Matrix.mul_assoc,
    cellsProj_mul_f_to_vec dim L hL]
  by_cases hj : cellsInd L (nat_to_funbool dim j.val) = 1
  · rw [hj, one_smul, h _ ((cellsInd_eq_one_iff _ _).mp hj)]
  · rw [cellsInd_eq_zero_of_ne_one _ _ hj, zero_smul, Matrix.mul_zero, Matrix.mul_zero]

/-- A universal deterministic basis row determines the full record marginal on every
matrix supported on its clean input cells, including coherent and correlated inputs. -/
theorem record_marginal_of_full_basis_rows {dim n B CB : Nat}
    (hB : B + n ≤ dim) (hCB : CB + n ≤ dim)
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim)
    (C : BaseCom dim) (hOK : ComOK C)
    (hrow : ∀ a : Nat → Bool, (∀ p ∈ L, a p.1 = p.2) →
      bandReadsProb dim (strideWires CB 1 n) (ewWord B n a)
        (c_eval C (pureOf dim a)) = 1)
    (ρ : DensityMat dim) (hρ : satCells dim L ρ) (w : Nat) (hw : w < 2 ^ n) :
    bandReadsProb dim (strideWires CB 1 n) w (c_eval C ρ) =
      bandReadsProb dim (strideWires B 1 n) w ρ := by
  let P := bandProj dim (strideWires CB 1 n) (Nat.testBit w)
  let E := dualOf C P
  let Q := bandProj dim (strideWires B 1 n) (Nat.testBit w)
  let Z := cellsProj dim L
  have hPH : Pᴴ = P := bandProj_stride_conjTranspose dim CB n w
  have hPI : P * P = P := bandProj_stride_mul_self dim CB n w
  have hEpos : E.PosSemidef := dualOf_posSemidef C (posSemidef_of_proj hPH hPI)
  have hEcompl : (1 - E).PosSemidef := by
    have h := dualOf_posSemidef C (posSemidef_one_sub_proj hPH hPI)
    rwa [dualOf_sub, dualOf_one hOK] at h
  have hEQ : E * Z = Q * Z := by
    apply mul_cellsProj_eq_of_basis_action L hL
    intro a ha
    rw [show Q * f_to_vec dim a =
      (if ewWord B n a = w then (1 : ℂ) else 0) • f_to_vec dim a from
        bandProj_stride_mul_f_to_vec hB w hw a]
    have ht : Matrix.trace (E * pureOf dim a) =
        bandReadsProb dim (strideWires CB 1 n) w (c_eval C (pureOf dim a)) := by
      rw [show E = dualOf C P from rfl, ← trace_mul_c_eval]
      rfl
    by_cases he : ewWord B n a = w
    · rw [ite_eq_left he, one_smul]
      have hz : Matrix.trace ((1 - E) * (f_to_vec dim a * (f_to_vec dim a)ᴴ)) = 0 := by
        change Matrix.trace ((1 - E) * pureOf dim a) = 0
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, trace_pureOf, ht,
          ← he, hrow a ha, sub_self]
      have h := mul_col_eq_zero_of_trace_eq_zero hEcompl _ hz
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
      exact h.symm
    · rw [ite_eq_right he, zero_smul]
      apply mul_col_eq_zero_of_trace_eq_zero hEpos
      change Matrix.trace (E * pureOf dim a) = 0
      rw [ht]
      exact bandReadsProb_eq_zero_of_other_certain hCB
        (c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose _))
        (by rw [c_eval_trace_preserving hOK]; exact trace_pureOf dim a)
        (bitWord_lt _ n) hw he (hrow a ha)
  have hz : Z * ρ * Zᴴ = ρ := hρ
  change Matrix.trace (P * c_eval C ρ) = Matrix.trace (Q * ρ)
  rw [trace_mul_c_eval]
  change Matrix.trace (E * ρ) = _
  calc
    _ = Matrix.trace (E * (Z * ρ * Zᴴ)) := by rw [hz]
    _ = Matrix.trace (Q * (Z * ρ * Zᴴ)) := by
      simp only [← Matrix.mul_assoc]
      rw [hEQ]
    _ = _ := by rw [hz]

/-- The complete finite set of record words has total probability equal to the trace. -/
theorem sum_bandReadsProb_eq_trace {dim B n : Nat} (hB : B + n ≤ dim)
    (ρ : DensityMat dim) :
    (∑ w ∈ Finset.range (2 ^ n), bandReadsProb dim (strideWires B 1 n) w ρ) =
      Matrix.trace ρ := by
  rw [strideWires_one_eq]
  have hws : ∀ q ∈ (List.range n).map (fun j ↦ B + j), q < dim := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hj
    omega
  simp_rw [FormalRV.QParamSpec.BasisReadoutEvent.bandReadsProb_eq_diagonal_sum dim _ _ ρ hws,
    FormalRV.QParamSpec.BasisReadoutEvent.window_pattern_iff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ w ∈ Finset.range (2 ^ n),
        if ewWord B n (nat_to_funbool dim i.val) = w then ρ i i else 0 := by
      apply Finset.sum_congr rfl
      intro w hw
      have he := bitWord_eq_iff (fun j ↦ nat_to_funbool dim i.val (B + j)) n w
        (Finset.mem_range.mp hw)
      by_cases hw' : ewWord B n (nat_to_funbool dim i.val) = w
      · rw [ite_eq_left hw', ite_eq_left (he.mp hw')]
      · rw [ite_eq_right hw', ite_eq_right (mt he.mpr hw')]
    _ = ρ i i := by simp [ewWord, bitWord_lt]

#verify_clean mul_cellsProj_eq_of_basis_action
#verify_clean record_marginal_of_full_basis_rows
#verify_clean sum_bandReadsProb_eq_trace

end FormalRV.QParamSpec.Hoare
