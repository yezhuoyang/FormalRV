import FormalRV.QEC.LatticeSurgery.LDPCSurgery
import FormalRV.QEC.CSSCode

/-! A passing surgery verifier produces a well-shaped, commuting merged CSS code.

This concerns code validity. It does not establish its advertised distance, logical dimension,
or that a merge and split implements the source instrument. Those are separate obligations.
-/

namespace FormalRV.Framework.LDPC.SurgeryGadget

open FormalRV.QEC FormalRV.Framework.PPMOp

/-- The actual merged check matrices, rather than a name or an asserted `[[n,k,d]]` triple. -/
def mergedCode (g : SurgeryGadget) : CSSCode :=
  ⟨g.merged_n, g.merged_hx, g.merged_hz⟩

private theorem hcat_cols (a b : BoolMat) (n m : Nat)
    (ha : matrix_has_n_cols a n = true) (hb : matrix_has_n_cols b m = true) :
    matrix_has_n_cols (hcat a b) (n + m) = true := by
  induction a generalizing b with
  | nil => rfl
  | cons row rest ih =>
    cases b with
    | nil => rfl
    | cons col tail =>
      simp only [hcat, List.zipWith_cons_cons, matrix_has_n_cols, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq] at ha hb ⊢
      exact ⟨by simp [ha.1, hb.1], ih tail ha.2 hb.2⟩

private theorem pad_right_cols (a : BoolMat) (n m : Nat)
    (ha : matrix_has_n_cols a n = true) :
    matrix_has_n_cols (a.map (fun row ↦ row ++ zero_vec m)) (n + m) = true := by
  simp only [matrix_has_n_cols, List.all_eq_true, decide_eq_true_eq] at ha ⊢
  intro row hr
  obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hr
  simp [ha r hr_mem, zero_vec]

private theorem pad_left_cols (a : BoolMat) (n m : Nat)
    (ha : matrix_has_n_cols a m = true) :
    matrix_has_n_cols (a.map (fun row ↦ zero_vec n ++ row)) (n + m) = true := by
  simp only [matrix_has_n_cols, List.all_eq_true, decide_eq_true_eq] at ha ⊢
  intro row hr
  obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hr
  simp [ha r hr_mem, zero_vec]

/-- Matrix shape checks on all four blocks imply shape of both merged matrices. -/
theorem mergedCode_well_shaped (g : SurgeryGadget) (h : g.dimensions_consistent = true) :
    g.mergedCode.well_shaped = true := by
  simp only [dimensions_consistent, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hX, hZ⟩, haX⟩, haZ⟩, _⟩, hcX⟩, _⟩, hcZ⟩, _⟩, _⟩ := h
  have topX := pad_right_cols _ _ g.ancilla_n hX
  have botX := hcat_cols _ _ _ _ hcX haX
  have topZ := hcat_cols _ _ _ _ hZ hcZ
  have botZ := pad_left_cols _ g.data_code.n _ haZ
  simp only [mergedCode, CSSCode.well_shaped, merged_hx, merged_hz, merged_n, vcat,
    matrix_has_n_cols, List.all_append, Bool.and_eq_true] at topX botX topZ botZ ⊢
  exact ⟨⟨topX, botX⟩, topZ, botZ⟩

/-- Accepted merged codes have mutually commuting X and Z checks. -/
theorem verified_merged_css (g : SurgeryGadget) (h : g.verify_surgery_gadget = true) :
    g.mergedCode.css_condition = true := by
  simp only [verify_surgery_gadget, Bool.and_eq_true] at h
  exact h.1.2

/-- Acceptance certifies the actual merged code's complete structural validity. -/
theorem verified_merged_valid (g : SurgeryGadget) (h : g.verify_surgery_gadget = true) :
    g.mergedCode.valid = true := by
  have hcss := verified_merged_css g h
  simp only [verify_surgery_gadget, Bool.and_eq_true] at h
  simp only [CSSCode.valid, Bool.and_eq_true]
  exact ⟨mergedCode_well_shaped g h.1.1.1.1, hcss⟩

/-- Syndrome extraction of every accepted merged code measures a valid stabilizer family. -/
theorem verified_merged_stabilizers (g : SurgeryGadget)
    (h : g.verify_surgery_gadget = true) :
    StabilizerState.valid g.mergedCode.toStabilizers g.merged_n = true := by
  have hv := verified_merged_valid g h
  simp only [CSSCode.valid, Bool.and_eq_true] at hv
  exact (CSSCode.syndrome_circuit_implements_code g.mergedCode hv.1).mpr hv.2

/-- A one-qubit attempted merge with anticommuting `X` and `Z` checks. -/
def anticommutingMerge : SurgeryGadget where
  data_code := ⟨1, 0, 1, [], [[true]]⟩
  ancilla_n := 0
  ancilla_hx := [[]]
  ancilla_hz := []
  conn_x := [[true]]
  conn_z := [[]]
  tau_s := 1
  target_pauli := [true]
  span_witness := [true]
  merged_qldpc_bound := 1

/-- Dimensions, rounds, sparsity and target parity alone admitted a non-code. -/
theorem anticommutingMerge_passes_old_checks :
    anticommutingMerge.dimensions_consistent = true ∧
    anticommutingMerge.tau_s_sufficient = true ∧
    anticommutingMerge.merged_is_qldpc = true ∧
    anticommutingMerge.targets_logical_correctly = true := by decide

/-- The strengthened verifier rejects that same non-code. -/
theorem anticommutingMerge_rejected :
    anticommutingMerge.verify_surgery_gadget = false := by decide

end FormalRV.Framework.LDPC.SurgeryGadget
