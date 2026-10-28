import FormalRV.PPM.Semantics.PPMOperational

/-!
# Parametric laws of the PPM stabilizer semantics

This module proves laws of the Gottesman update of `PPMOperational` that hold for every stabilizer
state and every measured Pauli. On one qubit, commutation is symmetric (`Pauli.commutes_comm`) and
bilinear over multiplication (`Pauli.commutes_mul`). A measurement keeps the number of generators
(`apply_PPM_pos_length`, `apply_PPM_neg_length`), makes `P` or `-P` a generator when `P`
anticommutes with one (`apply_PPM_pos_mem`, `apply_PPM_neg_mem`), and its two outcome branches give
the same Pauli operators with different signs only (`apply_PPM_outcome_independent_ops`), which is
the deferred Pauli frame law. The bridge from the stabilizer layer to state vectors is not part of
this module.

`PPMOperational` checks its laws only on concrete instances by `decide`. The `n`-qubit laws built on
`Pauli.commutes_mul` (symmetry and bilinearity of `commutes` over `PauliString.mul`, preservation of
pairwise commutation) are proved in `PPMUpdateInvariants.lean`.
-/

namespace FormalRV.Framework.PPMOp

open FormalRV.Framework.PauliSem

/-! ## §1. Commutation is symmetric (general). -/

theorem Pauli.commutes_comm (a b : Pauli) :
    Pauli.commutes a b = Pauli.commutes b a := by
  cases a <;> cases b <;> rfl

/-! ## §2. Single-qubit bilinearity of commutation (general).

    The symplectic-form bilinearity: the product `a·b`
    anticommutes with `c` iff exactly one of `a, b` does.
    Decidable over the 4³ = 64-case Pauli table — this is the
    algebraic fact the Gottesman update relies on (multiplying
    an anticommuting generator by the chosen one restores
    commutation). -/
theorem Pauli.commutes_mul (a b c : Pauli) :
    Pauli.commutes (Pauli.mul a b).2 c
      = (Pauli.commutes a c == Pauli.commutes b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## §3. A PPM preserves the number of stabilizer generators.

    Both Gottesman branches either leave the state unchanged
    (deterministic measurement) or rewrite it by a length-
    preserving `map` over the indexed generators.  Hence the
    generator count — and with it the logical dimension /
    stabilizer rank — is invariant under any PPM. -/

theorem apply_PPM_pos_length (s : StabilizerState) (P : PauliString) :
    (apply_PPM_pos s P).length = s.length := by
  unfold apply_PPM_pos
  split
  · rfl
  · split
    · rfl
    · simp

theorem apply_PPM_neg_length (s : StabilizerState) (P : PauliString) :
    (apply_PPM_neg s P).length = s.length := by
  unfold apply_PPM_neg
  split
  · rfl
  · split
    · rfl
    · simp

/-! ## §4. Projective-measurement membership.

    When the measured Pauli `P` anticommutes with some generator
    (so the outcome is genuinely random and the state is
    projected), `P` (resp. `-P` for the −1 branch) becomes a
    generator of the post-measurement stabilizer — i.e. the
    state is projected onto the corresponding `±1` eigenspace of
    `P`.  This is the defining semantic property of a projective
    Pauli measurement, here parametric in the state and `P`. -/

theorem apply_PPM_pos_mem (s : StabilizerState) (P : PauliString) (i : Nat)
    (hi : find_anticommuting s P = some i) (hlt : i < s.length) :
    P ∈ apply_PPM_pos s P := by
  simp only [apply_PPM_pos, hi, List.getElem?_eq_getElem hlt]
  refine List.mem_map.mpr ⟨(s[i], i), ?_, ?_⟩
  · exact List.mem_iff_getElem.mpr
      ⟨i, by simpa using hlt, by simp [List.getElem_zipIdx]⟩
  · simp

theorem apply_PPM_neg_mem (s : StabilizerState) (P : PauliString) (i : Nat)
    (hi : find_anticommuting s P = some i) (hlt : i < s.length) :
    P.neg ∈ apply_PPM_neg s P := by
  simp only [apply_PPM_neg, hi, List.getElem?_eq_getElem hlt]
  refine List.mem_map.mpr ⟨(s[i], i), ?_, ?_⟩
  · exact List.mem_iff_getElem.mpr
      ⟨i, by simpa using hlt, by simp [List.getElem_zipIdx]⟩
  · simp

/-! ## §5. The deferred-Pauli-frame law: the outcome affects only signs.

    The `+1` and `−1` measurement branches (`apply_PPM_pos` /
    `apply_PPM_neg`) have IDENTICAL structure — they differ ONLY in the
    sign of the inserted generator (`P` vs `−P`).  Hence the Pauli
    *operators* of the post-measurement stabilizer are completely
    outcome-independent; only the *signs* differ.

    This is the deferred-Pauli-frame principle as a single general
    theorem: in practice one does not apply byproduct corrections
    eagerly — the random outcome contributes only a sign, tracked
    classically in the Pauli frame and commuted to readout at negligible
    cost.  It instantly gives the all-measurement-branch correctness of
    EVERY gadget (the gate's Heisenberg action on the Pauli structure is
    the same on all branches; the per-branch sign is the frame). -/

theorem apply_PPM_outcome_independent_ops (s : StabilizerState) (P : PauliString) :
    (apply_PPM_pos s P).map (·.ops) = (apply_PPM_neg s P).map (·.ops) := by
  unfold apply_PPM_pos apply_PPM_neg
  cases hf : find_anticommuting s P with
  | none => simp only [hf]
  | some i =>
      cases hg : s[i]? with
      | none => simp only [hf, hg]
      | some g_anti =>
          simp only [hf, hg]
          rw [List.map_map, List.map_map]
          apply List.map_congr_left
          rintro ⟨g, j⟩ _
          simp only [Function.comp_apply]
          by_cases h : j = i <;> simp [h, PauliString.neg]

end FormalRV.Framework.PPMOp
