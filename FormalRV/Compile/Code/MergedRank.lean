import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import FormalRV.Verifier.ProofGate

/-!
# Logical dimension of a canonical merge

Stabilizer supports are vectors over GF(2); the argument works over any field. The independent
input stabilizers are `s`, and `p` must be a genuine logical operator, outside their span.
The extra coordinate records the X component on the new surgery ancilla (its Z component is
zero on every generator). The merged generators are the old rows, `(p, 1)` and `(0, 1)`.

Their rank increases by exactly two. With one new physical qubit, the encoded dimension therefore
decreases by exactly one. The input physical qubit count and stabilizers must describe the direct
sum of distinct operand blocks: selecting two logicals in one block does not copy that block.
Commutation and the signed quantum instrument are proved separately.
-/

namespace FormalRV.Compile.MergedRank

open Submodule Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Input stabilizers extended by the identity on the surgery ancilla. -/
def lifted (s : ι → V) (i : ι) : V × K := (s i, 0)

/-- The bare ancilla check and all lifted input stabilizers. -/
def withBare (s : ι → V) : Option ι → V × K
  | none => (0, 1)
  | some i => lifted s i

/-- The connection check, bare check, and all original stabilizers. -/
def merged (s : ι → V) (p : V) : Option (Option ι) → V × K
  | none => (p, 1)
  | some i => withBare s i

private theorem lifted_independent (s : ι → V) (hs : LinearIndependent K s) :
    LinearIndependent K (lifted (K := K) s) := by
  exact hs.map' (LinearMap.inl K V K)
    (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective)

private theorem bare_not_in_span (s : ι → V) :
    (0, 1) ∉ span K (Set.range (lifted (K := K) s)) := by
  have hle : span K (Set.range (lifted s)) ≤ (LinearMap.snd K V K).ker := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    simp [lifted]
  intro h
  have hz : (1 : K) = 0 := hle h
  exact one_ne_zero hz

private theorem withBare_independent (s : ι → V) (hs : LinearIndependent K s) :
    LinearIndependent K (withBare (K := K) s) := by
  apply linearIndependent_option.mpr
  simpa [Function.comp_def, withBare] using
    And.intro (lifted_independent s hs) (bare_not_in_span s)

/-- A genuine logical target adds two independent merged checks, including the ancilla check. -/
theorem merged_independent (s : ι → V) (p : V) (hs : LinearIndependent K s)
    (hp : p ∉ span K (Set.range s)) : LinearIndependent K (merged (K := K) s p) := by
  have hb := withBare_independent s hs
  apply linearIndependent_option.mpr
  constructor
  · simpa [Function.comp_def, merged] using hb
  change (p, 1) ∉ span K (Set.range (withBare (K := K) s))
  have hle : span K (Set.range (withBare (K := K) s)) ≤
      (span K (Set.range s)).comap (LinearMap.fst K V K) := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | none => exact (span K (Set.range s)).zero_mem
    | some i => exact (subset_span (Set.mem_range_self i) : s i ∈ span K (Set.range s))
  intro hc
  exact hp (hle hc)

/-- Two new independent stabilizers, regardless of the number of source Pauli factors. -/
theorem merged_rank [Fintype ι] (s : ι → V) (p : V) (hs : LinearIndependent K s)
    (hp : p ∉ span K (Set.range s)) :
    finrank K (span K (Set.range (merged (K := K) s p))) = Fintype.card ι + 2 := by
  simpa [Nat.add_assoc] using finrank_span_eq_card (merged_independent s p hs hp)

/-- `n + 1 - rank(merged) = (n - rank(input)) - 1`: one logical degree is measured.
This is the stabilizer dimension formula, with no asserted distance or noise guarantee. -/
theorem merged_logical_count [Fintype ι] (n : Nat) (s : ι → V) (p : V)
    (hs : LinearIndependent K s) (hp : p ∉ span K (Set.range s)) :
    n + 1 - finrank K (span K (Set.range (merged (K := K) s p))) =
      (n - Fintype.card ι) - 1 := by
  rw [merged_rank s p hs hp]
  omega

/-- A target already in the stabilizer span adds no information beyond the bare ancilla
check. This equality does not require a finite family or independent input generators. -/
theorem merged_span_of_mem (s : ι → V) (p : V) (hp : p ∈ span K (Set.range s)) :
    span K (Set.range (merged (K := K) s p)) =
      span K (Set.range (withBare (K := K) s)) := by
  have hlift : span K (Set.range s) ≤
      (span K (Set.range (withBare (K := K) s))).comap (LinearMap.inl K V K) := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (subset_span ⟨some i, rfl⟩ :
      (s i, 0) ∈ span K (Set.range (withBare (K := K) s)))
  have hconnection : (p, 1) ∈ span K (Set.range (withBare (K := K) s)) := by
    have hbare := (subset_span ⟨none, rfl⟩ :
      (0, 1) ∈ span K (Set.range (withBare (K := K) s)))
    simpa using (span K (Set.range (withBare (K := K) s))).add_mem (hlift hp) hbare
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | none => exact hconnection
    | some i => exact subset_span ⟨i, rfl⟩
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact subset_span ⟨some i, rfl⟩

/-- Any stabilizer target, including a nonzero product of input stabilizers, adds exactly
one independent check: the new ancilla. Only the input basis index must be finite. -/
theorem merged_rank_of_mem [Fintype ι] (s : ι → V) (p : V)
    (hs : LinearIndependent K s) (hp : p ∈ span K (Set.range s)) :
    finrank K (span K (Set.range (merged (K := K) s p))) = Fintype.card ι + 1 := by
  rw [merged_span_of_mem s p hp]
  simpa using finrank_span_eq_card (withBare_independent s hs)

/-- Measuring a stabilizer target preserves the original number of encoded qubits. -/
theorem merged_logical_count_of_mem [Fintype ι] (n : Nat) (s : ι → V) (p : V)
    (hs : LinearIndependent K s) (hp : p ∈ span K (Set.range s)) :
    n + 1 - finrank K (span K (Set.range (merged (K := K) s p))) =
      n - Fintype.card ι := by
  rw [merged_rank_of_mem s p hs hp]
  omega

/-- An identity target makes the two new checks equal, so only the ancilla increases rank.
This covers, for example, equal-axis logical factors whose symbolic addresses coincide. -/
theorem merged_rank_identity [Fintype ι] (s : ι → V) (hs : LinearIndependent K s) :
    finrank K (span K (Set.range (merged (K := K) s 0))) = Fintype.card ι + 1 := by
  have hr : Set.range (merged (K := K) s 0) = Set.range (withBare (K := K) s) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | none => exact ⟨none, rfl⟩
      | some i => exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨some i, rfl⟩
  rw [hr]
  simpa using finrank_span_eq_card (withBare_independent s hs)

/-- Measuring identity preserves the original number of encoded qubits. -/
theorem merged_identity_logical_count [Fintype ι] (n : Nat) (s : ι → V)
    (hs : LinearIndependent K s) :
    n + 1 - finrank K (span K (Set.range (merged (K := K) s 0))) = n - Fintype.card ι := by
  rw [merged_rank_identity s hs]
  omega

#verify_clean merged_independent
#verify_clean merged_rank
#verify_clean merged_logical_count
#verify_clean merged_span_of_mem
#verify_clean merged_rank_of_mem
#verify_clean merged_logical_count_of_mem
#verify_clean merged_rank_identity
#verify_clean merged_identity_logical_count

end FormalRV.Compile.MergedRank
