import FormalRV.Compile.Code.CodeRankPlaced
import FormalRV.Compile.Code.CanonicalStabilizer

/-!
# Binary supports of appended merged Pauli declarations

This module computes the binary supports of the actual appended merged Pauli declarations. The new
ancilla has an X coordinate and a zero Z coordinate (`appendVector`, `appendVector_injective`,
`append_support`); keeping both in the ambient vector avoids treating the abstract extra rank coordinate
as a physical qubit without a proved embedding. `rows` and `span` give the check supports, and
`declared_span` and `declared_rank` state the rank formula on the actual signed declaration's full
physical binary supports.
-/

namespace FormalRV.Compile.MergedDeclarationRank

open FormalRV.Framework.PauliSem CodeRankCertificate CodeRankPlaced
open CanonicalStabilizer SignedPauliMatrix
open scoped Classical

/-- Embed old X/Z coordinates and the new X coordinate; the new Z coordinate is zero. -/
def appendVector (n : Nat) : (BinaryVector n × ZMod 2) →ₗ[ZMod 2] BinaryVector (n + 1) where
  toFun v j :=
    if hx : j.val < n then v.1 ⟨j.val, by omega⟩
    else if he : j.val = n then v.2
    else if h : j.val < 2 * n + 1 then v.1 ⟨j.val - 1, by omega⟩
    else 0
  map_add' v w := by ext j; dsimp; split_ifs <;> simp
  map_smul' a v := by ext j; dsimp; split_ifs <;> simp

theorem appendVector_injective (n : Nat) : Function.Injective (appendVector n) := by
  intro v w h
  apply Prod.ext
  · funext i
    by_cases hi : i.val < n
    · have hh := congrFun h ⟨i.val, by omega⟩
      simpa [appendVector, hi] using! hh
    · have hh := congrFun h ⟨i.val + 1, by omega⟩
      have hleft : ¬ i.val + 1 < n := by omega
      have hne : i.val + 1 ≠ n := by omega
      have hright : i.val + 1 < 2 * n + 1 := by omega
      simpa [appendVector, hleft, hne, hright] using! hh
  · have hh := congrFun h ⟨n, by omega⟩
    simpa [appendVector] using! hh

theorem append_support (p : PauliString) (hp : p.ops.length = n) (a : Pauli)
    (ha : a = .I ∨ a = .X) :
    pauliVector (n + 1) (appendAncilla p a) =
      appendVector n (pauliVector n p, if a = .X then 1 else 0) := by
  have old (i : Nat) (hi : i < n) : pauliAt (appendAncilla p a) i = pauliAt p i := by
    simp [pauliAt, appendAncilla,
      List.getElem?_append_left (show i < p.ops.length by omega)]
  have fresh : pauliAt (appendAncilla p a) n = a := by
    simp [pauliAt, appendAncilla, ← hp]
  ext j
  by_cases hx : j.val < n
  · have hm : j.val % (n + 1) = j.val := Nat.mod_eq_of_lt (by omega)
    have hn : j.val % n = j.val := Nat.mod_eq_of_lt hx
    simp [pauliVector, appendVector, hx, hm, hn, show j.val < n + 1 by omega, old _ hx]
  · by_cases he : j.val = n
    · rcases ha with rfl | rfl <;> simp [pauliVector, appendVector, he, fresh]
    · have hlo : n + 1 ≤ j.val := by omega
      have hm : j.val % (n + 1) = j.val - (n + 1) := by
        rw [Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt (by omega)]
      by_cases hz : j.val < 2 * n + 1
      · have hold : (j.val - 1) % n = j.val - (n + 1) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have hb : j.val - (n + 1) < n := by omega
        simp [pauliVector, appendVector, hx, he, show j.val ≤ 2 * n by omega, hm, hold,
          show ¬ j.val < n + 1 by omega, show ¬ j.val - 1 < n by omega,
          old _ hb]
      · have hj : j.val = 2 * n + 1 := by omega
        have hd : j.val - (n + 1) = n := by omega
        rcases ha with rfl | rfl <;>
          simp [pauliVector, appendVector, hx, he, hm, hd,
            show ¬ j.val < n + 1 by omega, fresh, show ¬ j.val ≤ 2 * n by omega]

def rows (c : FormalRV.QEC.StabilizerCode) (i : Fin c.checks.length) : BinaryVector c.n :=
  pauliVector c.n c.checks[i.val]

def span (c : FormalRV.QEC.StabilizerCode) :=
  Submodule.span (ZMod 2) (Set.range (rows c))

private theorem identity_support (n : Nat) : pauliVector n (PauliString.identity n) = 0 := by
  ext j
  simp [pauliVector, pauliAt, PauliString.identity]

private theorem outcome_support (p : PauliString) (b : Bool) :
    pauliVector n (outcomeSign p b) = pauliVector n p := rfl

theorem declared_span (c : FormalRV.QEC.StabilizerCode) (p : PauliString)
    (hc : ∀ S ∈ c.checks, S.ops.length = c.n) (hp : p.ops.length = c.n)
    (connection bare : Bool) :
    span (mergedOutcome c p connection bare) =
      (Submodule.span (ZMod 2) (Set.range
        (MergedRank.merged (K := ZMod 2) (rows c) (pauliVector c.n p)))).map
          (appendVector c.n) := by
  rw [Submodule.map_span, ← Set.range_comp]
  unfold span
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    have hi := List.getElem_mem i.isLt
    change _ ∈ c.checks.map (fun S ↦ appendAncilla S .I) ++ _ at hi
    rcases List.mem_append.mp hi with ho | hn
    · obtain ⟨S, hS, he⟩ := List.mem_map.mp ho
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hS
      refine ⟨some (some j), ?_⟩
      change appendVector c.n (pauliVector c.n c.checks[j.val], 0) = _
      rw [show c.checks[j.val] = S from hj]
      change _ = pauliVector (c.n + 1) _
      rw [← he, append_support S (hc S hS) .I (Or.inl rfl)]
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with he | he
      · refine ⟨none, ?_⟩
        change appendVector c.n (pauliVector c.n p, 1) = pauliVector (c.n + 1) _
        rw [he, outcome_support, append_support p hp .X (Or.inr rfl)]
        rfl
      · refine ⟨some none, ?_⟩
        change appendVector c.n (0, 1) = pauliVector (c.n + 1) _
        rw [he, outcome_support, append_support (n := c.n) (PauliString.identity c.n)
          (by simp [PauliString.identity]) .X (Or.inr rfl), identity_support]
        rfl
  · rintro ⟨i, rfl⟩
    have hin (S : PauliString) (hS : S ∈ (mergedOutcome c p connection bare).checks) :
        pauliVector (c.n + 1) S ∈ Set.range (rows (mergedOutcome c p connection bare)) := by
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hS
      exact ⟨j, congrArg (pauliVector (c.n + 1)) hj⟩
    cases i with
    | none =>
        change appendVector c.n (pauliVector c.n p, 1) ∈ _
        convert hin (outcomeSign (appendAncilla p .X) connection) (by simp [mergedOutcome]) using 1
        rw [outcome_support, append_support p hp .X (Or.inr rfl)]
        rfl
    | some i =>
        cases i with
        | none =>
            change appendVector c.n (0, 1) ∈ _
            convert hin (outcomeSign (appendAncilla (PauliString.identity c.n) .X) bare)
              (by simp [mergedOutcome]) using 1
            rw [outcome_support, append_support (n := c.n) (PauliString.identity c.n)
              (by simp [PauliString.identity]) .X (Or.inr rfl), identity_support]
            rfl
        | some j =>
            change appendVector c.n (pauliVector c.n c.checks[j.val], 0) ∈ _
            convert hin (appendAncilla c.checks[j.val] .I)
              (List.mem_append_left _
                (List.mem_map.mpr ⟨c.checks[j.val], List.getElem_mem j.isLt, rfl⟩)) using 1
            rw [append_support _ (hc _ (List.getElem_mem j.isLt)) .I (Or.inl rfl)]
            rfl

/-- The rank formula is on the actual signed declaration's full physical binary supports. -/
theorem declared_rank (c : FormalRV.QEC.StabilizerCode) (p : PauliString)
    (hc : ∀ S ∈ c.checks, S.ops.length = c.n) (hp : p.ops.length = c.n)
    (connection bare : Bool) :
    Module.finrank (ZMod 2) (span (mergedOutcome c p connection bare)) =
      Module.finrank (ZMod 2) (span c) +
        if pauliVector c.n p ∈ span c then 1 else 2 := by
  classical
  rw [declared_span c p hc hp]
  let S := Submodule.span (ZMod 2) (Set.range
    (MergedRank.merged (K := ZMod 2) (rows c) (pauliVector c.n p)))
  have he : Module.finrank (ZMod 2) (S.map (appendVector c.n)) =
      Module.finrank (ZMod 2) S :=
    (Submodule.equivMapOfInjective (appendVector c.n)
      (appendVector_injective c.n) S).finrank_eq.symm
  apply he.trans
  obtain ⟨v, _, hs, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq
    (ZMod 2) (Set.range (rows c))
  apply (congrArg (fun W : Submodule (ZMod 2) (BinaryVector c.n × ZMod 2) ↦
    Module.finrank (ZMod 2) W)
    (CodeRankAddressed.merged_span_congr _ _ hs.symm (pauliVector c.n p))).trans
  by_cases h : pauliVector c.n p ∈ span c
  · rw [ite_eq_left h, MergedRank.merged_rank_of_mem _ _ hi (by simpa [← hs, span] using! h)]
    simp [span]
    rfl
  · rw [ite_eq_right h, MergedRank.merged_rank _ _ hi (by simpa [← hs, span] using! h)]
    simp [span]
    rfl

#verify_clean appendVector_injective
#verify_clean append_support
#verify_clean declared_span
#verify_clean declared_rank

end FormalRV.Compile.MergedDeclarationRank

