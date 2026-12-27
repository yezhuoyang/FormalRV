import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupCells

/-!
# Names used by a coherent consumer of the lookup row

This module defines the names a coherent consumer of the lookup row uses: the looked-up output word
`output`, the amplitude-extended context `ampCtx`, and the released record band `released`, owned on entry
and unnamed on exit (`mem_released`). `state_spectator` shows that the lookup's state leaves every wire
outside the owned bands to the spectator. With the row at spectator scope a coherent consumer applies the
row directly at the collected amplitude, so nothing here polarizes.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLookupCoherentUse

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open HoareLookupWriters HoareLookupContract LookupPP
open ResourceProof (gDefs)

noncomputable def output (v : String → Nat) (tanf : Nat → Nat) (addr y : Nat) : Nat :=
  xorNN (v "W") y (AnfFold.anfFoldN tanf (v "a") (v "W") (v "tOff") addr (2 ^ v "a"))

def ampCtx (c : Ctx) (α : Nat → ℂ) : Ctx := { c with amps := ("α", α) :: c.amps }

theorem state_spectator (v : String → Nat) (a y q : Nat) (hq : q ∉ owned v true) :
    state v a y q = false := by
  have hs : (∀ j < v "a", q ≠ v "addrBase" + j) ∧
      (∀ j < v "W", q ≠ v "posBase" + v "posStride" * j) ∧
      (∀ j < 2 ^ v "a", q ≠ v "ppBase" + j) ∧
      (∀ j < records v, q ≠ v "cb" + j) := by
    simpa only [owned, ite_true, List.mem_append, strideWires, List.mem_map,
      List.mem_range, Nat.one_mul, not_or, not_exists, not_and, ne_eq, eq_comm,
      and_assoc] using! hq
  exact state_off v a y q hs.2.1 hs.1

/-- the record band the release measures: owned on entry, unnamed on exit -/
noncomputable def released (v : String → Nat) : List Nat :=
  (restWires (v "dim") (owned v false)).filter (fun q ↦ decide (q ∈ owned v true))

theorem mem_released (v : String → Nat) (h : Layout v) (q : Nat) :
    q ∈ released v ↔ v "cb" ≤ q ∧ q < recEnd v := by
  have hre : recEnd v = v "cb" + records v := rfl
  simp only [released, List.mem_filter, restWires, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, hnot⟩, hown⟩
    rw [mem_owned] at hown hnot
    rcases hown with hq | hq | hq | ⟨_, j, hj, rfl⟩
    · exact absurd (Or.inl hq) hnot
    · exact absurd (Or.inr (Or.inl hq)) hnot
    · exact absurd (Or.inr (Or.inr (Or.inl hq))) hnot
    · exact ⟨by omega, by omega⟩
  · rintro ⟨hlo, hhi⟩
    have hrf := h.records_fit
    refine ⟨⟨by omega, fun hown ↦ ?_⟩, ?_⟩
    · have := owned_below v h q hown; omega
    · rw [mem_owned]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, q - v "cb", by omega, by omega⟩))

#verify_clean state_spectator
#verify_clean mem_released

end FormalRV.Audit.Gidney2025.HoareLookupCoherentUse
