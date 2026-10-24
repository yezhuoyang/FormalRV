import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneLabels

/-!
# Building a lane system

A lane system's owner map is determined by its lanes' regions: a wire belongs to the first lane
whose region holds it (`withOwn`). When the lanes' regions are pairwise disjoint this is the
owner map `LaneGeo` specifies (`withOwn_some`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

namespace LaneSys

variable (L : LaneSys)

instance decReg (k q : Nat) : Decidable (L.Reg k q) := by unfold LaneSys.Reg; infer_instance

/-- the lane system with its owner map read off its lanes' regions -/
def withOwn : LaneSys :=
  { L with own := fun q ↦ (List.range L.K).find? (fun k ↦ decide (L.Reg k q)) }

@[simp] theorem withOwn_v : L.withOwn.v = L.v := rfl
@[simp] theorem withOwn_K : L.withOwn.K = L.K := rfl
@[simp] theorem withOwn_dl : L.withOwn.dl = L.dl := rfl
@[simp] theorem withOwn_ad : L.withOwn.ad = L.ad := rfl
@[simp] theorem withOwn_pp : L.withOwn.pp = L.pp := rfl
@[simp] theorem withOwn_tO : L.withOwn.tO = L.tO := rfl
@[simp] theorem withOwn_rc : L.withOwn.rc = L.rc := rfl

theorem withOwn_Reg (k q : Nat) : L.withOwn.Reg k q ↔ L.Reg k q := Iff.rfl

/-- ★ with pairwise disjoint lane regions, a wire's owner is the lane whose region holds it -/
theorem withOwn_some (hdisj : ∀ k k' q, k < L.K → k' < L.K → L.Reg k q → L.Reg k' q → k = k')
    (q k : Nat) : L.withOwn.own q = some k ↔ k < L.K ∧ L.Reg k q := by
  show (List.range L.K).find? (fun k ↦ decide (L.Reg k q)) = some k ↔ _
  constructor
  · intro h
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    exact ⟨List.mem_range.mp hm, of_decide_eq_true hp⟩
  · rintro ⟨hk, hr⟩
    cases hf : (List.range L.K).find? (fun k ↦ decide (L.Reg k q)) with
    | none =>
      exact absurd hf (by
        intro h
        have := List.find?_eq_none.mp h k (List.mem_range.mpr hk)
        exact this (decide_eq_true hr))
    | some k' =>
      have hm := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hp : decide (L.Reg k' q) = true :=
        List.find?_some (p := fun k ↦ decide (L.Reg k q)) hf
      rw [hdisj k' k q hm hk (of_decide_eq_true hp) hr]

end LaneSys

#verify_clean LaneSys.withOwn_some

end FormalRV.Audit.Gidney2025Fixed.Lanes
