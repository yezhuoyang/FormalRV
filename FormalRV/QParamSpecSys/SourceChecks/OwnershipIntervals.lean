import FormalRV.QParamSpecSys.SourceChecks.SourceOwnership

/-! Consecutive ownership scopes compose without comparing every pair of private
regions. Bounds are about the existing regions, including call returns and
zero-duration release events; no new overlap convention is introduced. -/
namespace FormalRV.QParamSpecSys.OwnershipIntervals
open SourceOwnership

def Bounds (regions : List Region) (lower upper : Nat) : Prop :=
  ∀ region ∈ regions, lower ≤ region.start ∧ region.start ≤ region.finish ∧ region.finish ≤ upper

theorem before_compatible (a b : Region) (wellFormed : a.start ≤ a.finish)
    (before : a.finish ≤ b.start) : compatible a b = true := by
  have separated : ¬ max a.start b.start < min a.finish b.finish := by omega
  have noPoint : ¬ b.start < a.start := by omega
  have noInterior : ¬ b.start < a.finish := by omega
  cases ha : a.isCall <;> cases hb : b.isCall <;>
    simp [compatible, interferes, ha, hb, separated, noPoint, noInterior]

theorem append_bounds (a b : List Region) (alo ahi blo bhi : Nat)
    (left : Bounds a alo ahi) (right : Bounds b blo bhi) :
    Bounds (a ++ b) (min alo blo) (max ahi bhi) := by
  intro region member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨low, wellFormed, high⟩ := left region member
    exact ⟨(Nat.min_le_left _ _).trans low, wellFormed, high.trans (Nat.le_max_left _ _)⟩
  · obtain ⟨low, wellFormed, high⟩ := right region member
    exact ⟨(Nat.min_le_right _ _).trans low, wellFormed, high.trans (Nat.le_max_right _ _)⟩

theorem ordered_append (a b : List Region) (alo ahi blo bhi : Nat)
    (left : Safe a) (right : Safe b) (leftBounds : Bounds a alo ahi)
    (rightBounds : Bounds b blo bhi) (ordered : ahi ≤ blo) : Safe (a ++ b) := by
  apply List.pairwise_append.mpr
  refine ⟨left, right, ?_⟩
  intro x hx y hy
  obtain ⟨_, wellFormed, high⟩ := leftBounds x hx
  obtain ⟨low, _, _⟩ := rightBounds y hy
  exact before_compatible x y wellFormed (high.trans (ordered.trans low))

#verify_clean before_compatible
#verify_clean append_bounds
#verify_clean ordered_append
end FormalRV.QParamSpecSys.OwnershipIntervals
