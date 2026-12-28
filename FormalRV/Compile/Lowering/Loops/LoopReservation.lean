import FormalRV.Compile.Artifact.ArtifactSurface
import FormalRV.Compile.Lowering.Resources.ResourcePitch

/-!
# Native loop reservation for single-trip slots

This module defines the shared native loop reservation `reserved`, which admits an unconditional
slot only after `atMostOne` checks that the actual natural trip count (`actual`) is at most one
(`singleton`); a guard-looking binder is a hint, not evidence. `atMostOne_sound`, `singleton_bound`,
`covers`, `iteration_room` and `later_allocation_separated` prove that the reserved extent covers
every iteration and keeps later allocations separate; the same admitted extent is consumed by
totals, R2 allocation and SSA probing. `name_only_reservation_collides`, `three_trips_preserved` and
`zero_modulus_not_boolean` are concrete checks of the rule.
-/

namespace FormalRV.Compile.LoopReservation
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation

def atMostOne : IdxExpr → Bool
  | .lit n => n ≤ 1
  | .sub a _ => atMostOne a
  | .mul a b => atMostOne a && atMostOne b
  | .mod _ (.lit n) => n == 1 || n == 2
  | _ => false

theorem atMostOne_sound (accepted : atMostOne e = true)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) : e.eval env arrays ≤ 1 := by
  induction e with
  | lit n => simpa [atMostOne, nexpr_eval] using accepted
  | sub a b ih _ =>
      exact (Nat.sub_le _ _).trans (ih accepted)
  | mul a b ih jh =>
      have both : atMostOne a = true ∧ atMostOne b = true := by
        simpa [atMostOne] using accepted
      simpa [nexpr_eval] using Nat.mul_le_mul (ih both.1) (jh both.2)
  | mod a b ia ib =>
      cases b with
      | lit n =>
        have h : n = 1 ∨ n = 2 := by simpa [atMostOne] using accepted
        rcases h with rfl | rfl
        · exact Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 1))
        · have h := Nat.mod_lt (a.eval env arrays) (by decide : 0 < 2)
          simpa only [nexpr_eval] using (show a.eval env arrays % 2 ≤ 1 by omega)
      | _ => simp [atMostOne] at accepted
  | _ => simp [atMostOne] at accepted

def actual (lo hi : IdxExpr) : IdxExpr := ArtifactSurface.foldIndex (.sub hi lo)

def singleton (hint : Bool) (lo hi : IdxExpr) : Bool := hint && atMostOne (actual lo hi)

def reserved (hint : Bool) (lo hi : IdxExpr) : IdxExpr :=
  if singleton hint lo hi then .lit 1 else actual lo hi

theorem actual_eval (lo hi : IdxExpr) (env : String → Nat) (arrays : Core.Symbolic.ArrEnv) :
    (actual lo hi).eval env arrays = hi.eval env arrays - lo.eval env arrays := by
  simp [actual, ArtifactSurface.foldIndex_correct, nexpr_eval]

theorem singleton_bound (accepted : singleton hint lo hi = true)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    hi.eval env arrays - lo.eval env arrays ≤ 1 := by
  rw [← actual_eval]
  have h : hint = true ∧ atMostOne (actual lo hi) = true := by
    simpa only [singleton, Bool.and_eq_true] using accepted
  exact atMostOne_sound h.2 env arrays

/-- Every actual iteration fits the reserved iteration count, independently of the name hint. -/
theorem covers (hint : Bool) (lo hi : IdxExpr)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    hi.eval env arrays - lo.eval env arrays ≤ (reserved hint lo hi).eval env arrays := by
  unfold reserved
  split
  · exact singleton_bound (by assumption) env arrays
  · rw [actual_eval]

theorem iteration_room (hint : Bool) (lo hi : IdxExpr)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) (base pitch i : Nat)
    (inside : i < hi.eval env arrays - lo.eval env arrays)
    (width : span.2 ≤ pitch) :
    (ResourcePitch.band base pitch i span).2 ≤
      base + (reserved hint lo hi).eval env arrays * pitch := by
  exact (ResourcePitch.bounded inside width).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right pitch (covers hint lo hi env arrays)) base)

theorem later_allocation_separated (hint : Bool) (lo hi : IdxExpr)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) (base pitch i width : Nat)
    (inside : i < hi.eval env arrays - lo.eval env arrays) (room : span.2 ≤ pitch) :
    disjoint (ResourcePitch.band base pitch i span)
      (base + (reserved hint lo hi).eval env arrays * pitch,
        base + (reserved hint lo hi).eval env arrays * pitch + width) :=
  Or.inl (iteration_room hint lo hi env arrays base pitch i inside room)

theorem name_only_reservation_collides :
    ¬ disjoint (ResourcePitch.band 0 1 1 (0, 1)) (1, 2) := by decide +kernel

theorem three_trips_preserved : reserved true (.lit 0) (.lit 3) = .lit 3 := by
  decide +kernel

theorem zero_modulus_not_boolean : atMostOne (.mod (.var "n") (.lit 0)) = false := by
  decide +kernel

#verify_clean atMostOne_sound
#verify_clean actual_eval
#verify_clean singleton_bound
#verify_clean covers
#verify_clean iteration_room
#verify_clean later_allocation_separated
#verify_clean name_only_reservation_collides
#verify_clean three_trips_preserved
#verify_clean zero_modulus_not_boolean
end FormalRV.Compile.LoopReservation
