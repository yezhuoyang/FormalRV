import FormalRV.QParamSpecSys.SourceChecks.OwnershipIntervals
import FormalRV.QParamSpecSys.SourceChecks.OwnershipAssembly

/-! Assemble source ownership for arbitrary mixed loop bodies from local safe regions and
ordered bounds. Callee footprints remain in their original regions; no pairwise footprint
scan is required when one scope finishes before the next starts. -/
namespace FormalRV.QParamSpecSys.OwnershipLoopAssembly
open FormalRV.System.SysProg Materialize SourceOwnership
set_option autoImplicit false

theorem ordered (regions : Nat → List Region) (lower upper : Nat → Nat) (n : Nat)
    (safe : ∀ i, i < n → Safe (regions i))
    (bounds : ∀ i, i < n → OwnershipIntervals.Bounds (regions i) (lower i) (upper i))
    (before : ∀ i j, i < j → j < n → upper i ≤ lower j) :
    Safe ((List.range n).flatMap regions) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      apply List.pairwise_append.mpr
      refine ⟨ih (fun i hi ↦ safe i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ bounds i (Nat.lt_succ_of_lt hi))
        (fun i j hij hj ↦ before i j hij (Nat.lt_succ_of_lt hj)), safe n (Nat.lt_succ_self n), ?_⟩
      intro a member b present
      obtain ⟨i, inside, member⟩ := List.mem_flatMap.mp member
      have hi := List.mem_range.mp inside
      obtain ⟨_, valid, finish⟩ := bounds i (Nat.lt_succ_of_lt hi) a member
      obtain ⟨start, _, _⟩ := bounds n (Nat.lt_succ_self n) b present
      exact OwnershipIntervals.before_compatible a b valid
        (finish.trans ((before i n hi (Nat.lt_succ_self n)).trans start))

theorem exposed {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset first count step : Nat} {binder : String} {body : SysProg}
    {lo hi : FormalRV.QEC.Parametric.IdxExpr} {period : Time}
    (regions : Nat → List Region)
    (firstEq : lo.eval (envOf (locals ++ globals)) = first)
    (countEq : hi.eval (envOf (locals ++ globals)) - lo.eval (envOf (locals ++ globals)) = count)
    (stepEq : period.toNs (envOf (locals ++ globals)) = step)
    (trips : ∀ i, i < count → Exposes timing gadgets globals ((binder, first + i) :: locals)
      active (offset + i * step) body (regions i)) :
    Exposes timing gadgets globals locals active offset (.forRange binder lo hi period body)
      ((List.range count).flatMap regions) := by
  have actual : ((List.range count).map (fun i ↦ (i, regions i))).flatMap Prod.snd =
      (List.range count).flatMap regions := by simp only [List.flatMap_map]
  rw [← actual]
  apply Exposes.loop
  · simp only [List.map_map, Function.comp_def, countEq]
    exact List.map_id _
  · intro pair member
    obtain ⟨i, inside, rfl⟩ := List.mem_map.mp member
    rw [firstEq, stepEq]
    exact trips i (List.mem_range.mp inside)

#verify_clean ordered
#verify_clean exposed
end FormalRV.QParamSpecSys.OwnershipLoopAssembly
