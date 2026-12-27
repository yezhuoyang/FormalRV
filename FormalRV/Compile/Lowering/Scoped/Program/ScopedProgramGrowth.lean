import FormalRV.Compile.Lowering.Scoped.Program.ScopedProgramLowering

/-!
# Export growth of scoped program lowering

Accepted program lowering appends scoped exports and advances all reservation counters. This module proves
these structural facts for ports (`ports`), records (`records`) and reservation order (`ordered`), with `slot`
for a bounded loop slot; they also cover zero-trip retained loops and are available at guard return.
-/

namespace FormalRV.Compile.ScopedProgramGrowth

open TranslationValidation (Environment)
open ScopedResourceWindows (bases position)
open ScopedProgramLowering (Lowered)

theorem slot (certificate : BoundedLoopSlot.Certificate binder lo hi initial before after)
    (env : Environment) (offset : FormalRV.QEC.Parametric.IdxExpr)
    (free : IndexScope.absent binder offset = true) (i : Nat) :
    env.eval offset + env.eval initial ≤
      (EnvironmentTransport.bind env binder (env.eval lo + i)).eval offset +
        (EnvironmentTransport.bind env binder (env.eval lo + i)).eval before := by
  rw [LoopBinderContext.eval_free env binder _ offset free, certificate.position,
    LoopBodySlots.index_eval env binder lo initial certificate.bound.upper certificate.lowerFree
      certificate.initialFree certificate.bound.upper_free]
  omega

theorem ports (d : Lowered cfg scope offset above depth gadgets decls serial before source output) :
    ∃ newer, output.after.position.bindings.ports = newer ++ before.position.bindings.ports := by
  induction d with
  | block body checked => exact body.ports
  | range result accepted indexedLo indexedHi checked hygiene =>
      change ∃ newer, ScopedLoopPortReturn.ports _ _ _ _ _ _ = _
      unfold ScopedLoopPortReturn.ports
      split
      · exact ⟨[], rfl⟩
      · exact ⟨_, rfl⟩
  | seq left right ia ib =>
      obtain ⟨a, ha⟩ := ia
      obtain ⟨b, hb⟩ := ib
      exact ⟨b ++ a, by simpa only [List.append_assoc, ha] using! hb⟩

theorem records
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output) :
    ∃ newer, output.after.records.exports = newer ++ before.records.exports := by
  induction d with
  | block body checked => exact body.records
  | range result accepted indexedLo indexedHi checked hygiene => exact ⟨[_], rfl⟩
  | seq left right ia ib =>
      obtain ⟨a, ha⟩ := ia
      obtain ⟨b, hb⟩ := ib
      exact ⟨b ++ a, by simpa only [List.append_assoc, ha] using! hb⟩

theorem ordered
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) :
    ReservationTraversal.Ordered (bases env offset (position before))
      (bases env offset (position output.after)) := by
  induction d with
  | block body checked => exact body.ordered env offset
  | @range serial before binder lo hi source sourceLo sourceHi
      result accepted indexedLo indexedHi checked hygiene =>
      simp only [ScopedProgramLowering.range, ScopedLoopLowering.Result.after]
      rw [ScopedLoopExitState.positions env binder lo hi result.budget.logical.bound.upper
        offset above (depth + 1) depth before result.entry result.body.after
        result.budget.offsetFree result.budget.returnLayout]
      obtain ⟨head, logical⟩ := Bool.and_eq_true_iff.mp result.budget.offsetFree
      obtain ⟨head, syndrome⟩ := Bool.and_eq_true_iff.mp head
      obtain ⟨physical, record⟩ := Bool.and_eq_true_iff.mp head
      exact ⟨slot result.budget.physical env offset.physical physical _,
        slot result.budget.record env offset.record record _,
        slot result.budget.syndrome env offset.syndrome syndrome _,
        slot result.budget.logical env offset.logical logical _⟩
  | seq left right ia ib => exact ia.trans ib

#verify_clean slot
#verify_clean ports
#verify_clean records
#verify_clean ordered

end FormalRV.Compile.ScopedProgramGrowth
