import FormalRV.QParamSpecPPM.BackwardProductionLoops

/-! Parameter choices retain earlier-record preservation, including branch-local restoration
of the allocator's classical map and closed choices that skip an unreachable child. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.BackwardProductionDraft

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ProductionDraft (Context)

noncomputable def ite {ctx : Context} {sf : Nat} {st : Cursor} {a b : Circ} (guard : GPred)
    (x : Draft ctx sf st a) (y : Draft ctx sf ⟨x.after.base, st.cmap⟩ b) :
    Draft ctx (sf+1) st (.ite guard a b) where
  toDraft := GuardedProductionDraft.ite guard x.toDraft y.toDraft
  backward env h := by
    obtain ⟨P, S, J, hx⟩ := x.backward env h.1
    obtain ⟨Q, T, I, hy⟩ := y.backward env h.2.1
    have hy' := hy.forget
    rw [← h.2.2] at hy'
    have weak := hx.forget.ite guard hy'
    refine ⟨if guard.eval env ctx.ae then P else Q,
      if guard.eval env ctx.ae then S else T, if guard.eval env ctx.ae then J else I,
      weak.source, weak.allocated, ?_⟩
    have right := hy.region
    rw [← h.2.2] at right
    cases hg : guard.eval env ctx.ae
    · simpa only [GuardedProductionDraft.ite, hg, Bool.false_eq_true, ↓reduceIte] using
        right.envelope (x.lo env) (y.hi env) hx.region.ordered le_rfl
          hx.region.record_floor right.record_before
    · simpa only [GuardedProductionDraft.ite, hg, ↓reduceIte] using
        hx.region.envelope (x.lo env) (y.hi env) le_rfl right.ordered
          hx.region.record_floor right.record_before

def selectedTrue {ctx : Context} {sf : Nat} {st : Cursor} {a b : Circ} (guard : GPred)
    (selected : ClosedBranchScoping.decision guard = some true) (d : Draft ctx sf st a) :
    Draft ctx (sf+1) st (.ite guard a b) where
  toDraft := GuardedProductionDraft.selectedTrue guard selected d.toDraft
  backward env h := by
    obtain ⟨P, S, J, hp⟩ := d.backward env h
    have weak := hp.forget.selected_true (b := b) guard
      (ClosedBranchScoping.decision_sound guard true selected env ctx.ae)
    exact ⟨P, S, J, weak.source, weak.allocated, hp.region⟩

def selectedFalse {ctx : Context} {sf : Nat} {st : Cursor} {a b : Circ} (guard : GPred)
    (selected : ClosedBranchScoping.decision guard = some false) (d : Draft ctx sf st b) :
    Draft ctx (sf+1) st (.ite guard a b) where
  toDraft := GuardedProductionDraft.selectedFalse guard selected d.toDraft
  backward env h := by
    obtain ⟨P, S, J, hp⟩ := d.backward env h
    have weak := hp.forget.selected_false (a := a) guard
      (ClosedBranchScoping.decision_sound guard false selected env ctx.ae)
    exact ⟨P, S, J, weak.source, weak.allocated, hp.region⟩

#verify_clean ite
#verify_clean selectedTrue
#verify_clean selectedFalse

end FormalRV.QParamSpecPPM.BackwardProductionDraft
