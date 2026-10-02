import FormalRV.QParamSpecPPM.GuardedBranchDraft
import FormalRV.QParamSpecPPM.SelectedProgramBranches
import FormalRV.QParamPPM.ClosedBranchScoping

/-! Proved closed parameter choices in generated certificates. Bounds and obligations come
from the reachable child; call/branch-local classical maps are restored at the boundary. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedProductionDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ProductionDraft (Context)

def selectedTrue {ctx : Context} {sf : Nat} {st : Cursor} {a b : Circ} (guard : GPred)
    (selected : ClosedBranchScoping.decision guard = some true) (d : Draft ctx sf st a) :
    Draft ctx (sf+1) st (.ite guard a b) where
  out := .ite guard d.out .nop
  after := ⟨d.after.base, st.cmap⟩
  next := d.next
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  guards := d.guards
  conditions := d.conditions
  isExact := d.isExact
  error_zero := d.error_zero
  produced env h := by
    obtain ⟨P, S, J, hp⟩ := d.produced env h
    exact ⟨P, S, J, hp.selected_true guard
      (ClosedBranchScoping.decision_sound guard true selected env ctx.ae)⟩

def selectedFalse {ctx : Context} {sf : Nat} {st : Cursor} {a b : Circ} (guard : GPred)
    (selected : ClosedBranchScoping.decision guard = some false) (d : Draft ctx sf st b) :
    Draft ctx (sf+1) st (.ite guard a b) where
  out := .ite guard .nop d.out
  after := ⟨d.after.base, st.cmap⟩
  next := d.next
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  guards := d.guards
  conditions := d.conditions
  isExact := d.isExact
  error_zero := d.error_zero
  produced env h := by
    obtain ⟨P, S, J, hp⟩ := d.produced env h
    exact ⟨P, S, J, hp.selected_false guard
      (ClosedBranchScoping.decision_sound guard false selected env ctx.ae)⟩

#verify_clean selectedTrue
#verify_clean selectedFalse

end FormalRV.QParamSpecPPM.GuardedProductionDraft
