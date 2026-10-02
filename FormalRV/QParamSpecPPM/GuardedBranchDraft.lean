import FormalRV.QParamSpecPPM.GuardedProductionStructure
import FormalRV.QParamSpecPPM.GuardedProgramBranches

/-! The guarded producer's parameter-branch rule. Both child certificates and the actual
allocator's incoming-map restoration are retained; the parameter valuation selects the
classical guard set and all approximation/amplification bounds. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedProductionDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ProductionDraft (Context)

noncomputable def ite {ctx : Context} {sf : Nat} {st : Cursor} {a b : Circ} (guard : GPred)
    (x : Draft ctx sf st a) (y : Draft ctx sf ⟨x.after.base, st.cmap⟩ b) :
    Draft ctx (sf+1) st (.ite guard a b) where
  out := .ite guard x.out y.out
  after := ⟨y.after.base, st.cmap⟩
  next := y.next
  lo := x.lo
  hi := y.hi
  bounds env := if guard.eval env ctx.ae then x.bounds env else y.bounds env
  guards env := if guard.eval env ctx.ae then x.guards env else y.guards env
  conditions env := x.conditions env ∧ y.conditions env ∧ x.hi env = y.lo env
  isExact := x.isExact && y.isExact
  error_zero h env := by
    have hh : x.isExact = true ∧ y.isExact = true := by
      simpa only [Bool.and_eq_true] using h
    split <;> first | exact x.error_zero hh.1 env | exact y.error_zero hh.2 env
  produced env h := by
    obtain ⟨P, S, J, hx⟩ := x.produced env h.1
    obtain ⟨Q, T, I, hy⟩ := y.produced env h.2.1
    rw [← h.2.2] at hy
    refine ⟨if guard.eval env ctx.ae then P else Q,
      if guard.eval env ctx.ae then S else T, if guard.eval env ctx.ae then J else I, ?_⟩
    simpa only [apply_ite] using hx.ite guard hy

#verify_clean ite

end FormalRV.QParamSpecPPM.GuardedProductionDraft
