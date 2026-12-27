import FormalRV.QParamSpecPPM.ScopedPackets.ScopedRunAllocation
import FormalRV.QParamPPM.T.TRecordAllocation

/-!
# Cursor accounting for compact scoped runs

This module gives parametric cursor accounting for compact scoped runs. Classical record allocation
advances three slots for each actual preparation, including reset records (`leaf_record_advance`,
`record_advance`). The formulas use arbitrary scalar and array environments and preserve the zero-based
resource namespaces through their explicit placement offsets (`zero_origins`);
`positive_T_compaction` covers the positive T case.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedRunAccounting

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamPPM.TInjectionPin

theorem leaf_record_advance (cfg : Placement) (st : Cursor) (r : RotSym)
    (env : VarEnv) (ae : ArrEnv) :
    (PrimitiveRotation.after cfg st r).base.eval env ae = st.base.eval env ae +
      3 * ScopedPrimitiveRotation.preparationCount r := by
  unfold PrimitiveRotation.after ScopedPrimitiveRotation.preparationCount
  split
  · simp_all only [quarterCursor, advance_eval, Nat.mul_one]
  · cases hn : r.neg <;>
      simp_all only [injection_next_eval, Bool.false_eq_true, ite_false, ite_true, Nat.reduceMul]
  · simp

theorem record_advance (cfg : Placement) (st : Cursor) (rs : List RotSym)
    (env : VarEnv) (ae : ArrEnv) :
    (PrimitiveRunAllocation.after cfg st rs).base.eval env ae = st.base.eval env ae +
      3 * ScopedRunAllocation.preparationCount rs := by
  induction rs generalizing st with
  | nil => simp [PrimitiveRunAllocation.after, ScopedRunAllocation.preparationCount]
  | cons r rs ih =>
    simp only [PrimitiveRunAllocation.after, ih, leaf_record_advance,
      ScopedRunAllocation.preparationCount, List.map_cons, List.sum_cons, Nat.mul_add,
      Nat.add_assoc]

/-- Starting each abstract resource namespace at zero gives the exact final
offsets; physical origins remain the explicitly supplied placement bases. -/
theorem zero_origins (cfg : Placement) (st : Cursor) (rs : List RotSym)
    (env : VarEnv) (ae : ArrEnv) (hs : st.base.eval env ae = 0) :
    (ScopedRunAllocation.finalBase (.lit 0) rs).eval env ae =
        ScopedRunAllocation.preparationCount rs ∧
      (PrimitiveRunAllocation.after cfg st rs).base.eval env ae =
        3 * ScopedRunAllocation.preparationCount rs := by
  simp only [ScopedRunAllocation.finalBase_eval, record_advance, nexpr_eval, hs, Nat.zero_add,
    and_self]

theorem positive_T_compaction (P : List PFactorS) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    rotAncSlots ⟨false, .lit 3, P⟩ = 3 ∧
      (ScopedRunAllocation.finalBase base [⟨false, .lit 3, P⟩]).eval env ae =
        base.eval env ae + 2 := by
  simp [rotAncSlots, closedE, ScopedRunAllocation.finalBase_eval,
    ScopedRunAllocation.preparationCount, ScopedPrimitiveRotation.preparationCount,
    PrimitiveRotation.depth, nexpr_eval]

#verify_clean leaf_record_advance
#verify_clean record_advance
#verify_clean zero_origins
#verify_clean positive_T_compaction

end FormalRV.QParamSpecPPM.ScopedRunAccounting
