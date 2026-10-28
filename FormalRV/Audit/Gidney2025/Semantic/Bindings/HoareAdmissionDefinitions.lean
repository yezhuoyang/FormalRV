import FormalRV.QParamSpec.Congr.DefEnvHoldsCongr
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Approx

/-!
# Source-definition closure for rebasing arithmetic guards

This module checks the source-definition closure `names` used to rebase arithmetic guards. The source
reads its prime, generator and window-logarithm tables from the arrays `Pmod`, `Gpr`, `DLW` (`pAt`,
`gpAt`, `dwAt`); `lookup1` closes over `dwAtP`, `dwPrev` and `dwAt`. The table-law definitions
(`lookupVal`, `anfFold`, `bitXor`, `isSubmask`, `lookup3aInvVal`, `modInv`, `lookup4Val`, `contribOf`,
`resProd`) are included, so the table laws the guards carry rebase with the rest. `eval_cb` and
`holds_cb` show that rebinding the record `cb` preserves every expression and proposition whose
definition closure lies in `names`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareAdmissionDefinitions
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr FormalRV.QParamSpec.QParamSpec.CtxCongr
open ResourceProof (gDefs)

def names : List String :=
  ["bit", "powMod", "Mtrunc", "pAt", "gpAt", "resProd", "dwAt", "dwAtP", "dwPrev", "lookup1",
    "pyLoop1At", "pyLoop1", "l2thr", "l2sub", "l2fix", "loop2Step", "pyLoop2At", "pyLoop2",
    "lookup3cVal", "lookup3aVal", "l3Round", "l3Outer", "pyLoop3", "dlogAfter", "cWidthPrimes",
    "cWidthApprox", "lookupVal", "anfFold", "bitXor", "isSubmask", "lookup3aInvVal", "modInv",
    "lookup4Val", "contribOf"]

private def definitions : DefEnv := gDefs.filter (fun p ↦ names.contains p.1)

private theorem definitions_agree : DefAgreeOn gDefs definitions names := by
  intro name hn
  simp [names] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem definitions_closed : DefClosedOn gDefs names := by
  intro name hn
  simp [names] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro d hd
    change some _ = some d at hd
    cases Option.some.inj hd
    simp [names, SExpr.appsOf]

private theorem definitions_fresh : DefEnvFresh definitions ["cb"] := by
  simp [DefEnvFresh, definitions, names, gDefs, FreshOff, SExpr.varsOf]

/-- Rebinding records preserves an expression whose source definition closure is fresh. -/
theorem eval_cb (F : Nat) (e : SExpr) (he : CallsWithin names e)
    (hf : FreshOff ["cb"] e.varsOf) (c1 c2 : Ctx) (hc : CtxAgreeOff ["cb"] c1 c2) :
    SExpr.evalF gDefs F c1 e = SExpr.evalF gDefs F c2 e := by
  simp only [evalF_defEnv_congr gDefs definitions names definitions_agree
    definitions_closed F e he]
  exact evalF_congr_off definitions ["cb"] definitions_fresh F e hf c1 c2 hc

/-- Transport complete arithmetic laws through the same interpreter and a checked closure. -/
theorem holds_cb (F : Nat) (p : SProp') (hp : ∀ name ∈ SProp'.appsOf p, name ∈ names)
    (hf : FreshOff ["cb"] p.varsOf) (c1 c2 : Ctx) (hc : CtxAgreeOff ["cb"] c1 c2) :
    SProp'.holds gDefs F c1 p ↔ SProp'.holds gDefs F c2 p := by
  rw [holds_defEnv_congr gDefs definitions names definitions_agree definitions_closed F p hp,
    holds_defEnv_congr gDefs definitions names definitions_agree definitions_closed F p hp]
  exact holds_congr definitions ["cb"] definitions_fresh F p hf c1 c2 hc

#verify_clean eval_cb
#verify_clean holds_cb

end FormalRV.Audit.Gidney2025.HoareAdmissionDefinitions
