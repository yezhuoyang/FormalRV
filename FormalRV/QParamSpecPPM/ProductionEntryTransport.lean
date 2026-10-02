import FormalRV.QParamSpecPPM.ProductionDraft
import FormalRV.QParamSpecPPM.KernelSyntax

/-! Transport primitive admission and record intervals by evaluated entry locations.
The source run, environment, context and fuel stay fixed. Cursor maps may differ because
these particular admission predicates and interval endpoints do not inspect them. This does
not identify the compiled circuits or transport arbitrary callee conditions. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ProductionEntryTransport

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open ContextualAllocation ProductionDraft ScopedRunIntervals

theorem run_conditions_iff (ctx : Context) (sf : Nat) (env : VarEnv) (c : Circ)
    (x y : Cursor) (off off' site site' : GExpr)
    (hoff : off.eval env ctx.ae = off'.eval env ctx.ae)
    (hsite : site.eval env ctx.ae = site'.eval env ctx.ae)
    (hrecord : x.base.eval env ctx.ae = y.base.eval env ctx.ae) :
    (run ctx sf x off site c).conditions env ↔
      (run ctx sf y off' site' c).conditions env := by
  simp only [run, Context.cfgAt, ancStart, recordStart, hoff, hsite, hrecord]

theorem run_interval_eq (ctx : Context) (sf : Nat) (env : VarEnv) (c : Circ)
    (x y : Cursor) (off off' site site' : GExpr)
    (hrecord : x.base.eval env ctx.ae = y.base.eval env ctx.ae) :
    (run ctx sf x off site c).lo env = (run ctx sf y off' site' c).lo env ∧
      (run ctx sf x off site c).hi env = (run ctx sf y off' site' c).hi env := by
  simp only [run, Context.cfgAt, recordStart, hrecord, and_self]

theorem skip_conditions_iff (ctx : Context) (sf : Nat) (env : VarEnv)
    (x y : Cursor) (off off' site site' : GExpr)
    (hrecord : x.base.eval env ctx.ae = y.base.eval env ctx.ae) :
    (skip ctx sf x off site).conditions env ↔
      (skip ctx sf y off' site').conditions env := by
  simp only [skip, Context.cfgAt, recordStart, hrecord]

/-- Literalizing the three placement values preserves all run admission conditions. -/
theorem run_conditions_at_values (ctx : Context) (sf : Nat) (env : VarEnv) (c : Circ)
    (st : Cursor) (off site : GExpr) :
    (run ctx sf st off site c).conditions env ↔
      (run ctx sf ⟨.lit (st.base.eval env ctx.ae), st.cmap⟩
        (.lit (off.eval env ctx.ae)) (.lit (site.eval env ctx.ae)) c).conditions env :=
  run_conditions_iff ctx sf env c _ _ _ _ _ _ rfl rfl rfl

/-- Moving a truncated rotation between equal entries preserves its complete error bound. -/
theorem rz_entry_congr (ctx : Context) (sf : Nat) (env : VarEnv)
    (x y : Cursor) (off off' site site' q k : GExpr)
    (hoff : off.eval env ctx.ae = off'.eval env ctx.ae)
    (hrecord : x.base.eval env ctx.ae = y.base.eval env ctx.ae) :
    ((rz ctx sf x off site q k).conditions env ↔
      (rz ctx sf y off' site' q k).conditions env) ∧
      (rz ctx sf x off site q k).bounds env = (rz ctx sf y off' site' q k).bounds env := by
  constructor
  · simp only [rz, Context.cfgAt, recordStart, hoff, hrecord]
  · rfl

/-- Controlled rotation transport also retains the source-control separation check. -/
theorem controlledRz_entry_congr (ctx : Context) (sf : Nat) (env : VarEnv)
    (x y : Cursor) (off off' site site' q t k : GExpr)
    (hoff : off.eval env ctx.ae = off'.eval env ctx.ae)
    (hrecord : x.base.eval env ctx.ae = y.base.eval env ctx.ae) :
    ((controlledRz ctx sf x off site q t k).conditions env ↔
      (controlledRz ctx sf y off' site' q t k).conditions env) ∧
      (controlledRz ctx sf x off site q t k).bounds env =
        (controlledRz ctx sf y off' site' q t k).bounds env := by
  constructor
  · simp only [controlledRz, Context.cfgAt, recordStart, hoff, hrecord]
  · rfl

#verify_clean run_conditions_iff
#verify_clean run_interval_eq
#verify_clean skip_conditions_iff
#verify_clean run_conditions_at_values
#verify_clean rz_entry_congr
#verify_clean controlledRz_entry_congr

end FormalRV.QParamSpecPPM.ProductionEntryTransport
