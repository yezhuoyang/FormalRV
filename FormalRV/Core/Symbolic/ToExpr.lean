/-
  FormalRV.Core.Symbolic.ToExpr — the reflection instance of the one carrier.

  `NExpr.lean` imports nothing, so the `Lean.ToExpr` instance that `qppm_file_def` / `prog_def`
  (`QParamSpec/FromProg.lean`) and `qec_def` (`QParamQEC/FromQec.lean`) need to quote a parsed
  expression into a Lean constant lives here, derived once for the one type both layers share.
-/
import Lean
import FormalRV.Core.Symbolic.NExpr

deriving instance Lean.ToExpr for FormalRV.Symbolic.NExpr
