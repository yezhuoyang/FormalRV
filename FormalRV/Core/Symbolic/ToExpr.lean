import Lean
import FormalRV.Core.Symbolic.NExpr

/-!
# `Lean.ToExpr` instance for `NExpr`

This module derives the `Lean.ToExpr` instance for `FormalRV.Core.Symbolic.NExpr`, the expression type
both program layers share; it lives here because `NExpr.lean` imports nothing. The commands
`qppm_file_def` and `prog_def` (`QParamSpec/FromProg.lean`) and `qec_def` (`QParamQEC/FromQec.lean`)
use it to quote a parsed expression into a Lean constant.
-/

deriving instance Lean.ToExpr for FormalRV.Core.Symbolic.NExpr
