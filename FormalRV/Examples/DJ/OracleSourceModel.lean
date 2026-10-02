import FormalRV.Examples.DJ.OracleLoopCertificate
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge

/-! The source-side model in the local oracle certificate is the actual source interpreter's
result, for the imported and previously specified djOracle body. -/

set_option autoImplicit false

namespace FormalRV.Examples.DJ.OracleSourceModel

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
open FormalRV.Examples.DJ.OracleCompilerCertificate FormalRV.Examples.DJ.OracleLoopCertificate

theorem source_lower (env : VarEnv) (ae : ArrEnv) (dim : Nat) :
    source.toBaseCom ae dim env 0 = some ((List.range (nval env ae)).foldl
      (fun C k => Com.useq C (S env ae dim k)) Com.cskip) := by
  apply toBaseCom_forRange_foldl dim ae env 0 "i" (.lit 0) (.var "n") sourceCell (S env ae dim)
  intro k
  simp [sourceCell, Circ.toBaseCom, S, envAt, nexpr_eval, nval]
  split <;> rfl

#verify_clean FormalRV.Examples.DJ.OracleSourceModel.source_lower

end FormalRV.Examples.DJ.OracleSourceModel
