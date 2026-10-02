import FormalRV.QParamSpecPPM.ProductionEntryTransport
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulFinalCopyEntry

/-! The final multiplication CCX reuses physical admission at equal evaluated entries.
Only the primitive admission predicate is transported; arbitrary composite callee and
loop-binder transport remain separate obligations. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulFinalCopyEntry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

theorem conditions_congr (dim D R M : Nat) (env : VarEnv) (cmap cmap' : ToCirc.CMap)
    (off off' site site' record record' : GExpr)
    (hoff : off.eval env [] = off'.eval env [])
    (hsite : site.eval env [] = site'.eval env [])
    (hrecord : record.eval env [] = record'.eval env []) :
    (draft dim D R M cmap off site record).conditions env ↔
      (draft dim D R M cmap' off' site' record').conditions env :=
  ProductionEntryTransport.run_conditions_iff (context dim D R M) 25 env
    ShorMultiplicationModular.copySource ⟨record, cmap⟩ ⟨record', cmap'⟩
    off off' site site' hoff hsite hrecord

theorem conditions_at_values (dim D R M : Nat) (env : VarEnv) (cmap : ToCirc.CMap)
    (off site record : GExpr) :
    (draft dim D R M cmap off site record).conditions env ↔
      (draft dim D R M cmap (.lit (off.eval env []))
        (.lit (site.eval env [])) (.lit (record.eval env []))).conditions env :=
  conditions_congr dim D R M env cmap cmap _ _ _ _ _ _ rfl rfl rfl

#verify_clean conditions_congr
#verify_clean conditions_at_values
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulFinalCopyEntry
