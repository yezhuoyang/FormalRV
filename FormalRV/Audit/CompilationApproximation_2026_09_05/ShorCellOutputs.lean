import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellChildren
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellScalars

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorCellControlCopyAt.certificate ShorMCP.called records1 records2

variable (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr)
variable (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
variable (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
variable (hr : "r" ∉ site.freeVars [])

theorem exits :
    (certificate dim D R M cmap off site record hb hk hw hs hr).packet.after = finalScope site ∧
      (certificate dim D R M cmap off site record hb hk hw hs hr).packet.records =
        finalRecords dim D R M cmap off record := ⟨rfl, rfl⟩

theorem isExact :
    (certificate dim D R M cmap off site record hb hk hw hs hr).packet.isExact = true := by
  change (((first dim D R M cmap off site record).packet.isExact &&
    (middle dim D R M cmap off site record hb hk hw hs hr).packet.isExact) &&
    (last dim D R M cmap off site record).packet.isExact) = true
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ShorCellControlCopyAt.isExact dim D R M cmap off site record beforeBase
  · exact ShorMCP.isExact ShorActualInPlace.tripActuals dim D R M _ _ _ _ _ _ _ _ _
  · exact ShorCellControlCopyAt.isExact dim D R M _ _ _ _ afterBase

theorem error_zero (env : VarEnv) :
    ((certificate dim D R M cmap off site record hb hk hw hs hr).packet.bounds env).error = 0 :=
  (certificate dim D R M cmap off site record hb hk hw hs hr).packet.error_zero
    (isExact dim D R M cmap off site record hb hk hw hs hr) env

theorem intervals (env : VarEnv) :
    (certificate dim D R M cmap off site record hb hk hw hs hr).packet.lo env =
      R + record.eval env [] ∧
    (certificate dim D R M cmap off site record hb hk hw hs hr).packet.hi env =
      R + record.eval env [] + (5736 * (GExpr.var "bits").eval env [] + 927) *
        (GExpr.var "bits").eval env [] + 36 := by
  constructor
  · exact (ShorCellControlCopyAt.intervals dim D R M cmap off site record beforeBase env).1
  · change (ShorCellControlCopyAt.certificate dim D R M
      (records2 dim D R M cmap off record).cmap off (site2 site)
      (records2 dim D R M cmap off record).base afterBase).packet.hi env = _
    rw [(ShorCellControlCopyAt.intervals dim D R M
      (records2 dim D R M cmap off record).cmap off (site2 site)
      (records2 dim D R M cmap off record).base afterBase env).2]
    simp only [records2, ShorMCP.record_eval, records1, ShorCellControlCopy.record_scalar]
    ring

#verify_clean exits
#verify_clean isExact
#verify_clean error_zero
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
