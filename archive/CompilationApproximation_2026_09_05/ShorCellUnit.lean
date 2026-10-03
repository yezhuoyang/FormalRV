import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellChildren
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPUnit

/-! The actual outer controlled-multiplication cell preserves a neighboring error budget. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.QParamSpecPPM.CertifiedPacket
theorem retarget_bounds {ctx sf tf s0 r0 off src target target'}
    (c : Certificate ctx sf tf s0 r0 off src target) (h : target = target') :
    (retarget c h).packet.bounds = c.packet.bounds := rfl
#verify_clean retarget_bounds
end FormalRV.QParamSpecPPM.CertifiedPacket

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore

theorem copy_unit (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record rawBase : GExpr) (env : VarEnv) :
    (ShorCellControlCopyAt.certificate dim D R M cmap off site record rawBase).packet.bounds
      env = Bounds.exact := rfl

attribute [local irreducible] ShorCellControlCopyAt.certificate ShorMCP.called
attribute [local irreducible] records1 records2

theorem unit_bounds (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "r" ∉ site.freeVars []) (env : VarEnv) :
    (certificate dim D R M cmap off site record hb hk hw hs hr).packet.bounds env =
      Bounds.exact := by
  rw [certificate, CertifiedPacket.retarget_bounds, CertifiedPacket.seq_bounds,
    CertifiedPacket.seq_bounds]
  simp only [first, middle, last, CertifiedPacket.withExits_bounds,
    CertifiedPacket.retarget_bounds, CertifiedFuel.increase_bounds,
    CertifiedPacket.embedCall_bounds, copy_unit, ShorMCP.unit_bounds, Bounds.exact_seq]

#verify_clean copy_unit
#verify_clean unit_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
