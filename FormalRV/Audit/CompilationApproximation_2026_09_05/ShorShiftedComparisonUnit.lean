import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompare
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompare
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFinalCopy
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdditionUnit

/-! Uniform unit bounds for the actual shifted comparison and final-copy certificates. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore

theorem ShorShiftedCompareCopy.unit_bounds (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv) :
    (certificate dim D R M cmap off site record).packet.bounds env = Bounds.exact := by
  qppm_kernel_rfl

theorem ShorShiftedFinalCopy.unit_bounds (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv) :
    (certificate dim D R M cmap off site record).packet.bounds env = Bounds.exact := by
  qppm_kernel_rfl

#verify_clean ShorShiftedCompareCopy.unit_bounds
#verify_clean ShorShiftedFinalCopy.unit_bounds

attribute [local irreducible] ShorShiftedMajorityClosed.called
  ShorShiftedDescendingClosed.called ShorShiftedConstant.certificate
  ShorShiftedMasked.certificate ShorShiftedCompareCopy.certificate

namespace ShorShiftedCompare
theorem unit_bounds (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called value dim D R M cmap off site record hv hb hk).packet.bounds env =
      Bounds.exact := by
  rw [called, CertifiedPacket.callWithEntryBodies_bounds, body,
    CertifiedPacket.seq_bounds, CertifiedPacket.seq_bounds, CertifiedPacket.seqRightLeft_bounds]
  simp only [first, second, third, fourth, fifth,
    CertifiedPacket.withExits_bounds, CertifiedFuel.increase_bounds,
    ShorShiftedConstant.unit_bounds, ShorShiftedMajorityClosed.unit_bounds,
    ShorShiftedDescendingClosed.unit_bounds, ShorShiftedCompareCopy.unit_bounds,
    Bounds.exact_seq]
#verify_clean unit_bounds
end ShorShiftedCompare

namespace ShorShiftedCtrlCompare
theorem unit_bounds (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called value dim D R M cmap off site record hv hb hk).packet.bounds env =
      Bounds.exact := by
  rw [called, CertifiedPacket.callWithEntryBodies_bounds, body,
    CertifiedPacket.seq_bounds, CertifiedPacket.seq_bounds, CertifiedPacket.seqRightLeft_bounds]
  simp only [first, second, third, fourth, fifth,
    CertifiedPacket.withExits_bounds, CertifiedFuel.increase_bounds,
    ShorShiftedMasked.unit_bounds, ShorShiftedMajorityClosed.unit_bounds,
    ShorShiftedDescendingClosed.unit_bounds, ShorShiftedCompareCopy.unit_bounds,
    Bounds.exact_seq]
#verify_clean unit_bounds
end ShorShiftedCtrlCompare
end FormalRV.Audit.CompilationApproximation_2026_09_05
