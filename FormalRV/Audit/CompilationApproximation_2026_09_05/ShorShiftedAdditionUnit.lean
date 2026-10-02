import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCondAdd
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSubtract
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedPreparationUnit
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarryUnitBounds
import FormalRV.QParamSpecPPM.CertifiedCompositionBounds

/-! All amplification bounds of shifted addition and subtraction are one. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore
attribute [local irreducible] ShorShiftedMajorityClosed.called
  ShorShiftedDescendingClosed.called ShorShiftedMasked.certificate
  ShorShiftedFlagMasked.certificate

namespace ShorShiftedAdder
theorem unit_bounds (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hs).packet.bounds env = Bounds.exact := by
  simp only [called, CertifiedPacket.callWithEntryBodies_bounds, body,
    CertifiedPacket.seq_bounds, first, second, CertifiedPacket.withExits_bounds,
    ShorShiftedMajorityClosed.unit_bounds, ShorShiftedDescendingClosed.unit_bounds,
    Bounds.exact_seq]
#verify_clean unit_bounds
end ShorShiftedAdder
attribute [local irreducible] ShorShiftedAdder.called

namespace ShorShiftedCondAdd
theorem unit_bounds (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called value dim D R M cmap off site record hv hb hk).packet.bounds env =
      Bounds.exact := by
  simp only [called, CertifiedPacket.callWithEntryBodies_bounds, body,
    CertifiedPacket.seq_bounds, first, second, third, CertifiedPacket.withExits_bounds,
    CertifiedFuel.increase_bounds, ShorShiftedMasked.unit_bounds,
    ShorShiftedAdder.unit_bounds, Bounds.exact_seq]
#verify_clean unit_bounds
end ShorShiftedCondAdd

namespace ShorShiftedFlagCondAdd
theorem unit_bounds (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called value dim D R M cmap off site record hv hb hk).packet.bounds env =
      Bounds.exact := by
  simp only [called, CertifiedPacket.callWithEntryBodies_bounds, body,
    CertifiedPacket.seq_bounds, first, second, third, CertifiedPacket.withExits_bounds,
    CertifiedFuel.increase_bounds, ShorShiftedFlagMasked.unit_bounds,
    ShorShiftedAdder.unit_bounds, Bounds.exact_seq]
#verify_clean unit_bounds
end ShorShiftedFlagCondAdd
attribute [local irreducible] ShorShiftedFlagCondAdd.called

namespace ShorShiftedSubtract
theorem unit_bounds (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called value dim D R M cmap off site record hv hb hk).packet.bounds env =
      Bounds.exact := by
  simp only [called, CertifiedPacket.callWithEntryBodies_bounds,
    ShorShiftedFlagCondAdd.unit_bounds]
#verify_clean unit_bounds
end ShorShiftedSubtract
end FormalRV.Audit.CompilationApproximation_2026_09_05
