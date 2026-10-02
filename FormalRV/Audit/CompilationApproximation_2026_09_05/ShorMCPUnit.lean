import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPEncodeUnit
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualMultiplicationUnit

/-! Quantitative composition of the actual retained MCP callee at arbitrary caller entries.
This raw-library theorem is separate from the printed whole-program certificate. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.QParamSpecPPM.CertifiedPacket
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM ScopedProductionCore

theorem embedCall_bounds {ctx sf tf s0 r0 off src name args} (shift : GExpr)
    (c : Certificate ctx sf tf s0 r0 (.add off shift) src (.call name args MapExpr.idM)) :
    (embedCall shift c).packet.bounds = c.packet.bounds := rfl

theorem seqLeftRight_bounds {ctx sf tf s0 r0 off a b c ta tb tc}
    (x : Certificate ctx sf (tf + 1) s0 r0 off a ta)
    (y : Certificate ctx sf tf x.packet.after x.packet.records off b tb)
    (z : Certificate ctx (sf + 1) tf y.packet.after y.packet.records off c tc)
    (env : VarEnv) :
    (seqLeftRight x y z).packet.bounds env =
      ((x.packet.bounds env).seq (y.packet.bounds env)).seq (z.packet.bounds env) := rfl

#verify_clean embedCall_bounds
#verify_clean seqLeftRight_bounds
end FormalRV.QParamSpecPPM.CertifiedPacket

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore
attribute [local irreducible] ShorMCPEncodeCall.called ShorActualInPlace.called
attribute [local irreducible] records1 records2 records3 records4

theorem before_copy_unit (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv) :
    (ShorMCPBeforeCopy.certificate dim D R M cmap off site record).packet.bounds env =
      Bounds.exact := rfl

theorem after_copy_unit (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv) :
    (ShorMCPAfterCopy.certificate dim D R M cmap off site record).packet.bounds env =
      Bounds.exact := rfl

attribute [local irreducible] ShorMCPBeforeCopy.certificate ShorMCPAfterCopy.certificate

theorem body_unit_bounds (a : ShorActualInPlace.Actuals) (dim D R M : Nat)
    (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "r" ∉ site.freeVars []) (env : VarEnv) :
    (body a dim D R M cmap off site record hb hk hw hs hr).packet.bounds env =
      Bounds.exact := by
  rw [body, CertifiedPacket.seq_bounds, CertifiedPacket.seqLeftRight_bounds,
    CertifiedPacket.seq_bounds]
  simp only [first, beforeCopy, inPlace, afterCopy, last, CertifiedPacket.withExits_bounds,
    CertifiedFuel.increase_bounds, CertifiedPacket.embedCall_bounds,
    ShorMCPEncodeCall.unit_bounds, ShorActualInPlace.unit_bounds,
    before_copy_unit, after_copy_unit, Bounds.exact_seq]

attribute [local irreducible] body

theorem unit_bounds (a : ShorActualInPlace.Actuals) (dim D R M : Nat)
    (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "r" ∉ site.freeVars []) (env : VarEnv) :
    (called a dim D R M cmap off site record hb hk hw hs hr).packet.bounds env =
      Bounds.exact := by
  rw [called, CertifiedPacket.callWithEntryBodies_bounds]
  exact body_unit_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

#verify_clean before_copy_unit
#verify_clean after_copy_unit
#verify_clean body_unit_bounds
#verify_clean unit_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
