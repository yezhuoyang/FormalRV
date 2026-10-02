import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarryUnitBounds

/-! Actual shifted carry prefixes preserve a following certificate's entire approximation
budget. The suffix is indexed by the returned scope and record cursor, with the same offset. -/

set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

namespace ShorShiftedDescendingClosed
attribute [local irreducible] called

theorem prefix_bounds (kind : ShorCarryChain.Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars [])
    (src : Circ) (target : QParamPPMAST)
    (suffix : CertifiedPacket.Certificate (context dim D R M) 18 130
      (called kind dim D R M cmap off site record hs).packet.after
      (called kind dim D R M cmap off site record hs).packet.records off src target)
    (env : VarEnv) :
    (CertifiedPacket.seq (called kind dim D R M cmap off site record hs) suffix).packet.bounds
      env = suffix.packet.bounds env :=
  CertifiedPacket.seq_unit_prefix_bounds _ _ env
    (unit_bounds kind dim D R M cmap off site record hs env)

#verify_clean prefix_bounds
end ShorShiftedDescendingClosed

namespace ShorShiftedMajorityClosed
attribute [local irreducible] called

theorem prefix_bounds (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars [])
    (src : Circ) (target : QParamPPMAST)
    (suffix : CertifiedPacket.Certificate (context dim D R M) 18 130
      (called dim D R M cmap off site record hs).packet.after
      (called dim D R M cmap off site record hs).packet.records off src target)
    (env : VarEnv) :
    (CertifiedPacket.seq (called dim D R M cmap off site record hs) suffix).packet.bounds env =
      suffix.packet.bounds env :=
  CertifiedPacket.seq_unit_prefix_bounds _ _ env
    (unit_bounds dim D R M cmap off site record hs env)

#verify_clean prefix_bounds
end ShorShiftedMajorityClosed
end FormalRV.Audit.CompilationApproximation_2026_09_05
