import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlaceCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierUnit
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapUnit

/-! The full retained in-place multiplier preserves a following approximation budget. The
forward multiplication, swap and inverse multiplication use their actual allocation exits. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlace
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore
attribute [local irreducible] ShorShiftedMultiplierCall.called ShorShiftedSwapCall.called
  records1 records2

theorem body_unit_bounds (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (env : VarEnv) :
    (body dim D R M cmap off site record hb hk hw hs).packet.bounds env = Bounds.exact := by
  rw [body, CertifiedPacket.seq_bounds, CertifiedPacket.seq_bounds]
  simp only [first, second, third, CertifiedPacket.withExits_bounds,
    CertifiedFuel.increase_bounds, ShorShiftedMultiplierCall.unit_bounds,
    ShorShiftedSwapCall.unit_bounds, Bounds.exact_seq]

attribute [local irreducible] body

theorem unit_bounds (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hb hk hw hs).packet.bounds env = Bounds.exact := by
  rw [called, CertifiedPacket.callWithEntryBodies_bounds]
  exact body_unit_bounds dim D R M cmap off site record hb hk hw hs env

attribute [local irreducible] called

theorem preserves_suffix_bounds (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (env : VarEnv) {src : Circ} {target : QParamPPMAST}
    (suffix : CertifiedPacket.Certificate (ShorLocalCallees.context dim D R M) 42 151
      (called dim D R M cmap off site record hb hk hw hs).packet.after
      (called dim D R M cmap off site record hb hk hw hs).packet.records off src target) :
    (CertifiedPacket.seq (called dim D R M cmap off site record hb hk hw hs)
      suffix).packet.bounds env = suffix.packet.bounds env :=
  CertifiedPacket.seq_unit_prefix_bounds _ _ env
    (unit_bounds dim D R M cmap off site record hb hk hw hs env)

#verify_clean body_unit_bounds
#verify_clean unit_bounds
#verify_clean preserves_suffix_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlace
