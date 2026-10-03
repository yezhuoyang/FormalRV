import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlaceCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlaceUnit

/-! Quantitative closure for caller-supplied multiplier expressions, including MCP arguments.
Both calls retain their original capture checks and use the same certified loop recurrence. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore ShorShiftedMultiplierLayout

namespace ShorActualMultiplier
attribute [local irreducible] ShorShiftedMultiplierLoop.certificateAt

theorem unit_bounds (actual : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (ha : "b" ∉ actual.freeVars [])
    (haw : "w" ∉ actual.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars []) (env : VarEnv) :
    (called actual dim D R M cmap off site record ha haw hb hk hw).packet.bounds env =
      Bounds.exact := by
  rw [called, CertifiedPacket.callWithEntryBodies_bounds]
  exact ShorShiftedMultiplierLoop.unit_bounds (value actual) (.var "N") dim D R M cmap
    off site record (value_fresh actual ha) (by decide) (loop_hygiene site hw)
    (inside_site_fresh "b" site (by decide) (by decide) hb)
    (inside_site_fresh "k" site (by decide) (by decide) hk) env

#verify_clean unit_bounds
end ShorActualMultiplier

namespace ShorActualInPlace
attribute [local irreducible] ShorActualMultiplier.called ShorShiftedSwapCall.called
  ShorShiftedInPlace.records1 ShorShiftedInPlace.records2

theorem body_unit_bounds (a : Actuals) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (env : VarEnv) :
    (body a dim D R M cmap off site record hb hk hw hs).packet.bounds env = Bounds.exact := by
  rw [body, CertifiedPacket.seq_bounds, CertifiedPacket.seq_bounds]
  simp only [first, ShorShiftedInPlace.second, third, CertifiedPacket.withExits_bounds,
    CertifiedFuel.increase_bounds, ShorActualMultiplier.unit_bounds,
    ShorShiftedSwapCall.unit_bounds, Bounds.exact_seq]

attribute [local irreducible] body

theorem unit_bounds (a : Actuals) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (env : VarEnv) :
    (called a dim D R M cmap off site record hb hk hw hs).packet.bounds env =
      Bounds.exact := by
  rw [called, CertifiedPacket.callWithEntryBodies_bounds]
  exact body_unit_bounds a dim D R M cmap off site record hb hk hw hs env

attribute [local irreducible] called

theorem preserves_suffix_bounds (a : Actuals) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (env : VarEnv) {src : Circ} {target : QParamPPMAST}
    (suffix : CertifiedPacket.Certificate (ShorLocalCallees.context dim D R M) 42 151
      (called a dim D R M cmap off site record hb hk hw hs).packet.after
      (called a dim D R M cmap off site record hb hk hw hs).packet.records off src target) :
    (CertifiedPacket.seq (called a dim D R M cmap off site record hb hk hw hs)
      suffix).packet.bounds env = suffix.packet.bounds env :=
  CertifiedPacket.seq_unit_prefix_bounds _ _ env
    (unit_bounds a dim D R M cmap off site record hb hk hw hs env)

#verify_clean body_unit_bounds
#verify_clean unit_bounds
#verify_clean preserves_suffix_bounds
end ShorActualInPlace
end FormalRV.Audit.CompilationApproximation_2026_09_05
