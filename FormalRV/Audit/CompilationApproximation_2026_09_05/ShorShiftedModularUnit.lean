import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedComparisonUnit

/-! The shifted modular-adder prefix preserves every bound of a following approximate packet.
These statements concern the actual allocated certificate at arbitrary symbolic entries. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore
attribute [local irreducible] ShorShiftedCondAdd.called ShorShiftedCompare.called
  ShorShiftedSubtract.called ShorShiftedCtrlCompare.called ShorShiftedFinalCopy.certificate
  records1 records2 records3 records4

theorem work_unit_bounds (value modulus : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (work value modulus dim D R M cmap off site record hv hn hb hk).packet.bounds env =
      Bounds.exact := by
  rw [work, CertifiedPacket.seqFourRightSuffix_bounds]
  simp only [first, second, third,
    fourth, fifth, CertifiedPacket.withExits_bounds, CertifiedFuel.increase_bounds,
    ShorShiftedCondAdd.unit_bounds, ShorShiftedCompare.unit_bounds,
    ShorShiftedSubtract.unit_bounds, ShorShiftedCtrlCompare.unit_bounds,
    ShorShiftedFinalCopy.unit_bounds, Bounds.exact_seq]

attribute [local irreducible] work

theorem body_unit_bounds (value modulus : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (body value modulus dim D R M cmap off site record hv hn hb hk).packet.bounds env =
      Bounds.exact := by
  unfold body
  apply CertifiedPacket.ite_unit_bounds
  · rfl
  · exact work_unit_bounds value modulus dim D R M cmap off site record hv hn hb hk env

attribute [local irreducible] body

theorem unit_bounds (value modulus : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called value modulus dim D R M cmap off site record hv hn hb hk).packet.bounds env =
      Bounds.exact := by
  rw [called, CertifiedPacket.callWithEntryBodies_bounds]
  exact body_unit_bounds value modulus dim D R M cmap off site record hv hn hb hk env

attribute [local irreducible] called

theorem preserves_suffix_bounds (value modulus : GExpr) (dim D R M : Nat)
    (cmap : ToCirc.CMap) (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (env : VarEnv) {src : Circ} {target : QParamPPMAST}
    (suffix : CertifiedPacket.Certificate (ShorLocalCallees.context dim D R M) 37 146
      (called value modulus dim D R M cmap off site record hv hn hb hk).packet.after
      (called value modulus dim D R M cmap off site record hv hn hb hk).packet.records
      off src target) :
    (CertifiedPacket.seq
      (called value modulus dim D R M cmap off site record hv hn hb hk) suffix).packet.bounds
        env = suffix.packet.bounds env :=
  CertifiedPacket.seq_unit_prefix_bounds _ _ env
    (unit_bounds value modulus dim D R M cmap off site record hv hn hb hk env)

#verify_clean work_unit_bounds
#verify_clean body_unit_bounds
#verify_clean unit_bounds
#verify_clean preserves_suffix_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
