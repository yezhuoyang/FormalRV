import FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceSupport

/-! Connect the all-depth source support theorem to the quantum compiler's existing sequence
rule. The children carry their local compilation certificates. The recursive QROM source
arguments discharge the retained-record commutation check, and the existing rule derives
the complete error and amplification recurrence. No whole-program quantum bound is assumed. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromRecursiveComposition

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedGuardedPacket ContextualAllocation ClosedQromData QromSourceSupport

theorem seq_before_call {gs : GadgetEnv} {sf dim dataEnd D M lo mid hi : Nat}
    {cfg : Placement} {s0 s1 s2 : Cursor} {ae : ArrEnv} {env : VarEnv}
    {G G' : List Nat} {src : Circ} {t1 t2 : QParamPPMAST} {P1 P2 S1 S2 : BaseCom dim}
    {J1 J2 : DensityMat dim → DensityMat dim} {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ}
    (d : Nat) (p : Parameters) (actual : List GExpr)
    (hfound : gs.find lookup_source.name = some lookup_source)
    (hargs : actual.map (fun e ↦ GExpr.lit (e.eval env ae)) = args d p)
    (hf : 16*d+17 ≤ sf) (hp : Fits dataEnd d p)
    (hguards : ∀ r ∈ G, dataEnd ≤ r ∧ r < p.cb)
    (a : Packet gs sf cfg s0 s1 ae dim env 0 D M lo mid G src t1 P1 S1 J1 e1 K1 L1 B1)
    (b : Packet gs sf cfg s1 s2 ae dim env 0 D M mid hi G'
      (.call lookup_source.name actual MapExpr.idM) t2 P2 S2 J2 e2 K2 L2 B2) :
    Packet gs (sf+1) cfg s0 s2 ae dim env 0 D M lo hi (G ++ G')
      (.seq src (.call lookup_source.name actual MapExpr.idM)) (.app t1 t2)
      (Com.useq P1 P2) (Com.useq S1 S2) (J2 ∘ J1)
      (L2*e1 + e2*K1) (K2*K1) (L2*L1) (B2*B1) := by
  apply a.seq b
  intro r hr
  have h := previous_records gs hfound d sf dim dataEnd p env ae actual hargs hf hp r
    (hguards r hr).1 (hguards r hr).2
  rw [ScopedProductionCore.source_eq b.source] at h
  exact h

theorem seq_around_call {gs : GadgetEnv} {sf dim dataEnd D M lo mid hi : Nat}
    {cfg : Placement} {s0 s1 s2 : Cursor} {ae : ArrEnv} {env : VarEnv}
    {G G' : List Nat} {src : Circ} {t1 t2 : QParamPPMAST} {P1 P2 S1 S2 : BaseCom dim}
    {J1 J2 : DensityMat dim → DensityMat dim} {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ}
    (d : Nat) (p : Parameters) (actual : List GExpr)
    (hfound : gs.find lookup_source.name = some lookup_source)
    (hargs : actual.map (fun e ↦ GExpr.lit (e.eval env ae)) = args d p)
    (hf : 16*d+17 ≤ sf) (hp : Fits dataEnd d p)
    (hguards : ∀ r ∈ G, dataEnd ≤ r ∧ (r < p.cb ∨ p.cb+(2^d-1) ≤ r))
    (a : Packet gs sf cfg s0 s1 ae dim env 0 D M lo mid G src t1 P1 S1 J1 e1 K1 L1 B1)
    (b : Packet gs sf cfg s1 s2 ae dim env 0 D M mid hi G'
      (.call lookup_source.name actual MapExpr.idM) t2 P2 S2 J2 e2 K2 L2 B2) :
    Packet gs (sf+1) cfg s0 s2 ae dim env 0 D M lo hi (G ++ G')
      (.seq src (.call lookup_source.name actual MapExpr.idM)) (.app t1 t2)
      (Com.useq P1 P2) (Com.useq S1 S2) (J2 ∘ J1)
      (L2*e1 + e2*K1) (K2*K1) (L2*L1) (B2*B1) := by
  apply a.seq b
  intro r hr
  have hs := call_supported gs hfound d sf dim dataEnd p env ae actual hargs hf hp
  have hn : ¬allowed dataEnd p.cb d r := by
    have h := hguards r hr
    simp only [allowed]
    omega
  have h := hs.readOnly r hn
  rw [ScopedProductionCore.source_eq b.source] at h
  exact h

#verify_clean seq_before_call
#verify_clean seq_around_call

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromRecursiveComposition
