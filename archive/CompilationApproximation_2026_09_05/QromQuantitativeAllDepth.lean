import FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantitativeStep
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetInduction

/-! Every recursive depth carries the explicit ceiling `576 ^ sites depth width`.
The same target induction and quantum assembly serve bounded and legacy clients. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantitativeAllDepth

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters QromSourceCallFacts QromQuantitativeContract ClosedQromData
open QromAllDepthScoping

theorem compose_bound (n : Nat) (Bf B1 Bm B2 Bs : ℝ)
    (hf : 0 ≤ Bf) (h1 : 0 ≤ B1) (hm : 0 ≤ Bm) (h2 : 0 ≤ B2) (hs : 0 ≤ Bs)
    (Hf : Bf ≤ 576^12) (H1 : B1 ≤ 576^n) (Hm : Bm ≤ 576^3)
    (H2 : B2 ≤ 576^n) (Hs : Bs ≤ 576^17) :
    Bs*B2*Bm*B1*Bf ≤ (576 : ℝ)^(2*n+39) := by
  calc
    Bs*B2*Bm*B1*Bf ≤ (576 : ℝ)^17*576^n*576^3*576^n*576^12 := by
      gcongr
    _ = (576 : ℝ)^(17+n+3+n+12) := by simp only [pow_add]
    _ ≤ (576 : ℝ)^(2*n+39) := pow_le_pow_right₀ (by norm_num) (by omega)

def Bounded (d : Nat) (p : Parameters) (base : GExpr) (out : QParamPPMAST) : Prop :=
  Certified (fun B ↦ B ≤ (576 : ℝ)^(sites d (value p.width))) d p base out

theorem actual (gs : PPMGadgetEnv)
    (hfound : gs.find? (fun g ↦ g.name == lookup_target.name) = some lookup_target)
    (d tf : Nat) (p : Parameters) (hd : value p.depth = d)
    (base : GExpr) (am : ScopedCalls.AMap) (hb : closedE base = true) (hf : 95*d+512 ≤ tf)
    (out : QParamPPMAST) (next : GExpr)
    (h : ClosedBranchScoping.inlineAt gs tf base am
      (.call lookup_target.name p.args MapExpr.idM) = some (out,next,[])) :
    Bounded d p base out := by
  apply QromTargetInduction.actual_with_cursors Bounded _ _ gs hfound d tf p hd
    base am hb hf out next h
  · intro p base hn hb
    simpa only [Bounded, sites_zero] using QromQuantitativeContract.leaf p base hn
  · intro d p base n1 n2 hd hb hc1 hc2 hw1 hw2 ctx out1 out2 ih1 ih2
    apply QromQuantitativeStep.step
      (fun B ↦ B ≤ (576 : ℝ)^sites d (value p.width))
      (fun B ↦ B ≤ (576 : ℝ)^sites (d+1) (value p.width)) _
      d p base n1 n2 hd hb hc1 hc2 hw1 hw2 ctx out1 out2 ih1 ih2
    intro Bf B1 Bm B2 Bs hf h1 hm h2 hs Hf H1 Hm H2 Hs
    have hn : sites (d+1) (value p.width) = 2*sites d (value p.width)+39 := by
      rw [sites_succ]
      omega
    rw [hn]
    exact compose_bound _ _ _ _ _ _ hf h1 hm h2 hs Hf H1 Hm H2 Hs

#verify_clean compose_bound
#verify_clean actual

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantitativeAllDepth
