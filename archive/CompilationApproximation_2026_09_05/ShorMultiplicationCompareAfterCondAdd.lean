import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareEntryProvider

/-! The comparison instantiated at the actual preceding conditional-addition exit. These
are syntactic cursor equalities; no numeric environment substitution stands in for them. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ToCirc ScopedProductionCore
open ShorLocalCallees (context)

noncomputable def prior (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  ShorMultiplicationCondAddEntry.called dim D R M cmap off site record hb hk

theorem prior_site_free (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (v : String) (hv : v ≠ "bits") (hs : v ∉ site.freeVars []) :
    v ∉ (prior dim D R M cmap off site record hb hk).after.next.freeVars [] := by
  change v ∉ (ShorMultiplicationCondAddEntry.prepExit
    (ShorMultiplicationCondAddEntry.adderExit site)).freeVars []
  exact ShorMultiplicationCondAddEntry.prepExit_free _ v hv
    (ShorMultiplicationCondAddEntry.adderExit_free site v hv hs)

noncomputable def calledAfter (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 27 137
      (prior dim D R M cmap off site record hb hk).after
      (prior dim D R M cmap off site record hb hk).records off
      ShorMultiplicationCompare.parentSource ShorMultiplicationCompare.parentTarget :=
  called dim D R M (prior dim D R M cmap off site record hb hk).records.cmap off
    (prior dim D R M cmap off site record hb hk).after.next
    (prior dim D R M cmap off site record hb hk).records.base
    (prior_site_free dim D R M cmap off site record hb hk "b" (by decide) hb)
    (prior_site_free dim D R M cmap off site record hb hk "k" (by decide) hk)

theorem calledAfter_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (calledAfter dim D R M cmap off site record hb hk).bounds env = Bounds.exact :=
  bounds_exact dim D R M _ off _ _ _ _ env

#verify_clean prior
#verify_clean prior_site_free
#verify_clean calledAfter
#verify_clean calledAfter_bounds

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareEntry
