import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareEntryProvider

/-! The comparison instantiated at the actual preceding subtraction exit. These
are syntactic cursor equalities; no numeric environment substitution stands in for them. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ToCirc ScopedProductionCore
open ShorLocalCallees (context)

noncomputable def prior (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  ShorMultiplicationSubtractEntry.calledAfter dim D R M cmap off site record hb hk

theorem prior_site_free (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (v : String) (hv : v ≠ "bits") (hs : v ∉ site.freeVars []) :
    v ∉ (prior dim D R M cmap off site record hb hk).after.next.freeVars [] := by
  change v ∉ (ShorMultiplicationCondAddEntry.prepExit
    (ShorMultiplicationCondAddEntry.adderExit
      (ShorMultiplicationSubtractEntry.prior dim D R M cmap off site record hb hk).after.next)
    ).freeVars []
  apply ShorMultiplicationCondAddEntry.prepExit_free _ v hv
  apply ShorMultiplicationCondAddEntry.adderExit_free _ v hv
  exact ShorMultiplicationSubtractEntry.prior_site_free dim D R M cmap off site record hb hk
    v hv hs

noncomputable def calledAfter (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 25 136
      (prior dim D R M cmap off site record hb hk).after
      (prior dim D R M cmap off site record hb hk).records off
      ShorMultiplicationCtrlCompare.parentSource ShorMultiplicationCtrlCompare.parentTarget :=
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

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareEntry
