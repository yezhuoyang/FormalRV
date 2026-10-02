import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractEntryProvider

/-! Subtraction at the exact comparison exit, including the exposed copy's record bindings.
The comparison itself already starts at conditional addition's actual exit. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ToCirc ScopedProductionCore
open ShorLocalCallees (context)

noncomputable def prior (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  ShorMultiplicationCompareEntry.calledAfter dim D R M cmap off site record hb hk

theorem prior_site_free (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (v : String) (hv : v ≠ "bits") (hs : v ∉ site.freeVars []) :
    v ∉ (prior dim D R M cmap off site record hb hk).after.next.freeVars [] := by
  change v ∉ (ShorMultiplicationCompareEntry.prepExit
    (ShorMultiplicationCompareEntry.inverseExit
      (ShorMultiplicationCompareEntry.prior dim D R M cmap off site record hb hk).after.next)
    ).freeVars []
  apply ShorMultiplicationCompareEntry.prepExit_free _ v hv
  apply ShorMultiplicationCompareEntry.inverseExit_free _ v hv
  exact ShorMultiplicationCompareEntry.prior_site_free dim D R M cmap off site record hb hk
    v hv hs

noncomputable def calledAfter (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 26 136
      (prior dim D R M cmap off site record hb hk).after
      (prior dim D R M cmap off site record hb hk).records off
      ShorMultiplicationSubtract.parentSource ShorMultiplicationSubtract.parentTarget :=
  called dim D R M (prior dim D R M cmap off site record hb hk).records.cmap off
    (prior dim D R M cmap off site record hb hk).after.next
    (prior dim D R M cmap off site record hb hk).records.base
    (prior_site_free dim D R M cmap off site record hb hk "b" (by decide) hb)
    (prior_site_free dim D R M cmap off site record hb hk "k" (by decide) hk)

theorem calledAfter_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (calledAfter dim D R M cmap off site record hb hk).bounds env = Bounds.exact :=
  bounds_exact dim D R M _ off _ _ _ _ env

theorem calledAfter_map (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (calledAfter dim D R M cmap off site record hb hk).records.cmap =
      (prior dim D R M cmap off site record hb hk).records.cmap := rfl

#verify_clean prior
#verify_clean prior_site_free
#verify_clean calledAfter
#verify_clean calledAfter_bounds
#verify_clean calledAfter_map

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractEntry
