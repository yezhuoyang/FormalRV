import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareEntrySummaries

/-! Unit amplification through comparison at arbitrary expression entries, including its
exposed measured CCX. All four quantitative fields are retained in the composition. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore ToCirc

theorem first_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (env : VarEnv) :
    (first dim D R M cmap off site record hb).bounds env = Bounds.exact :=
  ShorMaskedInstance.called_bounds_exact (ShorMultiplicationCtrlCompare.prepCapacity cmap)
    ShorMultiplicationCtrlCompare.operands dim D R M off site record (prep_hygiene site hb)
    ShorMultiplicationCtrlCompare.operand_hygiene hb env

theorem majority_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (majority dim D R M cmap off site record hb hk).bounds env = Bounds.exact :=
  ShorMultiplicationChain.majority_bounds_exact
    (ShorMultiplicationCtrlCompare.majorityCapacity cmap)
    dim D R M off (prepExit site) (first dim D R M cmap off site record hb).records.base
    (ShorMultiplicationAdderEntry.site_hygiene _ (prepExit_free site "k" (by decide) hk))
    (prepExit_free site "k" (by decide) hk) env

theorem copy_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (copy dim D R M cmap off site record hb hk).bounds env = Bounds.exact := rfl

theorem inverse_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (inverse dim D R M cmap off site record hb hk).bounds env = Bounds.exact :=
  ShorMultiplicationInverseEntry.bounds_exact
    (ShorMultiplicationCtrlCompare.inverseCapacity
      (copy dim D R M cmap off site record hb hk).records.cmap)
    dim D R M off (copyExit site) (copy dim D R M cmap off site record hb hk).records.base
    (copy dim D R M cmap off site record hb hk).after.names
    (copyExit_free site "k" (by decide) hk) env

theorem last_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (last dim D R M cmap off site record hb hk).bounds env = Bounds.exact :=
  ShorMaskedInstance.called_bounds_exact
    (ShorMultiplicationCtrlCompare.tailCapacity
      (inverse dim D R M cmap off site record hb hk).records.cmap)
    ShorMultiplicationCtrlCompare.operands dim D R M off (inverseExit site)
    (inverse dim D R M cmap off site record hb hk).records.base
    (prep_hygiene _ (inverseExit_free site "b" (by decide) hb))
    ShorMultiplicationCtrlCompare.operand_hygiene (inverseExit_free site "b" (by decide) hb) env

theorem bounds_exact (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hb hk).bounds env = Bounds.exact := by
  change ((first dim D R M cmap off site record hb).bounds env).seq
    (((majority dim D R M cmap off site record hb hk).bounds env).seq
      (((copy dim D R M cmap off site record hb hk).bounds env).seq
        (((inverse dim D R M cmap off site record hb hk).bounds env).seq
          ((last dim D R M cmap off site record hb hk).bounds env)))) = _
  rw [first_bounds, majority_bounds, copy_bounds, inverse_bounds, last_bounds,
    Bounds.exact_seq, Bounds.exact_seq, Bounds.exact_seq, Bounds.exact_seq]

#verify_clean first_bounds
#verify_clean majority_bounds
#verify_clean copy_bounds
#verify_clean inverse_bounds
#verify_clean last_bounds
#verify_clean bounds_exact

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareEntry
