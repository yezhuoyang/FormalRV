import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractEntrySummaries
/-! All four bounds remain exact at arbitrary expression entries. This reuses the proved
primitive contraction bounds, preserving a later approximate suffix's entire error budget. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ScopedProductionCore

namespace ShorMultiplicationSubtractEntry

open ShorMultiplicationCondAddEntry
  (prepExit adderExit prepExit_free adderExit_free prep_hygiene)

theorem first_bounds_exact (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (env : VarEnv) :
    (first dim D R M cmap off site record hb).bounds env = Bounds.exact :=
  ShorMaskedInstance.called_bounds_exact (ShorMultiplicationSubtract.prepCapacity cmap)
    ShorMultiplicationSubtract.operands dim D R M off site record (prep_hygiene site hb)
    ShorMultiplicationSubtract.operand_hygiene hb env

theorem middle_bounds_exact (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (middle dim D R M cmap off site record hb hk).bounds env = Bounds.exact :=
  ShorMultiplicationAdderEntry.bounds_exact (ShorMultiplicationSubtract.carryCapacity cmap)
    dim D R M off (prepExit site) (first dim D R M cmap off site record hb).records.base
    (prepExit_free site "k" (by decide) hk) env

theorem last_bounds_exact (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (last dim D R M cmap off site record hb hk).bounds env = Bounds.exact :=
  ShorMaskedInstance.called_bounds_exact (ShorMultiplicationSubtract.tailCapacity cmap)
    ShorMultiplicationSubtract.operands dim D R M off (adderExit site)
    (middle dim D R M cmap off site record hb hk).records.base
    (prep_hygiene _ (adderExit_free site "b" (by decide) hb))
    ShorMultiplicationSubtract.operand_hygiene (adderExit_free site "b" (by decide) hb) env

theorem bounds_exact (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hb hk).bounds env = Bounds.exact := by
  change ((first dim D R M cmap off site record hb).bounds env).seq
    (((middle dim D R M cmap off site record hb hk).bounds env).seq
      ((last dim D R M cmap off site record hb hk).bounds env)) = _
  rw [first_bounds_exact, middle_bounds_exact, last_bounds_exact, Bounds.exact_seq,
    Bounds.exact_seq]

#verify_clean first_bounds_exact
#verify_clean middle_bounds_exact
#verify_clean last_bounds_exact
#verify_clean bounds_exact

end ShorMultiplicationSubtractEntry

end FormalRV.Audit.CompilationApproximation_2026_09_05
