import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddEntryProvider
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPreparationUnitBounds
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryUnitBounds

/-! All four bounds remain exact at arbitrary expression entries. This reuses the proved
primitive contraction bounds, preserving a later approximate suffix's entire error budget. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ScopedProductionCore

namespace ShorMultiplicationChain

theorem majority_bounds_exact (cap : ShorMultiplicationCarry.Capacity)
    (dim D R M : Nat) (off site record : GExpr)
    (hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true)
    (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (majority cap dim D R M off site record hy hs).bounds env = Bounds.exact :=
  ShorMultiplicationCarry.ascending_bounds_exact cap dim D R M
    off (.var "bits") site record hy env

theorem unmajority_bounds_exact (cap : ShorMultiplicationCarry.Capacity)
    (dim D R M : Nat) (off site record : GExpr)
    (hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true)
    (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (unmajority cap dim D R M off site record hy hs).bounds env = Bounds.exact :=
  ShorMultiplicationCarry.descending_bounds_exact cap .uma dim D R M
    off (.var "bits") site record hy env

end ShorMultiplicationChain

namespace ShorMultiplicationAdderEntry

theorem bounds_exact (cap : ShorMultiplicationCarry.Capacity)
    (dim D R M : Nat) (off site record : GExpr)
    (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called cap dim D R M off site record hs).bounds env = Bounds.exact := by
  have hf : (first cap dim D R M off site record hs).bounds env = Bounds.exact :=
    ShorMultiplicationChain.majority_bounds_exact cap dim D R M off site record
      (site_hygiene site hs) hs env
  have ht : (second cap dim D R M off site record hs).bounds env = Bounds.exact :=
    ShorMultiplicationChain.unmajority_bounds_exact cap dim D R M off (nextSite site)
      (first cap dim D R M off site record hs).records.base
      (site_hygiene _ (nextSite_free site hs)) (nextSite_free site hs) env
  change ((first cap dim D R M off site record hs).bounds env).seq
    ((second cap dim D R M off site record hs).bounds env) = _
  rw [hf, ht, Bounds.exact_seq]

end ShorMultiplicationAdderEntry

namespace ShorMultiplicationCondAddEntry

theorem first_bounds_exact (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (env : VarEnv) :
    (first dim D R M cmap off site record hb).bounds env = Bounds.exact :=
  ShorMaskedInstance.called_bounds_exact (ShorMaskedInstance.standard 23 cmap)
    ShorMultiplicationMasked.operands dim D R M off site record (prep_hygiene site hb)
    ShorMultiplicationMasked.operand_hygiene hb env

theorem middle_bounds_exact (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (middle dim D R M cmap off site record hb hk).bounds env = Bounds.exact :=
  ShorMultiplicationAdderEntry.bounds_exact (ShorMultiplicationCarry.standard cmap)
    dim D R M off (prepExit site) (first dim D R M cmap off site record hb).records.base
    (prepExit_free site "k" (by decide) hk) env

theorem last_bounds_exact (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (last dim D R M cmap off site record hb hk).bounds env = Bounds.exact :=
  ShorMaskedInstance.called_bounds_exact (ShorMultiplicationCondAdd.tailCapacity cmap)
    ShorMultiplicationMasked.operands dim D R M off (adderExit site)
    (middle dim D R M cmap off site record hb hk).records.base
    (prep_hygiene _ (adderExit_free site "b" (by decide) hb))
    ShorMultiplicationMasked.operand_hygiene (adderExit_free site "b" (by decide) hb) env

theorem bounds_exact (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hb hk).bounds env = Bounds.exact := by
  change ((first dim D R M cmap off site record hb).bounds env).seq
    (((middle dim D R M cmap off site record hb hk).bounds env).seq
      ((last dim D R M cmap off site record hb hk).bounds env)) = _
  rw [first_bounds_exact, middle_bounds_exact, last_bounds_exact, Bounds.exact_seq,
    Bounds.exact_seq]

end ShorMultiplicationCondAddEntry

#verify_clean ShorMultiplicationChain.majority_bounds_exact
#verify_clean ShorMultiplicationChain.unmajority_bounds_exact
#verify_clean ShorMultiplicationAdderEntry.bounds_exact
#verify_clean ShorMultiplicationCondAddEntry.first_bounds_exact
#verify_clean ShorMultiplicationCondAddEntry.middle_bounds_exact
#verify_clean ShorMultiplicationCondAddEntry.last_bounds_exact
#verify_clean ShorMultiplicationCondAddEntry.bounds_exact

end FormalRV.Audit.CompilationApproximation_2026_09_05
