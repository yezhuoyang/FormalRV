import FormalRV.QParamSpecPPM.Allocator.AllocatedLoops
import FormalRV.QParamSpecPPM.Certificates.StructuralApproximation

/-!
# Allocated loops with evidence only at executed indices

This module represents runtime loop bodies with execution evidence only at the indices that execute;
the allocator's body syntax pin stays unconditional, including for a zero-trip loop. This avoids
imposing quantum address bounds at every natural number just to represent a finite parametric loop. The
results are `AllocatedAs.forRange_bounded`, `AllocatedAs.forRangeDown_bounded` and
`AllocatedAs.forRangeH_bounded`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ContextualAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.AllocatorStructure

theorem AllocatedAs.forRange_bounded {cfg : Placement} {before bodyAfter : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} (v : String) (lo hi : GExpr)
    (p : QParamPPMAST) (F : Nat → BaseCom dim) (bodyCirc : Circ)
    (layout : recordLayoutOK v hi p = true)
    (hsyntax : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
      (.add before.base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth p))))
      before.cmap p = some (bodyCirc, bodyAfter.base, bodyAfter.cmap))
    (hbody : ∀ k < hi.eval env ae - lo.eval env ae, AllocatedAs cfg
      ⟨.add before.base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth p))), before.cmap⟩
      bodyAfter ae dim ((v, lo.eval env ae + k) :: env) p (F k)) :
    AllocatedAs cfg before
      ⟨.add before.base (.mul (.sub hi lo) (recordPitch v hi (mWidth p))), before.cmap⟩
      ae dim env (.forRange v lo hi p)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldl
        (fun C k ↦ Com.useq C (F k)) Com.cskip) := by
  classical
  let A := fun k ↦
    (bodyCirc.toBaseCom ae dim ((v, lo.eval env ae + k) :: env) 0).getD Com.cskip
  have hA : ∀ k < hi.eval env ae - lo.eval env ae,
      bodyCirc.toBaseCom ae dim ((v, lo.eval env ae + k) :: env) 0 = some (A k) ∧
        ∀ ρ, c_eval (A k) ρ = c_eval (F k) ρ := by
    intro k hk
    obtain ⟨c, C, hc, hC, he⟩ := hbody k hk
    have heq : bodyCirc = c := (Prod.mk.inj (Option.some.inj (hsyntax.symm.trans hc))).1
    subst c
    simpa only [A, hC, Option.getD_some] using! And.intro hC he
  refine ⟨.forRange v lo hi bodyCirc,
    (List.range (hi.eval env ae - lo.eval env ae)).foldl
      (fun C k ↦ Com.useq C (A k)) Com.cskip,
    alloc_forRange_of _ _ _ _ _ _ _ _ _ _ _ _ _ layout hsyntax, ?_, ?_⟩
  · exact StructuralApproximation.option_foldl_of_some _ A _ Com.cskip
      (fun k hk ↦ (hA k (List.mem_range.mp hk)).1)
  · exact eval_foldl_congr _ A F (fun k hk ↦ (hA k (List.mem_range.mp hk)).2)
      _ _ (fun _ ↦ rfl)

#verify_clean AllocatedAs.forRange_bounded

theorem AllocatedAs.forRangeDown_bounded {cfg : Placement} {before bodyAfter : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} (v : String) (hi : GExpr)
    (p : QParamPPMAST) (F : Nat → BaseCom dim) (bodyCirc : Circ)
    (layout : recordLayoutOK v hi p = true)
    (hsyntax : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
      (.add before.base (.mul (.var v) (recordPitch v hi (mWidth p))))
      before.cmap p = some (bodyCirc, bodyAfter.base, bodyAfter.cmap))
    (hbody : ∀ k < hi.eval env ae, AllocatedAs cfg
      ⟨.add before.base (.mul (.var v) (recordPitch v hi (mWidth p))), before.cmap⟩
      bodyAfter ae dim ((v, k) :: env) p (F k)) :
    AllocatedAs cfg before
      ⟨.add before.base (.mul hi (recordPitch v hi (mWidth p))), before.cmap⟩
      ae dim env (.forRangeDown v hi p)
      ((List.range (hi.eval env ae)).reverse.foldl
        (fun C k ↦ Com.useq C (F k)) Com.cskip) := by
  let A := fun k ↦ (bodyCirc.toBaseCom ae dim ((v, k) :: env) 0).getD Com.cskip
  have hA : ∀ k < hi.eval env ae,
      bodyCirc.toBaseCom ae dim ((v, k) :: env) 0 = some (A k) ∧
        ∀ ρ, c_eval (A k) ρ = c_eval (F k) ρ := by
    intro k hk
    obtain ⟨c, C, hc, hC, he⟩ := hbody k hk
    have heq : bodyCirc = c := (Prod.mk.inj (Option.some.inj (hsyntax.symm.trans hc))).1
    subst c
    simpa only [A, hC, Option.getD_some] using! And.intro hC he
  refine ⟨.forRangeDown v hi bodyCirc,
    (List.range (hi.eval env ae)).reverse.foldl (fun C k ↦ Com.useq C (A k)) Com.cskip,
    alloc_forRangeDown_of _ _ _ _ _ _ _ _ _ _ _ _ layout hsyntax, ?_, ?_⟩
  · exact StructuralApproximation.option_foldl_of_some _ A _ Com.cskip
      (fun k hk ↦ (hA k (List.mem_range.mp (List.mem_reverse.mp hk))).1)
  · exact eval_foldl_congr _ A F
      (fun k hk ↦ (hA k (List.mem_range.mp (List.mem_reverse.mp hk))).2) _ _ (fun _ ↦ rfl)

theorem AllocatedAs.forRangeH_bounded {cfg : Placement} {before bodyAfter : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} (v : String) (lo hi : GExpr)
    (p : QParamPPMAST) (F : Nat → BaseCom dim) (bodyCirc : Circ)
    (layout : recordLayoutOK v hi p = true)
    (hsyntax : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
      (.add before.base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth p))))
      before.cmap p = some (bodyCirc, bodyAfter.base, bodyAfter.cmap))
    (hbody : ∀ k < hi.eval env ae - lo.eval env ae, AllocatedAs cfg
      ⟨.add before.base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth p))), before.cmap⟩
      bodyAfter ae dim ((v, lo.eval env ae + k) :: env) p (F k)) :
    AllocatedAs cfg before
      ⟨.add before.base (.mul (.sub hi lo) (recordPitch v hi (mWidth p))), before.cmap⟩
      ae dim env (.forRangeH v lo hi p)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldr
        (fun k C ↦ Com.useq (F k) C) Com.cskip) := by
  let A := fun k ↦
    (bodyCirc.toBaseCom ae dim ((v, lo.eval env ae + k) :: env) 0).getD Com.cskip
  have hA : ∀ k < hi.eval env ae - lo.eval env ae,
      bodyCirc.toBaseCom ae dim ((v, lo.eval env ae + k) :: env) 0 = some (A k) ∧
        ∀ ρ, c_eval (A k) ρ = c_eval (F k) ρ := by
    intro k hk
    obtain ⟨c, C, hc, hC, he⟩ := hbody k hk
    have heq : bodyCirc = c := (Prod.mk.inj (Option.some.inj (hsyntax.symm.trans hc))).1
    subst c
    simpa only [A, hC, Option.getD_some] using! And.intro hC he
  refine ⟨.forRangeH v lo hi bodyCirc,
    (List.range (hi.eval env ae - lo.eval env ae)).foldr
      (fun k C ↦ Com.useq (A k) C) Com.cskip,
    alloc_forRangeH_of _ _ _ _ _ _ _ _ _ _ _ _ _ layout hsyntax, ?_, ?_⟩
  · exact StructuralApproximation.option_foldr_of_some _ A _ Com.cskip
      (fun k hk ↦ (hA k (List.mem_range.mp hk)).1)
  · intro ρ
    have h := eval_foldl_congr _ A F (fun k hk ↦ (hA k (List.mem_range.mp hk)).2)
      Com.cskip Com.cskip (fun _ ↦ rfl) ρ
    simpa only [StructuralApproximation.eval_foldl_eq_foldr, c_eval_skip] using! h

#verify_clean AllocatedAs.forRangeDown_bounded
#verify_clean AllocatedAs.forRangeH_bounded

end FormalRV.QParamSpecPPM.ContextualAllocation
