import FormalRV.QParamSpecPPM.Allocator.ContextualAllocation
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge

/-!
# Allocator representations of loops

This module represents loops through the actual allocator, used once, with exact body representations at
each parameter value. `eval_foldl_congr` is the fold lemma, and `AllocatedAs.forRange` and
`AllocatedAs.forRange_uniform` give the loop representations. No loop-channel equality is supplied as a
premise.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ContextualAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.AllocatorStructure
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge

theorem eval_foldl_congr {dim : Nat} {α : Type} (xs : List α)
    (A B : α → BaseCom dim) (ha : ∀ k ∈ xs, ∀ ρ, c_eval (A k) ρ = c_eval (B k) ρ)
    (Ca Cb : BaseCom dim) (hc : ∀ ρ, c_eval Ca ρ = c_eval Cb ρ) :
    ∀ ρ, c_eval (xs.foldl (fun c k => Com.useq c (A k)) Ca) ρ =
      c_eval (xs.foldl (fun c k => Com.useq c (B k)) Cb) ρ := by
  induction xs generalizing Ca Cb with
  | nil => exact hc
  | cons x xs ih =>
    exact ih (fun k hk => ha k (List.mem_cons_of_mem x hk)) _ _
      (fun ρ => by simp only [c_eval_useq, hc, ha x (by simp)])

/-- The compiler allocates the body at the trip ordinal times its symbolic record width.
The body's classical name map cannot escape the loop. -/
theorem AllocatedAs.forRange {cfg : Placement} {before bodyAfter : Cursor}
    {aenv : ArrEnv} {dim : Nat} {env : VarEnv} (v : String) (lo hi : GExpr)
    (p : QParamPPMAST) (F : Nat → BaseCom dim)
    (layout : recordLayoutOK v hi p = true)
    (hbody : ∀ k, AllocatedAs cfg
      ⟨.add before.base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth p))), before.cmap⟩
      bodyAfter aenv dim ((v, lo.eval env aenv + k) :: env) p (F k)) :
    AllocatedAs cfg before
      ⟨.add before.base (.mul (.sub hi lo) (recordPitch v hi (mWidth p))), before.cmap⟩
      aenv dim env (.forRange v lo hi p)
      ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun c k => Com.useq c (F k)) Com.cskip) := by
  classical
  obtain ⟨c, _, hc, _, _⟩ := hbody 0
  have hactual : ∀ k, ∃ A : BaseCom dim,
      c.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) 0 = some A ∧
        ∀ ρ, c_eval A ρ = c_eval (F k) ρ := by
    intro k
    obtain ⟨d, A, hd, hA, he⟩ := hbody k
    have hcd : c = d := by
      have h := hc.symm.trans hd
      exact (Prod.mk.inj (Option.some.inj h)).1
    subst d
    exact ⟨A, hA, he⟩
  choose A hA he using hactual
  refine ⟨.forRange v lo hi c,
    (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
      (fun c k => Com.useq c (A k)) Com.cskip,
    alloc_forRange_of _ _ _ _ _ _ _ _ _ _ _ _ _ layout hc,
    toBaseCom_forRange_foldl dim aenv env 0 v lo hi c A hA, ?_⟩
  exact eval_foldl_congr _ A F (fun k _ => he k) _ _ (fun _ => rfl)

#verify_clean AllocatedAs.forRange

/-- Uniform loops retain their previous cursor expressions. The independence proof
is about the actual body's record width, and the bounded rule above supplies the
same canonical allocator and loop semantics. -/
theorem AllocatedAs.forRange_uniform {cfg : Placement} {before bodyAfter : Cursor}
    {aenv : ArrEnv} {dim : Nat} {env : VarEnv} (v : String) (lo hi : GExpr)
    (p : QParamPPMAST) (F : Nat → BaseCom dim)
    (hfree : v ∉ (mWidth p).freeVars [])
    (hbody : ∀ k, AllocatedAs cfg
      ⟨.add before.base (.mul (.sub (.var v) lo) (mWidth p)), before.cmap⟩
      bodyAfter aenv dim ((v, lo.eval env aenv + k) :: env) p (F k)) :
    AllocatedAs cfg before
      ⟨.add before.base (.mul (.sub hi lo) (mWidth p)), before.cmap⟩
      aenv dim env (.forRange v lo hi p)
      ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun c k => Com.useq c (F k)) Com.cskip) := by
  have hp := FormalRV.QParam.ExprBounds.upperBound_of_not_free v hi (mWidth p) hfree
  have hl : recordLayoutOK v hi p = true := by simp only [recordLayoutOK, hp]; rfl
  simpa only [recordPitch, hp, Option.getD_some] using!
    AllocatedAs.forRange v lo hi p F hl
      (by simpa only [recordPitch, hp, Option.getD_some] using! hbody)

#verify_clean AllocatedAs.forRange_uniform

end FormalRV.QParamSpecPPM.ContextualAllocation
