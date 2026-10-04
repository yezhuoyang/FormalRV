import FormalRV.QParamSpecPPM.Allocator.ContextualAllocation
import FormalRV.QParamPPM.ScopedCalls

/-!
# Interpretation after checked VM resource scoping

This companion uses exactly the existing synthesis policy, record allocator,
`Circ.toBaseCom`, and `c_eval`. Its additional pass is `inlineCallsScoped`, whose
allocation result must be pinned by the compiler certificate. It does not identify
the legacy inliner (which reused callee ancillas) with the allocatedAST interpretation.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedInterpretation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamPPM.ScopedCalls
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.ContextualAllocation

noncomputable def denote (policy : Synthesis.Policy) (rawGenv : PPMGadgetEnv)
    (fuel : Nat) (aenv : ArrEnv) (dim : Nat) (ab mb ma : GExpr)
    (env : VarEnv) (p : QParamPPMAST) : Option (BaseCom dim) := do
  let genv ← Synthesis.resolveGadgets policy rawGenv
  let resolved ← Synthesis.resolve policy p
  let (allocatedAST, _) ← inlineCallsScoped genv fuel resolved
  let c ← toCircFresh ab mb ma allocatedAST
  c.toBaseCom aenv dim env 0

/-- Exact primitive programs resolve only reached calls. A reached symbolic synthesis
operation is refused by the scoped adapter; unrelated library definitions are not run. -/
noncomputable def denoteExact (rawGenv : PPMGadgetEnv) (fuel : Nat)
    (aenv : ArrEnv) (dim : Nat) (ab mb ma : GExpr) (env : VarEnv)
    (p : QParamPPMAST) : Option (BaseCom dim) := do
  let (allocatedAST, _) ← inlineCallsScoped rawGenv fuel p
  let c ← toCircFresh ab mb ma allocatedAST
  c.toBaseCom aenv dim env 0

def RealizesExact (genv : PPMGadgetEnv) (fuel : Nat)
    (cfg : Placement) (before after : Cursor) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (p : QParamPPMAST) (C : BaseCom dim) : Prop :=
  ∃ allocatedAST width,
    inlineCallsScoped genv fuel p = some (allocatedAST, width) ∧
    AllocatedAs cfg before after aenv dim env allocatedAST C

theorem RealizesExact.of_allocated {genv : PPMGadgetEnv} {fuel : Nat}
    {cfg : Placement} {before after : Cursor} {aenv : ArrEnv} {dim : Nat} {env : VarEnv}
    {p allocatedAST : QParamPPMAST} {width : GExpr} {C : BaseCom dim}
    (hs : inlineCallsScoped genv fuel p = some (allocatedAST, width))
    (ha : AllocatedAs cfg before after aenv dim env allocatedAST C) :
    RealizesExact genv fuel cfg before after aenv dim env p C := ⟨allocatedAST, width, hs, ha⟩

theorem RealizesExact.denote {genv : PPMGadgetEnv} {fuel : Nat}
    {ab mb ma : GExpr} {after : Cursor} {aenv : ArrEnv}
    {dim : Nat} {env : VarEnv} {p : QParamPPMAST} {C : BaseCom dim}
    (h : RealizesExact genv fuel ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after
      aenv dim env p C) :
    ∃ actual : BaseCom dim,
      denoteExact genv fuel aenv dim ab mb ma env p = some actual ∧
      ∀ ρ, c_eval actual ρ = c_eval C ρ := by
  obtain ⟨allocatedAST, width, hs, c, actual, ha, hd, he⟩ := h
  refine ⟨actual, ?_, he⟩
  change allocCircAt ab mb ma (.lit 0) (.lit 0) [] allocatedAST =
    some (c, after.base, after.cmap) at ha
  unfold denoteExact
  simp [hs, toCircFresh, ha, hd]

/-- Exact syntax and actual allocator provenance precede the local channel proof. -/
def Realizes (policy : Synthesis.Policy) (genv : PPMGadgetEnv) (fuel : Nat)
    (cfg : Placement) (before after : Cursor) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (p : QParamPPMAST) (C : BaseCom dim) : Prop :=
  ∃ resolved allocatedAST width,
    Synthesis.resolve policy p = some resolved ∧
    inlineCallsScoped genv fuel resolved = some (allocatedAST, width) ∧
    AllocatedAs cfg before after aenv dim env allocatedAST C

theorem Realizes.of_allocated {policy : Synthesis.Policy} {genv : PPMGadgetEnv} {fuel : Nat}
    {cfg : Placement} {before after : Cursor} {aenv : ArrEnv} {dim : Nat} {env : VarEnv}
    {p resolved allocatedAST : QParamPPMAST} {width : GExpr} {C : BaseCom dim}
    (hr : Synthesis.resolve policy p = some resolved)
    (hs : inlineCallsScoped genv fuel resolved = some (allocatedAST, width))
    (ha : AllocatedAs cfg before after aenv dim env allocatedAST C) :
    Realizes policy genv fuel cfg before after aenv dim env p C :=
  ⟨resolved, allocatedAST, width, hr, hs, ha⟩

theorem Realizes.denote {policy : Synthesis.Policy} {rawGenv genv : PPMGadgetEnv}
    {fuel : Nat} {ab mb ma : GExpr} {after : Cursor} {aenv : ArrEnv}
    {dim : Nat} {env : VarEnv} {p : QParamPPMAST} {C : BaseCom dim}
    (hg : Synthesis.resolveGadgets policy rawGenv = some genv)
    (h : Realizes policy genv fuel ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after
      aenv dim env p C) :
    ∃ actual : BaseCom dim,
      denote policy rawGenv fuel aenv dim ab mb ma env p = some actual ∧
      ∀ ρ, c_eval actual ρ = c_eval C ρ := by
  obtain ⟨resolved, allocatedAST, width, hr, hs, c, actual, ha, hd, he⟩ := h
  refine ⟨actual, ?_, he⟩
  change allocCircAt ab mb ma (.lit 0) (.lit 0) [] allocatedAST =
    some (c, after.base, after.cmap) at ha
  unfold FormalRV.QParamSpecPPM.ScopedInterpretation.denote
  simp [hg, hr, hs, toCircFresh, ha, hd]

#verify_clean FormalRV.QParamSpecPPM.ScopedInterpretation.Realizes.denote
#verify_clean FormalRV.QParamSpecPPM.ScopedInterpretation.RealizesExact.denote

end FormalRV.QParamSpecPPM.ScopedInterpretation
