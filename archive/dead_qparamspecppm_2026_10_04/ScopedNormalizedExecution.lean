import FormalRV.QParamSpecPPM.AllocatedNormalization
import FormalRV.QParamSpecPPM.ScopedInterpretation

/-! Connect a printed normalized instruction tree to its original scoped execution. The
operational equalities refer to the existing scoper and interpreter; allocation state and the
all-input channel equality are derived. No correctness or resource bound is assumed here. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedNormalizedExecution

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open ContextualAllocation

theorem allocated_of_denote {gs : PPMGadgetEnv} {tf : Nat} {ae : ArrEnv} {dim : Nat}
    {ab mb ma : GExpr} {env : VarEnv} {raw scopedAST : QParamPPMAST} {width : GExpr}
    {C : BaseCom dim}
    (hs : ScopedCalls.inlineCallsScoped gs tf raw = some (scopedAST, width))
    (hc : ScopedInterpretation.denoteExact gs tf ae dim ab mb ma env raw = some C) :
    ∃ after : Cursor, AllocatedAs ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after
      ae dim env scopedAST C := by
  unfold ScopedInterpretation.denoteExact at hc
  rw [hs] at hc
  change (toCircFresh ab mb ma scopedAST).bind (fun circ ↦ circ.toBaseCom ae dim env 0) =
    some C at hc
  obtain ⟨circ, hcir, hC⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨next, cm, halloc⟩ := (AllocatorStructure.toCircFresh_some_iff ab mb ma scopedAST circ).mp hcir
  exact ⟨⟨next, cm⟩, circ, C, halloc, hC, fun _ ↦ rfl⟩

theorem denote {gs ps : PPMGadgetEnv} {tf pf : Nat} {ae : ArrEnv} {dim : Nat}
    {ab mb ma : GExpr} {env : VarEnv} {raw scopedAST printed : QParamPPMAST} {width pw : GExpr}
    {C : BaseCom dim}
    (hs : ScopedCalls.inlineCallsScoped gs tf raw = some (scopedAST, width))
    (hp : ScopedCalls.inlineCallsScoped ps pf printed = some (DJTransport.normApp scopedAST, pw))
    (hfrag : AllocatedNormalization.runFragment scopedAST = true)
    (hc : ScopedInterpretation.denoteExact gs tf ae dim ab mb ma env raw = some C) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denoteExact ps pf ae dim ab mb ma env printed = some actual ∧
      ∀ ρ, c_eval actual ρ = c_eval C ρ := by
  obtain ⟨after, ha⟩ := allocated_of_denote hs hc
  exact (ScopedInterpretation.RealizesExact.of_allocated hp
    (AllocatedNormalization.normApp hfrag ha)).denote

#verify_clean allocated_of_denote
#verify_clean denote

end FormalRV.QParamSpecPPM.ScopedNormalizedExecution
