import FormalRV.Audit.CompilationApproximation_2026_09_05.QromRecursiveQuantumStep
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantitativeAllDepth

/-! Every depth of the actual saved Lookup call has a quantum compiler certificate under
explicit scalar admission. The target induction supplies the real recursive outputs and
cursors; the quantum induction supplies their semantics rather than assuming them. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthQuantum

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters QromSourceCallFacts QromRecursiveQuantumContract ClosedQromData

theorem actual (gs : PPMGadgetEnv)
    (hfound : gs.find? (fun g ↦ g.name == lookup_target.name) = some lookup_target)
    (d tf : Nat) (p : Parameters) (hd : value p.depth = d)
    (base : GExpr) (am : ScopedCalls.AMap) (hb : closedE base = true) (hf : 95*d+512 ≤ tf)
    (out : QParamPPMAST) (next : GExpr)
    (h : ClosedBranchScoping.inlineAt gs tf base am
      (.call lookup_target.name p.args MapExpr.idM) = some (out,next,[])) :
    Certified d p base out :=
  QromQuantitativeContract.forget
    (QromQuantitativeAllDepth.actual gs hfound d tf p hd base am hb hf out next h)

theorem constructed (d tf : Nat) (p : Parameters) (hd : value p.depth = d)
    (hf : 95*d+512 ≤ tf) :
    ∃ out width, ClosedBranchScoping.inlineCallsScoped [lookup_target] tf
      (.call lookup_target.name p.args MapExpr.idM) = some (out,width) ∧
      Certified d p (.lit 0) out := by
  obtain ⟨out,width,ho,hc,hw⟩ := QromAllDepthScoping.scoping [lookup_target] (by simp)
    d tf p hd (.lit 0) [] rfl hf
  exact ⟨out,width,by simp [ClosedBranchScoping.inlineCallsScoped,ho],
    actual [lookup_target] (by simp) d tf p hd (.lit 0) [] rfl hf out width ho⟩

theorem stage (ctx : ProductionDraft.Context) (d : Nat) (p : Parameters)
    (hd : value p.depth = d) (hf : 95*d+512 ≤ ctx.tf)
    (s : ClosedProductionCompile.Stage ctx [lookup_target]
      (.call lookup_target.name p.args MapExpr.idM)) : Certified d p (.lit 0) s.out := by
  apply QromTargetInduction.stage_property ctx d p hd hf (Certified d p (.lit 0)) _ s
  intro out next h
  exact actual [lookup_target] (by simp) d ctx.tf p hd (.lit 0) [] rfl hf out next h

#verify_clean actual
#verify_clean constructed
#verify_clean stage

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthQuantum
