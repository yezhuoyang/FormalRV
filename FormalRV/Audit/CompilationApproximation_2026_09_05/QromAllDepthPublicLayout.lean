import FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetInduction
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromPublicLayout

/-! All-depth public resource conditions, derived by the shared target induction. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthPublicLayout

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ClosedQromData QromTargetParameters QromAllDepthScoping SSAReservation

theorem certificate (gs : PPMGadgetEnv)
    (found : gs.find? (fun g ↦ g.name == lookup_target.name) = some lookup_target)
    (d fuel : Nat) (p : Parameters) (hn : p.depth.1.eval [] [] = d)
    (base : GExpr) (am : AMap) (hb : closedE base = true) (hf : 95*d+512 ≤ fuel)
    (out : QParamPPMAST) (next : GExpr)
    (h : ClosedBranchScoping.inlineAt gs fuel base am
      (.call lookup_target.name p.args MapExpr.idM) = some (out,next,[])) :
    ∀ env ae, (width .c out).eval env ae = 2^d-1 ∧
      conditions .c env ae (p.cb.1.eval env ae) out := by
  apply QromTargetInduction.actual (fun d p _ out ↦ ∀ env ae,
    (width .c out).eval env ae = 2^d-1 ∧ conditions .c env ae (p.cb.1.eval env ae) out)
    ?_ ?_ gs found d fuel p hn base am hb hf out next h
  · intro p base _ _ env ae
    simpa [width, destination, conditions, nexpr_eval, QromPublicLayout.loop_width] using
      QromPublicLayout.loop p base env ae (p.cb.1.eval env ae)
  · intro d p base n1 n2 hn _ _ _ ctx out1 out2 h1 h2 env ae
    have hnode := QromPublicLayout.node d p base n1 n2 hn ctx out1 out2 env ae
      (h1 env ae) (h2 env ae)
    simpa [width, destination, conditions, nexpr_eval] using hnode

theorem for_stage (ctx : ProductionDraft.Context) (d : Nat) (p : Parameters)
    (hn : p.depth.1.eval [] [] = d) (hf : 95*d+512 ≤ ctx.tf)
    (s : ClosedProductionCompile.Stage ctx [lookup_target]
      (.call lookup_target.name p.args MapExpr.idM)) :
    ∀ env ae, (width .c s.out).eval env ae = 2^d-1 ∧
      conditions .c env ae (p.cb.1.eval env ae) s.out :=
  QromTargetInduction.stage_property ctx d p hn hf _
    (fun out next h ↦ certificate [lookup_target] (by simp) d ctx.tf p hn
      (.lit 0) [] rfl hf out next h) s

#verify_clean certificate
#verify_clean for_stage

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthPublicLayout
