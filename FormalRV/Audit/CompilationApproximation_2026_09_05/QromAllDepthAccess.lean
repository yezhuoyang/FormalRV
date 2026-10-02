import FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetInduction
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalAccess
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthRecords

/-! Every read in the actual saved target has a preceding creation on its execution path,
at all recursion depths and for every choice of measured outcomes and table values. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAccess

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ClosedQromData QromTargetParameters QromAllDepthScoping AccessSummary

theorem certificate (gs : PPMGadgetEnv)
    (found : gs.find? (fun g ↦ g.name == lookup_target.name) = some lookup_target)
    (d fuel : Nat) (p : Parameters) (hn : p.depth.1.eval [] [] = d)
    (base : GExpr) (am : AMap) (hb : closedE base = true) (hf : 95*d+512 ≤ fuel)
    (out : QParamPPMAST) (next : GExpr)
    (h : ClosedBranchScoping.inlineAt gs fuel base am
      (.call lookup_target.name p.args MapExpr.idM) = some (out,next,[])) :
    ∀ env ae, Verified out env ae := by
  apply QromTargetInduction.actual (fun _ _ _ out ↦ ∀ env ae, Verified out env ae)
    ?_ ?_ gs found d fuel p hn base am hb hf out next h
  · intro p base _ hb env ae
    apply AccessContinuation.ite _
      (by simp [GPred.arrSyms, QromLocalAccess.index_arrays]) (AccessContinuation.nop env ae)
    exact QromLocalAccess.loop p base (ClosedIndexArrays.closed _ hb) env ae
  · intro d p base n1 n2 _ hb hc1 hc2 ctx out1 out2 h1 h2 env ae
    apply AccessContinuation.ite _ (by simp [GPred.arrSyms, QromLocalAccess.index_arrays])
      _ (AccessContinuation.nop env ae)
    exact QromLocalAccess.node p base n1 n2 (ClosedIndexArrays.closed _ hb)
      (ClosedIndexArrays.closed _ hc1) (ClosedIndexArrays.closed _ hc2)
      ctx out1 out2 env ae (h1 env ae) (h2 env ae)

theorem for_stage {ctx : ProductionDraft.Context} {d : Nat} {p : Parameters}
    (cert : QromAllDepthRecords.Certificate ctx d p)
    (hn : p.depth.1.eval [] [] = d) (hf : 95*d+512 ≤ ctx.tf) :
    ∀ env ae, Verified cert.target.out env ae := by
  exact QromTargetInduction.stage_property ctx d p hn hf _
    (fun out next h ↦ certificate [lookup_target] (by simp) d ctx.tf p hn
      (.lit 0) [] rfl hf out next h) cert.target

theorem execution {ctx : ProductionDraft.Context} {d : Nat} {p : Parameters}
    (cert : QromAllDepthRecords.Certificate ctx d p)
    (hn : p.depth.1.eval [] [] = d) (hf : 95*d+512 ≤ ctx.tf)
    (env : VarEnv) (ae : ArrEnv) (choose : List Nat → Bool) :
    Safe [] (trace choose env ae cert.target.out) :=
  (for_stage cert hn hf env ae).read_before_write choose

#verify_clean certificate
#verify_clean for_stage
#verify_clean execution

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAccess
