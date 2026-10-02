import FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetOutput
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthScoping

/-! Public-output intervals of the actual scoped Lookup target, at every recursion depth.
The two child origins and the final parent destination are checked from the saved argument
expressions. The result counts reserved writes, including conditional bodies. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromPublicSupport

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ClosedScopeSpine ClosedQromData QromTargetSpine QromTargetParameters
open QromTargetOutput QromAllDepthScoping SSAReservation

theorem front_empty (σ : List (String × GExpr)) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    writes .c env ae (prefixResult σ base).1 = [] := by qppm_kernel_rfl

theorem middle_empty (σ : List (String × GExpr)) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    writes .c env ae (middleResult σ base).1 = [] := by qppm_kernel_rfl

theorem leaf_empty (p : Parameters) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    writes .c env ae (leafResult p base).1 = [] := by qppm_kernel_rfl

theorem suffix_written (p : Parameters) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    writes .c env ae (suffixResult p.sigma base).1 =
      [p.cb.1.eval env ae + 2^p.depth.1.eval env ae - 2] := by qppm_kernel_rfl

theorem loop_empty (p : Parameters) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    writes .c env ae (leafOutput p base) = [] := by
  simp [leafOutput, writes, leaf_empty]

theorem node_public (d : Nat) (p : Parameters) (hn : p.depth.1.eval [] [] = d+1)
    (base n1 n2 : GExpr) (ctx : QromTargetOutput.Context p.sigma base n1)
    (out1 out2 : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (c1 : Within (p.high.cb.1.eval env ae) (2^d-1) (writes .c env ae out1))
    (c2 : Within (p.low.cb.1.eval env ae) (2^d-1) (writes .c env ae out2)) :
    Within (p.cb.1.eval env ae) (2^(d+1)-1) (writes .c env ae (ctx.fill out1 out2 n2)) := by
  have hp : 0 < 2^d := by positivity
  have hl : p.low.cb.1.eval env ae = p.cb.1.eval env ae + (2^d-1) := by
    simp only [Parameters.low, Index.sub, Index.add, Index.pow, Index.lit, nexpr_eval,
      closedE_eval _ p.depth.2 env ae, hn]
    rw [show d+1-1 = d by omega]
    omega
  have ht : p.cb.1.eval env ae + 2^(d+1) - 2 = p.cb.1.eval env ae + ((2^d-1)+(2^d-1)) := by
    rw [pow_succ]
    omega
  have hc : (2^d-1)+(2^d-1)+1 = 2^(d+1)-1 := by rw [pow_succ]; omega
  change Within (p.cb.1.eval env ae) (2^d-1) (writes .c env ae out1) at c1
  rw [hl] at c2
  have children := within_append c1 c2
  have last : Within (p.cb.1.eval env ae + ((2^d-1)+(2^d-1))) 1
      [p.cb.1.eval env ae + 2^(d+1) - 2] := by simp [ht, Within]
  have all := within_append children last
  rw [fill_writes, front_empty, middle_empty, suffix_written,
    closedE_eval _ p.depth.2 env ae, hn]
  simpa only [hc, List.nil_append, List.append_assoc] using all

theorem certificate (gs : PPMGadgetEnv)
    (found : gs.find? (fun g ↦ g.name == lookup_target.name) = some lookup_target)
    (d fuel : Nat) (p : Parameters) (hn : p.depth.1.eval [] [] = d)
    (base : GExpr) (am : AMap) (hb : closedE base = true) (hf : 95*d+512 ≤ fuel)
    (out : QParamPPMAST) (next : GExpr)
    (h : ClosedBranchScoping.inlineAt gs fuel base am
      (.call lookup_target.name p.args MapExpr.idM) = some (out,next,[])) :
    ∀ env ae, Within (p.cb.1.eval env ae) (2^d-1) (writes .c env ae out) := by
  induction d generalizing fuel p base am out next with
  | zero =>
      obtain ⟨extra, rfl⟩ : ∃ extra, fuel = extra+259 := ⟨fuel-259, by omega⟩
      have ho := leaf_output gs extra p base hb
      have hc : ClosedBranchScoping.inlineAt gs (extra+259) base am
          (.call lookup_target.name p.args MapExpr.idM) =
          some (.ite (.nonzero p.depth.1) .nop (leafOutput p base),leafEnd p base,[]) := by
        apply ClosedBranchScoping.call_id gs (extra+258) base (leafEnd p base) am []
          lookup_target.name p.args lookup_target _ found rfl
        rw [closed_free base hb]
        change ClosedBranchScoping.inlineAt gs (extra+258) base []
          (lookup_target.body.substEWithAvoid [] p.sigma) = _
        rw [body_pin, guard_binding]
        apply ClosedBranchScoping.selected_false
        · simp [ClosedBranchScoping.decision, ClosedBranchScoping.closedP, p.depth.2,
            GPred.eval, hn]
        · exact ho
      have he := congrArg Prod.fst (Option.some.inj (h.symm.trans hc))
      change out = .ite (.nonzero p.depth.1) .nop (leafOutput p base) at he
      rw [he]
      intro env ae
      simp [writes, destination, loop_empty, Within]
  | succ d ih =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f+95 := ⟨fuel-95, by omega⟩
      have hf' : 95*d+512 ≤ f := by omega
      have hnHigh : p.high.depth.1.eval [] [] = d := by
        simp only [Parameters.high, Index.sub, Index.lit, nexpr_eval, hn]
        omega
      have hnLow : p.low.depth.1.eval [] [] = d := hnHigh
      obtain ⟨out1,n1,h1,hc1,hw1⟩ := scoping gs found d (f+18) p.high hnHigh
        (advance base 21) [] (advance_closed base 21 hb) (by omega)
      obtain ⟨out2,n2,h2,hc2,hw2⟩ := scoping gs found d f p.low hnLow
        (advance n1 3) [] (advance_closed n1 3 hc1) hf'
      have c1 := ih (f+18) p.high hnHigh (advance base 21) []
        (advance_closed base 21 hb) (by omega) out1 n1 h1
      have c2 := ih f p.low hnLow (advance n1 3) [] (advance_closed n1 3 hc1) hf' out2 n2 h2
      rw [← first_binding] at h1
      rw [← second_binding] at h2
      obtain ⟨ctx,ho⟩ := node_output gs f (by omega) p.sigma base n1 n2 out1 out2 h1 h2
      have hc : ClosedBranchScoping.inlineAt gs (f+95) base am
          (.call lookup_target.name p.args MapExpr.idM) =
          some (.ite (.nonzero p.depth.1) (ctx.fill out1 out2 n2) .nop,advance n2 15,[]) := by
        apply ClosedBranchScoping.call_id gs (f+94) base (advance n2 15) am []
          lookup_target.name p.args lookup_target _ found rfl
        rw [closed_free base hb]
        change ClosedBranchScoping.inlineAt gs (f+94) base []
          (lookup_target.body.substEWithAvoid [] p.sigma) = _
        rw [body_pin, guard_binding]
        apply ClosedBranchScoping.selected_true
        · simp [ClosedBranchScoping.decision, ClosedBranchScoping.closedP, p.depth.2,
            GPred.eval, hn]
        · exact ho
      have he := congrArg Prod.fst (Option.some.inj (h.symm.trans hc))
      change out = .ite (.nonzero p.depth.1) (ctx.fill out1 out2 n2) .nop at he
      rw [he]
      intro env ae
      simpa only [writes, destination, Option.map_none, Option.toList_none,
        List.append_nil] using node_public d p hn base n1 n2 ctx out1 out2 env ae
          (c1 env ae) (c2 env ae)

#verify_clean front_empty
#verify_clean middle_empty
#verify_clean leaf_empty
#verify_clean suffix_written
#verify_clean loop_empty
#verify_clean node_public
#verify_clean certificate

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromPublicSupport
