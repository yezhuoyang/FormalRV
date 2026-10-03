import FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetParameters

/-! Every depth of the actual saved Lookup target scopes successfully at an explicit linear
fuel bound. The induction uses the real recursive arguments and checked local receipts;
its ancilla count is a conclusion about the returned scoper counter. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthScoping

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ClosedScopeSpine ClosedQromData QromTargetSpine QromTargetParameters

def sites (d W : Nat) : Nat := 3*W*2^d + 39*(2^d-1)

theorem sites_zero (W : Nat) : sites 0 W = 3*W := by simp [sites]

theorem sites_succ (d W : Nat) : sites (d+1) W = 21+sites d W+3+sites d W+15 := by
  have hp : 0 < 2^d := by positivity
  have hstep : 2^(d+1)-1 = 2*(2^d-1)+1 := by rw [pow_succ]; omega
  simp only [sites]
  rw [hstep, pow_succ]
  ring

theorem scoping (gs : PPMGadgetEnv)
    (found : gs.find? (fun g ↦ g.name == lookup_target.name) = some lookup_target)
    (d fuel : Nat) (p : Parameters) (hn : p.depth.1.eval [] [] = d)
    (base : GExpr) (am : AMap) (hb : closedE base = true) (hf : 95*d+512 ≤ fuel) :
    ∃ out next, ClosedBranchScoping.inlineAt gs fuel base am
      (.call lookup_target.name p.args MapExpr.idM) = some (out,next,[]) ∧
      closedE next = true ∧
      next.eval [] [] = base.eval [] [] + sites d (p.width.1.eval [] []) := by
  induction d generalizing fuel p base am with
  | zero =>
      obtain ⟨extra, rfl⟩ : ∃ extra, fuel = extra+259 := ⟨fuel-259, by omega⟩
      obtain ⟨out, ho⟩ := loop_scope gs extra p base hb
      refine ⟨.ite (.nonzero p.depth.1) .nop out, leafEnd p base, ?_,
        leafEnd_closed p base hb, ?_⟩
      · apply ClosedBranchScoping.call_id gs (extra+258) base (leafEnd p base) am []
          lookup_target.name p.args lookup_target _ found rfl
        rw [closed_free base hb]
        change ClosedBranchScoping.inlineAt gs (extra+258) base []
          (lookup_target.body.substEWithAvoid [] p.sigma) = _
        rw [body_pin, guard_binding]
        apply ClosedBranchScoping.selected_false
        · simp [ClosedBranchScoping.decision, ClosedBranchScoping.closedP, p.depth.2,
            GPred.eval, hn]
        · exact ho
      · rw [leafEnd_eval, sites_zero]
  | succ d ih =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f+95 := ⟨fuel-95, by omega⟩
      have hf' : 95*d+512 ≤ f := by omega
      have hnHigh : p.high.depth.1.eval [] [] = d := by
        simp only [Parameters.high, Index.sub, Index.lit, nexpr_eval, hn]
        omega
      have hnLow : p.low.depth.1.eval [] [] = d := hnHigh
      obtain ⟨out1,n1,h1,hc1,hw1⟩ := ih (f+18) p.high hnHigh (advance base 21) []
        (advance_closed base 21 hb) (by omega)
      obtain ⟨out2,n2,h2,hc2,hw2⟩ := ih f p.low hnLow (advance n1 3) []
        (advance_closed n1 3 hc1) hf'
      rw [← first_binding] at h1
      rw [← second_binding] at h2
      obtain ⟨out, ho⟩ := node_scope gs f (by omega) p.sigma base n1 n2 out1 out2 h1 h2
      refine ⟨.ite (.nonzero p.depth.1) out .nop, advance n2 15, ?_,
        advance_closed n2 15 hc2, ?_⟩
      · apply ClosedBranchScoping.call_id gs (f+94) base (advance n2 15) am []
          lookup_target.name p.args lookup_target _ found rfl
        rw [closed_free base hb]
        change ClosedBranchScoping.inlineAt gs (f+94) base []
          (lookup_target.body.substEWithAvoid [] p.sigma) = _
        rw [body_pin, guard_binding]
        apply ClosedBranchScoping.selected_true
        · simp [ClosedBranchScoping.decision, ClosedBranchScoping.closedP, p.depth.2,
            GPred.eval, hn]
        · exact ho
      · simp only [advance_eval, Parameters.high, Parameters.low] at hw1 hw2 ⊢
        rw [hw2, hw1, sites_succ]
        omega

theorem zero_origin (gs : PPMGadgetEnv)
    (found : gs.find? (fun g ↦ g.name == lookup_target.name) = some lookup_target)
    (d : Nat) (p : Parameters) (hn : p.depth.1.eval [] [] = d) :
    ∃ out width, ClosedBranchScoping.inlineCallsScoped gs (95*d+512)
      (.call lookup_target.name p.args MapExpr.idM) = some (out,width) ∧
      ∀ env ae, width.eval env ae = sites d (p.width.1.eval [] []) := by
  obtain ⟨out,width,h,hc,hw⟩ := scoping gs found d (95*d+512) p hn (.lit 0) [] rfl le_rfl
  refine ⟨out,width,?_,?_⟩
  · simp [ClosedBranchScoping.inlineCallsScoped, h]
  · intro env ae
    rw [closedE_eval width hc env ae]
    simpa [nexpr_eval] using hw

#verify_clean sites_zero
#verify_clean sites_succ
#verify_clean scoping
#verify_clean zero_origin

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthScoping
