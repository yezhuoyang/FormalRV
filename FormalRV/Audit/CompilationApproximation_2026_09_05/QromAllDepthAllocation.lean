import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalAllocation
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthScoping

/-! All-depth allocation and layout certificates for actual saved Lookup scoper output.
The induction reuses the established scoping/counter theorem and local allocation capsules;
no successful recursive allocation or parent resource certificate is assumed. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAllocation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ClosedScopeSpine ClosedQromData QromTargetSpine QromTargetParameters
open QromAllDepthScoping QromLocalAllocation RecordAllocationCapsule

def slots (d W : Nat) : Nat := 9*W*2^d + 117*(2^d-1)

theorem slots_eq (d W : Nat) : slots d W = 3*sites d W := by unfold slots sites; ring

theorem certificate (gs : PPMGadgetEnv)
    (found : gs.find? (fun g ↦ g.name == lookup_target.name) = some lookup_target)
    (d fuel : Nat) (p : Parameters) (hn : p.depth.1.eval [] [] = d)
    (base : GExpr) (am : AMap) (hb : closedE base = true) (hf : 95*d+512 ≤ fuel)
    (out : QParamPPMAST) (next : GExpr)
    (h : ClosedBranchScoping.inlineAt gs fuel base am
      (.call lookup_target.name p.args MapExpr.idM) = some (out,next,[])) :
    Capsule out (3*sites d (p.width.1.eval [] [])) := by
  induction d generalizing fuel p base am out next with
  | zero =>
      obtain ⟨extra, rfl⟩ : ∃ extra, fuel = extra+259 := ⟨fuel-259, by omega⟩
      obtain ⟨leaf,ho,co⟩ := loop_capsule gs extra p base hb
      have hc : ClosedBranchScoping.inlineAt gs (extra+259) base am
          (.call lookup_target.name p.args MapExpr.idM) =
          some (.ite (.nonzero p.depth.1) .nop leaf,leafEnd p base,[]) := by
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
      change out = .ite (.nonzero p.depth.1) .nop leaf at he
      rw [he]
      convert RecordAllocationCapsule.ite (.nonzero p.depth.1) RecordAllocationCapsule.nop co
        using 1
      rw [sites_zero]
      ring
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
      obtain ⟨body,ho,co⟩ := node_capsule gs f (by omega) p.sigma base n1 n2 out1 out2
        _ _ h1 h2 c1 c2
      have cbody : Capsule body (3*sites (d+1) (p.width.1.eval [] [])) := by
        convert co using 1
        simp only [Parameters.high, Parameters.low, sites_succ]
        ring
      have hc : ClosedBranchScoping.inlineAt gs (f+95) base am
          (.call lookup_target.name p.args MapExpr.idM) =
          some (.ite (.nonzero p.depth.1) body .nop,advance n2 15,[]) := by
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
      change out = .ite (.nonzero p.depth.1) body .nop at he
      rw [he]
      simpa only [Nat.add_zero] using
        RecordAllocationCapsule.ite (.nonzero p.depth.1) cbody RecordAllocationCapsule.nop

theorem constructed (gs : PPMGadgetEnv)
    (found : gs.find? (fun g ↦ g.name == lookup_target.name) = some lookup_target)
    (d fuel : Nat) (p : Parameters) (hn : p.depth.1.eval [] [] = d)
    (hf : 95*d+512 ≤ fuel) :
    ∃ out width, ClosedBranchScoping.inlineCallsScoped gs fuel
      (.call lookup_target.name p.args MapExpr.idM) = some (out,width) ∧
      Capsule out (slots d (p.width.1.eval [] [])) ∧
      ∀ env ae, width.eval env ae = sites d (p.width.1.eval [] []) := by
  obtain ⟨out,width,h,hc,hw⟩ := scoping gs found d fuel p hn (.lit 0) [] rfl hf
  refine ⟨out,width,?_,?_,?_⟩
  · simp [ClosedBranchScoping.inlineCallsScoped, h]
  · rw [slots_eq]
    exact certificate gs found d fuel p hn (.lit 0) [] rfl hf out width h
  · intro env ae
    rw [closedE_eval width hc env ae]
    simpa [nexpr_eval] using hw

#verify_clean slots_eq
#verify_clean certificate
#verify_clean constructed

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAllocation
