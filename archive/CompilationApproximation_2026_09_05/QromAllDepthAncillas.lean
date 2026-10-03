import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAncillaSupport
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthRecords

/-! Every preparation in the actual all-depth target has a distinct reservation. This
reuses the real scoper counter and the checked local write lists; data qubits are excluded. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAncillas

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ClosedScopeSpine ClosedQromData QromTargetSpine QromTargetParameters
open QromTargetOutput QromAllDepthScoping QromAncillaSupport SSAReservation

theorem certificate (gs : PPMGadgetEnv)
    (found : gs.find? (fun g ↦ g.name == lookup_target.name) = some lookup_target)
    (d fuel : Nat) (p : Parameters) (hn : p.depth.1.eval [] [] = d)
    (base : GExpr) (am : AMap) (hb : closedE base = true) (hf : 95*d+512 ≤ fuel)
    (out : QParamPPMAST) (next : GExpr)
    (h : ClosedBranchScoping.inlineAt gs fuel base am
      (.call lookup_target.name p.args MapExpr.idM) = some (out,next,[])) :
    ∀ env ae, Within (base.eval env ae) (sites d (p.width.1.eval [] []))
      (writes .anc env ae out) := by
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
      change Within (base.eval env ae) (sites 0 (p.width.1.eval [] []))
        ([] ++ writes .anc env ae (leafOutput p base))
      simpa only [List.nil_append, sites_zero] using loop_within p base hb env ae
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
      change Within (base.eval env ae) (sites (d+1) (p.width.1.eval [] []))
        (writes .anc env ae (ctx.fill out1 out2 n2) ++ [])
      rw [List.append_nil]
      apply node_within d (p.width.1.eval [] []) p base n1 n2 ctx out1 out2 env ae
      · rw [closedE_eval n1 hc1 env ae, hw1, advance_eval,
          ← closedE_eval base hb env ae]
        rfl
      · rw [closedE_eval n2 hc2 env ae, hw2, advance_eval,
          ← closedE_eval n1 hc1 env ae]
        rfl
      · exact c1 env ae
      · exact c2 env ae

theorem for_stage {ctx : ProductionDraft.Context} {d : Nat} {p : Parameters}
    (cert : QromAllDepthRecords.Certificate ctx d p)
    (hn : p.depth.1.eval [] [] = d) (hf : 95*d+512 ≤ ctx.tf) :
    ∀ env ae, Within 0 (sites d (p.width.1.eval [] [])) (writes .anc env ae cert.target.out) := by
  have hg : cert.target.gadgets = [lookup_target] := Option.some.inj
    (cert.target.library.symm.trans (QromAllDepthStage.library ctx.policy))
  have hr : cert.target.resolved = .call lookup_target.name p.args MapExpr.idM :=
    Option.some.inj (cert.target.resolution.symm.trans rfl)
  have ht := cert.target.scoping
  rw [hg, hr] at ht
  obtain ⟨out,width,h,hc,hw⟩ := scoping [lookup_target] (by simp) d ctx.tf p hn
    (.lit 0) [] rfl hf
  have hs : ClosedBranchScoping.inlineCallsScoped [lookup_target] ctx.tf
      (.call lookup_target.name p.args MapExpr.idM) = some (out,width) := by
    simp [ClosedBranchScoping.inlineCallsScoped, h]
  have he := congrArg Prod.fst (Option.some.inj (ht.symm.trans hs))
  change cert.target.out = out at he
  rw [he]
  exact certificate [lookup_target] (by simp) d ctx.tf p hn (.lit 0) [] rfl hf out width h

theorem admitted {ctx : ProductionDraft.Context} {d : Nat} {p : Parameters}
    (cert : QromAllDepthRecords.Certificate ctx d p)
    (hn : p.depth.1.eval [] [] = d) (hf : 95*d+512 ≤ ctx.tf)
    (env : VarEnv) (ae : ArrEnv) (limit : Nat)
    (fit : ctx.ab.eval env ae + sites d (p.width.1.eval [] []) ≤ limit) :
    (writes .anc env ae cert.target.out).Nodup ∧
      ∀ a ∈ writes .anc env ae cert.target.out, ctx.ab.eval env ae + a < limit := by
  have h := for_stage cert hn hf env ae
  refine ⟨h.1, ?_⟩
  intro a ha
  have hb := (h.2 a ha).2
  omega

#verify_clean certificate
#verify_clean for_stage
#verify_clean admitted

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAncillas
