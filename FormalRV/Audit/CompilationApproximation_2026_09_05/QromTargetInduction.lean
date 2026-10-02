import FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetOutput
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthScoping
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthStage

/-! One induction principle for properties of the actual all-depth saved target. Clients
prove a leaf rule and a rule for the checked local context around the two recursive calls;
they do not reconstruct scoping or repeat the decreasing-parameter proof. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetInduction

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ClosedScopeSpine ClosedQromData QromTargetSpine QromTargetParameters
open QromTargetOutput QromAllDepthScoping

/-- The same structural induction with the actual child scoper cursor equations exposed. -/
theorem actual_with_cursors (P : Nat → Parameters → GExpr → QParamPPMAST → Prop)
    (leaf : ∀ p base, p.depth.1.eval [] [] = 0 → closedE base = true →
      P 0 p base (.ite (.nonzero p.depth.1) .nop (leafOutput p base)))
    (step : ∀ d p base n1 n2, p.depth.1.eval [] [] = d+1 →
      closedE base = true → closedE n1 = true → closedE n2 = true →
      n1.eval [] [] = base.eval [] [] + 21 + sites d (p.width.1.eval [] []) →
      n2.eval [] [] = n1.eval [] [] + 3 + sites d (p.width.1.eval [] []) →
      ∀ (ctx : Context p.sigma base n1) out1 out2,
        P d p.high (advance base 21) out1 → P d p.low (advance n1 3) out2 →
        P (d+1) p base (.ite (.nonzero p.depth.1) (ctx.fill out1 out2 n2) .nop))
    (gs : PPMGadgetEnv)
    (found : gs.find? (fun g ↦ g.name == lookup_target.name) = some lookup_target)
    (d fuel : Nat) (p : Parameters) (hn : p.depth.1.eval [] [] = d)
    (base : GExpr) (am : AMap) (hb : closedE base = true) (hf : 95*d+512 ≤ fuel)
    (out : QParamPPMAST) (next : GExpr)
    (h : ClosedBranchScoping.inlineAt gs fuel base am
      (.call lookup_target.name p.args MapExpr.idM) = some (out,next,[])) :
    P d p base out := by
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
      exact leaf p base hn hb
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
      apply step d p base n1 n2 hn hb hc1 hc2
      · simpa only [advance_eval, Parameters.high] using hw1
      · simpa only [advance_eval, Parameters.low] using hw2
      · exact c1
      · exact c2

#verify_clean actual_with_cursors

theorem actual (P : Nat → Parameters → GExpr → QParamPPMAST → Prop)
    (leaf : ∀ p base, p.depth.1.eval [] [] = 0 → closedE base = true →
      P 0 p base (.ite (.nonzero p.depth.1) .nop (leafOutput p base)))
    (step : ∀ d p base n1 n2, p.depth.1.eval [] [] = d+1 →
      closedE base = true → closedE n1 = true → closedE n2 = true →
      ∀ (ctx : Context p.sigma base n1) out1 out2,
        P d p.high (advance base 21) out1 → P d p.low (advance n1 3) out2 →
        P (d+1) p base (.ite (.nonzero p.depth.1) (ctx.fill out1 out2 n2) .nop))
    (gs : PPMGadgetEnv)
    (found : gs.find? (fun g ↦ g.name == lookup_target.name) = some lookup_target)
    (d fuel : Nat) (p : Parameters) (hn : p.depth.1.eval [] [] = d)
    (base : GExpr) (am : AMap) (hb : closedE base = true) (hf : 95*d+512 ≤ fuel)
    (out : QParamPPMAST) (next : GExpr)
    (h : ClosedBranchScoping.inlineAt gs fuel base am
      (.call lookup_target.name p.args MapExpr.idM) = some (out,next,[])) :
    P d p base out :=
  actual_with_cursors P leaf
    (fun d p base n1 n2 hn hb hc1 hc2 _ _ ↦ step d p base n1 n2 hn hb hc1 hc2)
    gs found d fuel p hn base am hb hf out next h

#verify_clean actual

theorem stage_property (ctx : ProductionDraft.Context) (d : Nat) (p : Parameters)
    (hn : p.depth.1.eval [] [] = d) (hf : 95*d+512 ≤ ctx.tf) (P : QParamPPMAST → Prop)
    (checked : ∀ out next, ClosedBranchScoping.inlineAt [lookup_target] ctx.tf (.lit 0) []
      (.call lookup_target.name p.args MapExpr.idM) = some (out,next,[]) → P out)
    (s : ClosedProductionCompile.Stage ctx [lookup_target]
      (.call lookup_target.name p.args MapExpr.idM)) : P s.out := by
  have hg : s.gadgets = [lookup_target] := Option.some.inj
    (s.library.symm.trans (QromAllDepthStage.library ctx.policy))
  have hr : s.resolved = .call lookup_target.name p.args MapExpr.idM :=
    Option.some.inj (s.resolution.symm.trans rfl)
  have ht := s.scoping
  rw [hg, hr] at ht
  obtain ⟨out,width,h,hc,hw⟩ := scoping [lookup_target] (by simp) d ctx.tf p hn
    (.lit 0) [] rfl hf
  have hs : ClosedBranchScoping.inlineCallsScoped [lookup_target] ctx.tf
      (.call lookup_target.name p.args MapExpr.idM) = some (out,width) := by
    simp [ClosedBranchScoping.inlineCallsScoped, h]
  have he := congrArg Prod.fst (Option.some.inj (ht.symm.trans hs))
  change s.out = out at he
  rw [he]
  exact checked out width h

#verify_clean stage_property

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetInduction
