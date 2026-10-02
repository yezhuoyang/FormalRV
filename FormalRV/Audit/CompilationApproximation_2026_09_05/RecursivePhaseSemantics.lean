import FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseData
import FormalRV.QParamSpecPPM.ApproximateTargetCongruence

/-! A decreasing retained call with a strictly positive local synthesis error. Source
execution, scoped target execution and the total error are derived for every recursion
depth. This regression isolates recursive composition, not a Shor correctness claim. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseSemantics

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ContextualAllocation RecursivePhaseData

noncomputable def sourceCommand (dim k : Nat) : Nat → BaseCom dim
  | 0 => Com.cskip
  | n+1 => Com.useq (RzTruncationPacket.sourceCommand dim 0 k) (sourceCommand dim k n)

def frozenSource (n k : Nat) : Circ := .ite (.nonzero (.lit n))
  (.seq (.Rz (.lit 0) (.lit k))
    (.call "phase" [.sub (.lit n) (.lit 1), .lit k] MapExpr.idM)) .skip

theorem source_binding (e k : GExpr) (env : VarEnv) (ae : ArrEnv) :
    sourceGadget.body.substE (sourceGadget.params.zip
      ([e, k].map (fun x ↦ GExpr.lit (x.eval env ae)))) =
        frozenSource (e.eval env ae) (k.eval env ae) := rfl

theorem source_execution (n extra dim k : Nat) (env : VarEnv) (ae : ArrEnv)
    (e f : GExpr) (hn : e.eval env ae = n) (hk : f.eval env ae = k) :
    SourceExecution.At sourceGadgets (3*n+extra+3) ae dim env 0
      (.call "phase" [e, f] MapExpr.idM) (sourceCommand dim k n) := by
  induction n generalizing e f with
  | zero =>
    apply SourceExecution.At.call_id [e, f] MapExpr.idM (g := sourceGadget) rfl rfl rfl
    rw [source_binding, hn, hk]
    apply SourceExecution.At.ite_false (.nonzero (.lit 0)) rfl
    exact SourceExecution.At.skip _ _ _ _ _ _
  | succ n ih =>
    rw [show 3*(n+1)+extra+3 = (3*n+extra+5)+1 by omega]
    apply SourceExecution.At.call_id [e, f] MapExpr.idM (g := sourceGadget) rfl rfl rfl
    rw [source_binding, hn, hk]
    apply SourceExecution.At.ite_true (.nonzero (.lit (n+1))) (by simp [GPred.eval, nexpr_eval])
    apply SourceExecution.At.seq
    · exact RzTruncationPacket.source _ _ _ _ _ _ _ _
    · exact ih (.sub (.lit (n+1)) (.lit 1)) (.lit k) (by simp [nexpr_eval]) rfl

def output (depth : GExpr) : Nat → QParamPPMAST
  | 0 => .ite (.nonzero depth) .nop .nop
  | n+1 => .ite (.nonzero depth) (.app .nop (output (.sub depth (.lit 1)) n)) .nop

theorem target_binding (e k base : GExpr) :
    resolvedBody.substEWithAvoid (base.freeVars [] ++ MapExpr.idM.freeVars [])
      (["d", "k"].zip [e, k]) =
      .ite (.nonzero e) (.app .nop (.call "phase" [.sub e (.lit 1), k] MapExpr.idM)) .nop := rfl

theorem scoping (n extra : Nat) (e k base : GExpr) (hc : closedE e = true)
    (hn : e.eval [] [] = n) :
    ClosedBranchScoping.inlineAt resolvedGadgets (3*n+extra+3) base []
      (.call "phase" [e, k] MapExpr.idM) = some (output e n, base, []) := by
  induction n generalizing e with
  | zero =>
    apply ClosedBranchScoping.call_id _ _ _ _ [] [] _ _ _ _ rfl rfl
    rw [target_binding]
    apply ClosedBranchScoping.selected_false
    · simp [ClosedBranchScoping.decision, ClosedBranchScoping.closedP, hc, GPred.eval, hn]
    · rfl
  | succ n ih =>
    rw [show 3*(n+1)+extra+3 = (3*n+extra+5)+1 by omega]
    apply ClosedBranchScoping.call_id _ _ _ _ [] [] _ _ _ _ rfl rfl
    rw [target_binding]
    apply ClosedBranchScoping.selected_true
    · simp [ClosedBranchScoping.decision, ClosedBranchScoping.closedP, hc, GPred.eval, hn]
    · apply ClosedBranchScoping.app
      · rfl
      · exact ih (.sub e (.lit 1)) (by simp [closedE, hc])
          (by simp [nexpr_eval, hn])

theorem allocated (n dim : Nat) (depth : GExpr) (cfg : Placement) (st : Cursor)
    (env : VarEnv) (ae : ArrEnv) :
    AllocatedAs cfg st st ae dim env (output depth n) Com.cskip := by
  induction n generalizing depth with
  | zero =>
    simpa only [output, ite_self] using
      (AllocatedAs.nop cfg st ae dim env).ite (.nonzero depth)
        (AllocatedAs.nop cfg st ae dim env)
  | succ n ih =>
    have h := (AllocatedAs.nop cfg st ae dim env).app (ih (.sub depth (.lit 1)))
    have hi := h.ite (.nonzero depth) (AllocatedAs.nop cfg st ae dim env)
    obtain ⟨c, actual, ha, hd, he⟩ := hi
    refine ⟨c, actual, ha, hd, ?_⟩
    intro ρ
    rw [he]
    split <;> simp [c_eval]

theorem region (n dim k : Nat) (hfit : 1 < dim) :
    ApproximateRegionComposition.Capsule dim 1 1 1 1 Com.cskip (sourceCommand dim k n)
      id ((n : ℝ) * RzTruncationPacket.error k) 1 1 1 := by
  induction n with
  | zero =>
    simpa [sourceCommand] using
      ApproximateRegionComposition.skip dim 1 1 1 (by omega) (by omega) hfit
  | succ n ih =>
    have h := (RzTruncationPacket.region dim 1 1 1 0 k (by omega) (by omega) (by omega) hfit).seq ih
    have ht := h.target_congr (Q := Com.cskip) (fun ρ _ ↦ by simp [c_eval])
    simpa only [sourceCommand, one_mul, mul_one, Function.comp_id, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm] using ht

theorem positive_error (n k : Nat) (hn : 0 < n) : 0 < (n : ℝ) * RzTruncationPacket.error k :=
  mul_pos (by exact_mod_cast hn) (RzTruncationPacket.error_pos k)

/-- The bound can be made informative at every depth; it is not a universal large
allowance that accepts arbitrary output channels. -/
theorem error_lt_half (n : Nat) : (n : ℝ) * RzTruncationPacket.error (n+4) < 1/2 := by
  have hn : (n : ℝ) < (2 : ℝ)^n := by
    exact_mod_cast (Nat.lt_two_pow_self : n < 2^n)
  have hp := Real.pi_lt_four
  unfold RzTruncationPacket.error
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^(n+4))]
  rw [pow_add]
  norm_num
  nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (le_of_lt (sub_pos.mpr hp))]

#verify_clean source_binding
#verify_clean source_execution
#verify_clean target_binding
#verify_clean scoping
#verify_clean allocated
#verify_clean region
#verify_clean positive_error
#verify_clean error_lt_half

end FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseSemantics
