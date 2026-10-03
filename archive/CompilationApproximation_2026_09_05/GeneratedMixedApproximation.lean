import FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMixedRuns
import FormalRV.QParamSpecPPM.ResourceAmplificationBounds

/-! Regrouping is not restricted to zero-error programs. An exact merged prefix followed
by a parametric truncated-rotation loop retains the sum of local approximation errors. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMixedApproximation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.ProductionFrontend
open FormalRV.QParamSpecPPM.ScopedProductionCore
open GeneratedMixedRuns (gate context)

def loop : Circ := .forRange "i" (.lit 0) (.var "n")
  (.Rz (.var "q") (.add (.var "k") (.var "i")))
def source : Circ := .seq gate (.seq gate loop)
def environment (q k n : Nat) : VarEnv := [("q", q), ("k", k), ("n", n)]

noncomputable def generated (dim D : Nat) :
    Generated (context dim D) 8 ⟨.lit 0, []⟩ (.lit 0) source :=
  (build (context dim D) 8 ⟨.lit 0, []⟩ (.lit 0) source).get (by rfl)

theorem conditions (dim D q k n : Nat) (hq : q < D) (hfit : D < dim) :
    (generated dim D).draft.conditions (environment q k n) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [environment, nexpr_eval] at * <;> omega)
    | (qppm_and_true
       all_goals (qppm_decide_true; change (0+q).succ ≤ D; omega))

theorem prefix_amplification (dim D q k n : Nat) (hq : q < dim) :
    (runBounds [] 6 (context dim D).cfg ⟨.lit 0, []⟩ [] dim
      (environment q k n) (.lit 0) (.seq gate gate)).targetAmp = 1 := by
  change ExactChannelBounds.factor
    (Com.useq Com.cskip (Com.useq Com.cskip
      (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) (0+q))))) = 1
  rw [Nat.zero_add]
  simp only [ExactChannelBounds.factor,
    ResourceAmplificationBounds.unitaryFactor_eq_one
      (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) q) (.app1 hq), mul_one]

theorem budget (dim D q k n : Nat) (hq : q < dim) :
    ((generated dim D).draft.bounds (environment q k n)).error =
      ((List.range n).map (fun i ↦ RzTruncationPacket.error (k+i))).sum := by
  change (Bounds.seq
    (runBounds [] 6 (context dim D).cfg ⟨.lit 0, []⟩ [] dim (environment q k n)
      (.lit 0) (.seq gate gate))
    (Bounds.loop (fun i ↦ ⟨RzTruncationPacket.error (k+(0+i)), 1, 1, 1⟩) (n-0))).error = _
  rw [Bounds.seq, prefix_amplification dim D q k n hq]
  simp only [runBounds, mul_zero, zero_add, mul_one, Nat.sub_zero]
  rw [Bounds.loop_unit]

theorem intervals (dim D q k n : Nat) :
    (generated dim D).draft.lo (environment q k n) = D ∧
      (generated dim D).draft.hi (environment q k n) = D := by
  change D = D ∧ D + 0*(n-0) = D
  simp

theorem correct (dim D q k n : Nat) (hq : q < D) (hfit : D < dim) :
    Circ.toQParamPPMAST source = some (generated dim D).stage.raw ∧
      ∃ S actual : BaseCom dim,
        PendingCompiler.SourceAt [] 8 [] dim (environment q k n) 0 source S ∧
        ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit D) (.lit D)
          (.lit D) (environment q k n) (generated dim D).stage.raw = some actual ∧
        ∃ J : DensityMat dim → DensityMat dim,
          Junk.ApproxLowersUpToJunkOn (RegionComposition.pool D D D) actual S J
            (((List.range n).map (fun i ↦ RzTruncationPacket.error (k+i))).sum) := by
  have h := (generated dim D).correct [] rfl (environment q k n)
    (conditions dim D q k n hq hfit)
  rw [budget dim D q k n (hq.trans hfit)] at h
  rw [(intervals dim D q k n).1, (intervals dim D q k n).2] at h
  exact h

theorem nonzero_witness : (generated 2 1).draft.conditions (environment 0 7 2) ∧
    0 < ((generated 2 1).draft.bounds (environment 0 7 2)).error := by
  refine ⟨conditions 2 1 0 7 2 (by omega) (by omega), ?_⟩
  rw [budget 2 1 0 7 2 (by omega)]
  change 0 < RzTruncationPacket.error 7 + (RzTruncationPacket.error 8 + 0)
  linarith [RzTruncationPacket.error_pos 7, RzTruncationPacket.error_pos 8]

#verify_clean generated
#verify_clean conditions
#verify_clean prefix_amplification
#verify_clean budget
#verify_clean intervals
#verify_clean correct
#verify_clean nonzero_witness

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMixedApproximation
