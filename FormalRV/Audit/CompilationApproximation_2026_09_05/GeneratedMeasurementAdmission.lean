import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyQftStagePacket

/-! The admission tree for the actual Gidney 2025 QFT stage is now generated. The client
proves address inequalities; the H and measurement packets and their composition are internal
to the producer. This is a body compilation theorem, not the full feed-forward QFT. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMeasurementAdmission

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.ProductionFrontend
open GidneyQftStagePacket (source qubit record)

def context (dim D : Nat) : Context :=
  ⟨[], [], [], Synthesis.truncate, 64, [], dim, D, D+12,
    .lit D, .lit (D+3), .lit (D+12)⟩

noncomputable def generated (dim D : Nat) :
    Generated (context dim D) 2 ⟨.lit 0, []⟩ (.lit 0) source :=
  (build (context dim D) 2 ⟨.lit 0, []⟩ (.lit 0) source).get (by rfl)

def environment (base k rec : Nat) : VarEnv := [("base", base), ("k", k), ("mb", rec)]

theorem conditions (dim D base k rec : Nat)
    (hq : base+k < D) (hr : rec < D) (hfit : D+12 < dim) :
    (generated dim D).draft.conditions (environment base k rec) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [environment, nexpr_eval, qubit, record] at * <;> omega)
    | (qppm_decide_true
       change (0 + (base+k)).succ ≤ D
       omega)

theorem error_zero (dim D : Nat) (env : VarEnv) :
    ((generated dim D).draft.bounds env).error = 0 :=
  (generated dim D).draft.error_zero rfl env

theorem correct (dim D base k rec : Nat)
    (hq : base+k < D) (hr : rec < D) (hfit : D+12 < dim) :
    Circ.toQParamPPMAST source = some (generated dim D).stage.raw ∧
      ∃ S actual : BaseCom dim,
        PendingCompiler.SourceAt [] 2 [] dim (environment base k rec) 0 source S ∧
        ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim
          (.lit D) (.lit (D+3)) (.lit (D+12)) (environment base k rec)
          (generated dim D).stage.raw = some actual ∧
        ∃ J : DensityMat dim → DensityMat dim,
          Junk.ApproxLowersUpToJunkOn (RegionComposition.pool (D+12) (D+3) (D+12))
            actual S J 0 := by
  have h := (generated dim D).correct [] rfl (environment base k rec)
    (conditions dim D base k rec hq hr hfit)
  rw [error_zero] at h
  exact h

theorem nonvacuous :
    (generated 15 2).draft.conditions GidneyQftStagePacket.witnessEnv :=
  conditions 15 2 0 0 1 (by omega) (by omega) (by omega)

#verify_clean generated
#verify_clean conditions
#verify_clean error_zero
#verify_clean correct
#verify_clean nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMeasurementAdmission
