import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.PrintedMeasurementData

/-! The actual saved Gidney QFT-stage call through the automatic producer. Its Hadamard
returns a clean syndrome before the printed measurement. Only address and library checks
are client proofs; the channel bridge, local frames and composition are generated. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedPrintedMeasurement

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.ProductionFrontend

def compilerGadget : PPMGadget :=
  ⟨gidney_source.name, gidney_source.params,
    (Circ.toQParamPPMAST gidney_source.body).getD .nop⟩
def resolved : PPMGadgetEnv :=
  (Synthesis.resolveGadgets Synthesis.truncate [gidney_target]).getD []
def args : List GExpr := [.var "base", .var "k", .var "mb"]
def invocation : Circ := .call "gQftStage" args MapExpr.idM
def emitted : QParamPPMAST := .call "gQftStage" args MapExpr.idM
def environment (base k rec : Nat) : VarEnv := [("base", base), ("k", k), ("mb", rec)]

def context (dim D : Nat) : Context :=
  ⟨[gidney_source], [compilerGadget], resolved, Synthesis.truncate, 64, [], dim, D, D+12,
    .lit D, .lit (D+3), .lit (D+12)⟩

noncomputable def generated (dim D : Nat) :
    Generated (context dim D) 3 ⟨.lit 0, []⟩ (.lit 0) invocation :=
  (build (context dim D) 3 ⟨.lit 0, []⟩ (.lit 0) invocation).get (by rfl)

theorem parameter_bindings : gidney_target.name = gidney_source.name ∧
    gidney_target.params = gidney_source.params := ⟨rfl, rfl⟩

theorem raw_pin (dim D : Nat) : (generated dim D).stage.raw = emitted :=
  Option.some.inj ((generated dim D).stage.compilation.symm.trans (by rfl))

theorem conditions (dim D base k rec : Nat)
    (hq : base+k < D) (hr : rec < D) (hqr : rec ≠ base+k) (hfit : D+12 < dim) :
    (generated dim D).draft.conditions (environment base k rec) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [environment, nexpr_eval] at * <;> omega)
    | (rename_i he; change rec = base+k at he; exact hqr he)
    | (qppm_decide_true; change (0+(base+k)).succ ≤ D; omega)

theorem error_zero (dim D : Nat) (env : VarEnv) :
    ((generated dim D).draft.bounds env).error = 0 :=
  (generated dim D).draft.error_zero rfl env

theorem intervals (dim D base k rec : Nat) :
    (generated dim D).draft.lo (environment base k rec) = D+3 ∧
      (generated dim D).draft.hi (environment base k rec) = D+12 := by
  change D+3 = D+3 ∧ D+3+9 = D+12
  omega

theorem correct (dim D base k rec : Nat)
    (hq : base+k < D) (hr : rec < D) (hqr : rec ≠ base+k) (hfit : D+12 < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [gidney_source] 3 [] dim (environment base k rec) 0
        invocation S ∧
      ScopedInterpretation.denote Synthesis.truncate [gidney_target] 64 [] dim
        (.lit D) (.lit (D+3)) (.lit (D+12)) (environment base k rec) emitted = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool (D+12) (D+3) (D+12))
          actual S J 0 := by
  obtain ⟨_, S, actual, hs, ht, J, hj⟩ := (generated dim D).correct [gidney_target] rfl
    (environment base k rec) (conditions dim D base k rec hq hr hqr hfit)
  rw [raw_pin] at ht
  rw [error_zero, (intervals dim D base k rec).1, (intervals dim D base k rec).2] at hj
  exact ⟨S, actual, hs, ht, J, hj⟩

theorem nonvacuous : (generated 15 2).draft.conditions (environment 0 0 1) :=
  conditions 15 2 0 0 1 (by omega) (by omega) (by omega) (by omega)

#verify_clean generated
#verify_clean parameter_bindings
#verify_clean raw_pin
#verify_clean conditions
#verify_clean error_zero
#verify_clean intervals
#verify_clean correct
#verify_clean nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedPrintedMeasurement
