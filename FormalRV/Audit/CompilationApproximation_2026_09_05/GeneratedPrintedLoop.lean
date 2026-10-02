import FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedPrintedMeasurement

/-! Repeated calls to the actual saved Gidney QFT-stage gadget. The loop is symbolic: every
iteration receives fresh private preparation/record slots and returns the shared syndrome
clean. The source data and retained-record intervals are disjoint. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedPrintedLoop

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.ProductionFrontend
open GeneratedPrintedMeasurement (gidney_source gidney_target compilerGadget resolved)

def args : List GExpr := [.var "base", .var "i", .add (.var "cb") (.var "i")]

def source : Circ :=
  .forRange "i" (.lit 0) (.var "n") (.call "gQftStage" args MapExpr.idM)

def saved : QParamPPMAST :=
  .forRange "i" (.lit 0) (.var "n") (.call "gQftStage" args MapExpr.idM)

def environment (base cb n : Nat) : VarEnv := [("base", base), ("cb", cb), ("n", n)]

def context (dim D n : Nat) : Context :=
  ⟨[gidney_source], [compilerGadget], resolved, Synthesis.truncate, 64, [], dim, D, D+12*n,
    .lit D, .lit (D+3*n), .lit (D+12*n)⟩

noncomputable def generated (dim D n : Nat) :
    Generated (context dim D n) 4 ⟨.lit 0, []⟩ (.lit 0) source :=
  (build (context dim D n) 4 ⟨.lit 0, []⟩ (.lit 0) source).get (by rfl)

theorem raw_pin (dim D n : Nat) : (generated dim D n).stage.raw = saved :=
  Option.some.inj ((generated dim D n).stage.compilation.symm.trans (by rfl))

theorem conditions (dim D base cb n : Nat)
    (hsep : base+n ≤ cb) (hdata : cb+n ≤ D) (hfit : D+12*n < dim) :
    (generated dim D n).draft.conditions (environment base cb n) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [environment, nexpr_eval, FormalRV.Symbolic.NExpr.subst, context, args] at * <;> omega)
    | (rename_i i hi he
       change cb+(0+i) = base+(0+i) at he
       change i < n-0 at hi
       omega)
    | (rename_i i hi
       change i < n-0 at hi
       qppm_decide_true
       change (0+(base+(0+i))).succ ≤ D
       omega)

theorem error_zero (dim D n : Nat) (env : VarEnv) :
    ((generated dim D n).draft.bounds env).error = 0 :=
  (generated dim D n).draft.error_zero rfl env

theorem intervals (dim D base cb n : Nat) :
    (generated dim D n).draft.lo (environment base cb n) = D+3*n ∧
      (generated dim D n).draft.hi (environment base cb n) = D+12*n := by
  change D+3*n = D+3*n ∧ D+3*n+9*(n-0) = D+12*n
  omega

theorem correct (dim D base cb n : Nat)
    (hsep : base+n ≤ cb) (hdata : cb+n ≤ D) (hfit : D+12*n < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [gidney_source] 4 [] dim (environment base cb n) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate [gidney_target] 64 [] dim
        (.lit D) (.lit (D+3*n)) (.lit (D+12*n)) (environment base cb n) saved = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool (D+12*n) (D+3*n) (D+12*n))
          actual S J 0 := by
  obtain ⟨_, S, actual, hs, ht, J, hj⟩ := (generated dim D n).correct [gidney_target] rfl
    (environment base cb n) (conditions dim D base cb n hsep hdata hfit)
  rw [raw_pin] at ht
  rw [error_zero, (intervals dim D base cb n).1, (intervals dim D base cb n).2] at hj
  exact ⟨S, actual, hs, ht, J, hj⟩

theorem nonvacuous : (generated 30 5 2).draft.conditions (environment 0 3 2) :=
  conditions 30 5 0 3 2 (by omega) (by omega) (by omega)

theorem empty_loop : (generated 1 0 0).draft.conditions (environment 0 0 0) :=
  conditions 1 0 0 0 0 (by omega) (by omega) (by omega)

#verify_clean generated
#verify_clean raw_pin
#verify_clean conditions
#verify_clean error_zero
#verify_clean intervals
#verify_clean correct
#verify_clean nonvacuous
#verify_clean empty_loop

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedPrintedLoop
