import FormalRV.QParamSpecPPM.GuardedProductionConditions

/-! Nonzero conditional approximation and negative generated record checks. These clients
inspect syntax and arithmetic only; no child correctness certificate is supplied. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GuardedProducerRegression

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.GuardedProductionFrontend

def context (dim : Nat) : Context :=
  ⟨[], [], [], Synthesis.truncate, 64, [], dim, 4, 16, .lit 4, .lit 7, .lit 16⟩

def approximate : Circ := .cif (.lit 2) (.Rz (.lit 0) (.var "k"))
def approximateTarget : QParamPPMAST := .cond ⟨.lit 2, .c⟩ .nop

noncomputable def approximateGenerated (dim : Nat) :
    Generated (context dim) 2 approximate [] approximateTarget :=
  (build (context dim) 2 approximate [] approximateTarget).get (by rfl)

theorem approximate_conditions (dim k : Nat) (hfit : 16 < dim) :
    (approximateGenerated dim).draft.conditions [("k", k)] := by
  qppm_solve_guarded [context]

theorem conditional_error (dim k : Nat) :
    ((approximateGenerated dim).draft.bounds [("k", k)]).error =
      RzTruncationPacket.error k := rfl

theorem nonzero_error (dim k : Nat) :
    0 < ((approximateGenerated dim).draft.bounds [("k", k)]).error := by
  rw [conditional_error]
  exact RzTruncationPacket.error_pos k

theorem useful_error (dim : Nat) :
    ((approximateGenerated dim).draft.bounds [("k", 7)]).error < 1 / 16 := by
  rw [conditional_error]
  norm_num [RzTruncationPacket.error]
  linarith [Real.pi_lt_four]

theorem approximate_correct (dim k : Nat) (hfit : 16 < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [] 2 [] dim [("k", k)] 0 approximate S ∧
      ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit 4) (.lit 7) (.lit 16)
        [("k", k)] approximateTarget = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 16 7 7)
          actual S J (RzTruncationPacket.error k) := by
  simpa only [conditional_error] using ((approximateGenerated dim).correct [("k", k)]
    (approximate_conditions dim k hfit)).2

def overwritesControl : Circ := .cif (.lit 2) (.CX (.lit 0) (.lit 2))

def overwriteStage (dim : Nat) : ProductionCompile.At (context dim) (.lit 0) overwritesControl :=
  (ProductionCompile.compileAt (context dim) (.lit 0) overwritesControl).get (by rfl)

noncomputable def overwriteGenerated (dim : Nat) :
    Generated (context dim) 2 overwritesControl [] (overwriteStage dim).raw :=
  (build (context dim) 2 overwritesControl [] (overwriteStage dim).raw).get (by rfl)

theorem control_write_rejected (dim : Nat) :
    ¬ (overwriteGenerated dim).draft.conditions [] := by
  intro h
  qppm_reduce_guarded at h
  simp_all [nexpr_eval]

def overwritesEarlier : Circ :=
  .seq (.cif (.lit 2) (.CX (.lit 0) (.lit 1))) (.X (.lit 2))

def suffixStage (dim : Nat) : ProductionCompile.At (context dim) (.lit 0) overwritesEarlier :=
  (ProductionCompile.compileAt (context dim) (.lit 0) overwritesEarlier).get (by rfl)

noncomputable def suffixGenerated (dim : Nat) :
    Generated (context dim) 3 overwritesEarlier [] (suffixStage dim).raw :=
  (build (context dim) 3 overwritesEarlier [] (suffixStage dim).raw).get (by rfl)

theorem suffix_write_rejected (dim : Nat) :
    ¬ (suffixGenerated dim).draft.conditions [] := by
  intro h
  qppm_reduce_guarded at h
  simp_all [context, nexpr_eval]

def controlledCX : Circ := .cif (.lit 2) (.CX (.lit 0) (.lit 1))

def cxStage (dim : Nat) : ProductionCompile.At (context dim) (.lit 0) controlledCX :=
  (ProductionCompile.compileAt (context dim) (.lit 0) controlledCX).get (by rfl)

noncomputable def cxGenerated (dim : Nat) :
    Generated (context dim) 2 controlledCX [] (cxStage dim).raw :=
  (build (context dim) 2 controlledCX [] (cxStage dim).raw).get (by rfl)

theorem cx_conditions (dim : Nat) (hfit : 16 < dim) :
    (cxGenerated dim).draft.conditions [] := by
  qppm_solve_guarded [context]

theorem cx_correct (dim : Nat) (hfit : 16 < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [] 2 [] dim [] 0 controlledCX S ∧
      ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit 4) (.lit 7) (.lit 16)
        [] (cxStage dim).raw = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 16 7 16) actual S J 0 := by
  exact ((cxGenerated dim).correct [] (cx_conditions dim hfit)).2

theorem cx_nonvacuous : (cxGenerated 17).draft.conditions [] := cx_conditions 17 (by omega)

def wrongControl (dim : Nat) : QParamPPMAST :=
  match (cxStage dim).raw with
  | .cond _ body => .cond ⟨.lit 3, .c⟩ body
  | _ => .nop

noncomputable def wrongGenerated (dim : Nat) :
    Generated (context dim) 2 controlledCX [] (wrongControl dim) :=
  (build (context dim) 2 controlledCX [] (wrongControl dim)).get (by rfl)

theorem wrong_target_control_rejected (dim : Nat) :
    ¬ (wrongGenerated dim).draft.conditions [] := by
  intro h
  qppm_reduce_guarded at h
  simp_all [nexpr_eval]

theorem approximate_nonvacuous : (approximateGenerated 17).draft.conditions [("k", 7)] :=
  approximate_conditions 17 7 (by omega)

#verify_clean approximateGenerated
#verify_clean approximate_conditions
#verify_clean conditional_error
#verify_clean nonzero_error
#verify_clean useful_error
#verify_clean approximate_correct
#verify_clean overwriteGenerated
#verify_clean control_write_rejected
#verify_clean suffixGenerated
#verify_clean suffix_write_rejected
#verify_clean cxGenerated
#verify_clean cx_conditions
#verify_clean cx_correct
#verify_clean cx_nonvacuous
#verify_clean wrongGenerated
#verify_clean wrong_target_control_rejected
#verify_clean approximate_nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.GuardedProducerRegression
