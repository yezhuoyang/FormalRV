import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCallData

/-! Compiler-generated certificates for the actual retained readout calls. Definition
lookup, argument binding, saved scoping and all local conditions are proved here. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCalls

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open GidneyReadoutCallData
open GidneyReadoutLayout (Layout)

def context (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) :
    ProductionDraft.Context :=
  { GidneyReadoutLayout.context dim p ae with
    gs := [sourceG xBasis], compilerGs := [rawG xBasis], pgs := resolvedG xBasis }

noncomputable def generated (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) :
    ClosedProductionFrontend.Generated (context xBasis dim p ae) 9 (sourceCall xBasis)
      [savedG xBasis] (savedCall xBasis) :=
  (ClosedProductionFrontend.build (context xBasis dim p ae) 9 (sourceCall xBasis)
    [savedG xBasis] (savedCall xBasis)).get (by cases xBasis <;> qppm_kernel_rfl)

theorem output_pin (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) :
    (generated xBasis dim p ae).target.out = GidneyReadoutProduction.scopedTarget xBasis := by
  cases xBasis <;> qppm_kernel_rfl

theorem conditions (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv)
    (hfit : p.syndrome < dim) : (generated xBasis dim p ae).draft.conditions p.values := by
  have hd := p.data_point
  have hr := p.record_point
  have hs := p.separate
  have hspos := p.stride_pos
  have hdb := p.data_fit
  have hrb := p.record_fit
  cases xBasis <;> qppm_prepare_closed [context,GidneyReadoutLayout.context,Layout.values,
    Layout.syndrome]
  all_goals grind

theorem source_elaboration (xBasis : Bool) (ae : ArrEnv) (env : VarEnv) :
    FormalRV.QParam.elabAt [sourceG xBasis] ae 9 env (sourceCall xBasis) =
      FormalRV.QParam.elabAt [] ae 8 env (GidneyReadoutProduction.source xBasis) := by
  cases xBasis <;> qppm_kernel_rfl

theorem source_pin (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv)
    (S : BaseCom dim) :
    PendingCompiler.SourceAt [sourceG xBasis] 9 ae dim p.values 0 (sourceCall xBasis) S ↔
      PendingCompiler.SourceAt [] 8 ae dim p.values 0
        (GidneyReadoutProduction.source xBasis) S := by
  unfold PendingCompiler.SourceAt
  rw [source_elaboration]

theorem error_zero (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) (env : VarEnv) :
    ((generated xBasis dim p ae).draft.bounds env).error = 0 := by
  apply (generated xBasis dim p ae).draft.error_zero
  cases xBasis <;> qppm_kernel_rfl

theorem guards_pin (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) :
    (generated xBasis dim p ae).draft.guards p.values = [] := by
  cases xBasis <;> qppm_kernel_rfl

theorem record_interval (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) :
    (generated xBasis dim p ae).draft.lo p.values = p.dataEnd+3*p.width ∧
    (generated xBasis dim p ae).draft.hi p.values =
      p.dataEnd+3*p.width+(if xBasis then 9 else 0)*p.width := by
  cases xBasis <;> constructor <;> qppm_kernel_rfl

#verify_clean output_pin
#verify_clean conditions
#verify_clean source_elaboration
#verify_clean source_pin
#verify_clean error_zero
#verify_clean guards_pin
#verify_clean record_interval

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCalls
