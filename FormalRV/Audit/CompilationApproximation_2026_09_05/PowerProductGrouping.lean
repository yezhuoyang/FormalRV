import FormalRV.Audit.CompilationApproximation_2026_09_05.PowerProductData
import FormalRV.QParamSpecPPM.SourceRunGrouping

/-! Actual mixed-run bodies shared by all three Shor audits. This checks the sequence
regrouping bridge for the complete parametric bodies. It does not claim that the remaining
nested-loop allocation obligations or saved target specification rows have been discharged. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.PowerProductGrouping

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM

def grouped := SourceRunGrouping.normalize ekera_source.body

theorem source_bodies : cain_source.body = ekera_source.body ∧
    gidney_source.body = ekera_source.body := ⟨rfl, rfl⟩

theorem parameter_bindings : cain_source.params = cain_target.params ∧
    ekera_source.params = ekera_target.params ∧ gidney_source.params = gidney_target.params :=
  ⟨rfl, rfl, rfl⟩

theorem association_checked : grouped.shape.check [] 32 = true := rfl

theorem changed : (grouped.out == ekera_source.body) = false := rfl

theorem source_transport (ae : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    {S : BaseCom dim} (h : SourceExecution.At [] 32 ae dim env off grouped.out S) :
    ∃ C, SourceExecution.At [] 32 ae dim env off ekera_source.body C ∧
      SourceSequenceAssociation.Related S C :=
  grouped.shape.sound [] 32 ae dim env off association_checked h

#verify_clean source_bodies
#verify_clean parameter_bindings
#verify_clean association_checked
#verify_clean changed
#verify_clean source_transport

end FormalRV.Audit.CompilationApproximation_2026_09_05.PowerProductGrouping
