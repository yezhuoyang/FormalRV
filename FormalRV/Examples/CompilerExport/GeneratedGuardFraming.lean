import FormalRV.Compile.Lowering.Scoped.Control.ScopedControlFraming
import FormalRV.Examples.CompilerExport.ScopedNestedGuards

/-! The saved nested-runtime-guard example uses the generic framed-body construction.
Both branch replay observations and the reserved ceiling are preserved at arbitrary offsets. -/
namespace FormalRV.CompilerExportTests.GeneratedGuardFraming

open FormalRV.Compile
open TranslationValidation (Environment)
open ScopedNestedGuards (cfg compiled)
open NestedRuntimeGuardsFixture (target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem checked : ScopedControlFraming.check 0 compiled.2 = true := by decide +kernel

noncomputable def certificate (env : Environment) (offset : ProgramRelocation.Offsets) :=
  ScopedControlFraming.construct compiled.2 checked
    (ScopedNestedGuards.resources env offset).names offset env target.gadgets 0 target.mergedDecls

theorem decoded (env : Environment) (offset : ProgramRelocation.Offsets) :
    (TargetDerivationProducer.certify target.gadgets compiled.2.budget 0
      (CallAtomicCorrespondence.context env offset) compiled.1.instructions).isSome = true :=
  TargetDerivationComplete.accepted (certificate env offset).decoding

theorem reservations (env : Environment) (offset : ProgramRelocation.Offsets) :
    SparseReplay.ceiling (compiled.2.tree offset 0 env) =
      SparseReplay.ceiling (certificate env offset).tree :=
  ScopedControlFraming.ceiling (certificate env offset).compatible

#verify_clean checked
#verify_clean decoded
#verify_clean reservations

end FormalRV.CompilerExportTests.GeneratedGuardFraming
