import FormalRV.QParamSpecPPM.ScopedPackets.ScopedCompilation
import FormalRV.Examples.Grover.ScopedArtifact

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace FormalRV.Examples.Grover.ScopedCompilation

open FormalRV.QParamSpecPPM.ScopedCompilation
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Grover.ScopedArtifact
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM.DJTransport

prog_def source from "FormalRV/Examples/Grover/Grover.prog"
prog_env sourceGadgets from "FormalRV/Examples/Grover/Grover.prog"

/-- Compiler and parser inputs are materialized separately: their local record names
differ, so equality is checked only after the actual record allocator resolves them. -/
private def sourceInput : Option QParamPPMAST := do
  let env ← compileEnv sourceGadgets
  let p ← compilePPM source
  let (q, _) ← inlineCallsScoped env 1024 (railNorm p)
  pure (railNorm q)

private def targetInput : Option QParamPPMAST := do
  let (q, _) ← inlineCallsScoped body.file.gadgets 1024 (railNorm body.file.prog)
  pure (railNorm q)

open Lean Lean.Elab Lean.Elab.Command

-- This command supplies syntax, never a proof. Each generated value is independently
-- tied to its actual compiler/parser computation by the kernel-checked pins below.
elab "materialize_grover_scoped_inputs" : command => do
  for (n, value) in [("sourceInputSyntax", sourceInput), ("targetInputSyntax", targetInput)] do
    let some p := value | throwError "Grover scoped input is absent"
    let name := (← getCurrNamespace) ++ Name.mkSimple n
    liftTermElabM do
      Lean.addAndCompile (.defnDecl {
        name := name, levelParams := [], type := mkConst ``QParamPPMAST,
        value := toExpr p, hints := .abbrev, safety := .safe })
      Lean.enableRealizationsForConst name

materialize_grover_scoped_inputs

private theorem source_input_pin : sourceInput = some sourceInputSyntax := by decide +kernel
private theorem target_input_pin : targetInput = some targetInputSyntax := by decide +kernel

private theorem allocated_inputs_pin :
    ToCirc.toCircFresh (.var "__AB") (.var "__MB") (.var "__M") sourceInputSyntax =
      ToCirc.toCircFresh (.var "__AB") (.var "__MB") (.var "__M") targetInputSyntax := by
  decide +kernel

private theorem source_input_execution :
    compiledExecutable sourceGadgets 1024 (.var "__AB") (.var "__MB") (.var "__M") source =
      sourceInput.bind (ToCirc.toCircFresh (.var "__AB") (.var "__MB") (.var "__M")) := by
  simp only [compiledExecutable, executable, sourceInput, Option.bind_eq_bind,
    Option.pure_def, Option.bind_assoc, Option.bind_some]

private theorem target_input_execution :
    executable body.file.gadgets 1024 (.var "__AB") (.var "__MB") (.var "__M") body.file.prog =
      targetInput.bind (ToCirc.toCircFresh (.var "__AB") (.var "__MB") (.var "__M")) := by
  simp only [executable, targetInput, Option.bind_eq_bind,
    Option.pure_def, Option.bind_assoc, Option.bind_some]

theorem executable_pin :
    compiledExecutable sourceGadgets 1024 (.var "__AB") (.var "__MB") (.var "__M") source =
      executable body.file.gadgets 1024 (.var "__AB") (.var "__MB") (.var "__M") body.file.prog :=
  by
    rw [source_input_execution, target_input_execution, source_input_pin, target_input_pin]
    exact allocated_inputs_pin

theorem executable_is_present :
    (executable body.file.gadgets 1024 (.var "__AB") (.var "__MB") (.var "__M")
      body.file.prog).isSome = true := by
  rw [target_input_execution, target_input_pin]
  change (ToCirc.toCircFresh (.var "__AB") (.var "__MB") (.var "__M") targetInputSyntax).isSome = true
  decide +kernel

#verify_clean executable_pin
#verify_clean executable_is_present

end FormalRV.Examples.Grover.ScopedCompilation
