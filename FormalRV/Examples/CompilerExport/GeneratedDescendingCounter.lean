import FormalRV.Compile.RecordCompilerCounterExecution
import FormalRV.Examples.CompilerExport.GeneratedDescendingCaller

/-! The saved OCaml descending fixture drives the body compiler at the actual allocation
counter. Surface comparison is separate from the semantic receipt; the exporter and renderer
boundary is not silently promoted to exact raw-AST equality. -/
namespace FormalRV.CompilerExportTests.GeneratedDescendingCounter

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Prog)
open TranslationValidation (Environment)
open ScopedEffectReentry (cfg)
open ScopedEffectIterations (offset)
open DescendingReturnFixture (target)
open GeneratedDescendingCaller (body hi first)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

def scope : List SymbolicSelectorRange.Bound :=
  [⟨"i", .lit 0, hi⟩, ⟨"rv_d0", .lit 0, hi⟩]

def probe := RecursiveRecordCompiler.lower cfg scope offset 0 2 first.1.nextName
  (RecordContextLoopReentry.entry [] body first.1.after
    (ScopedLoopLowering.zeroPosition first.1.after.core)) [] target.mergedDecls body

theorem probe_accepted : probe.isSome = true := by decide +kernel

def proposed := ScopedLoopLowering.suggest "i" (.lit 0) hi (probe.get probe_accepted).1.after.core

theorem pitch_accepted : proposed.isSome = true := by decide +kernel

def positioned := ScopedLoopLowering.place "rv_d0" (.lit 0)
  (proposed.get pitch_accepted) first.1.after.core

def before := RecordContextLoopReentry.entry [] body first.1.after positioned

def candidate := RecursiveRecordCompiler.lower cfg scope offset 0 2 first.1.nextName before []
  target.mergedDecls body

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

def emittedLoop : Prog := match target.body with
  | .seq _ (.seq loop _) => loop
  | _ => .skip

def rendered (program : Prog) := (ArtifactSurface.program 0 program).filter
  (fun line ↦ line.toList.dropWhile ArtifactSurface.whitespace != ['s', 'k', 'i', 'p'])

theorem emitted_surface :
    rendered (DescendingCounterSyntax.program compiled.1.instructions "rv_d0" "i" hi) =
      rendered emittedLoop := by decide +kernel

noncomputable def decoding (env : Environment) (fuel : Nat) :=
  DescendingCounterSyntax.decoding compiled.2 env "rv_d0" "i" hi target.gadgets fuel

theorem counter_fresh : "rv_d0" ∉ body.scalarNames := by decide +kernel

#verify_clean probe_accepted
#verify_clean pitch_accepted
#verify_clean accepted
#verify_clean emitted_surface
#verify_clean decoding
#verify_clean counter_fresh

end FormalRV.CompilerExportTests.GeneratedDescendingCounter
