import FormalRV.Examples.CompilerExport.GeneratedCallContinuation

/-! A controlled variant of the parsed refresh gadget adds an outcome-guarded T delivery.
Both outcomes reserve the extra slot; only the taken branch replaces the active port. -/
namespace FormalRV.CompilerExportTests.GeneratedGuardedCallReturn

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (idxVar)
open GeneratedCallEntry (cfg offset compiledPrefix args)
open GeneratedCallContinuation (initial)
open CallReturnCorrect (env context before)
open CallReturnFixture (source target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def gadgets : PPMGadgetEnv := source.gadgets.map fun g ↦
  if g.name = "refresh" then
    { g with body := (.app g.body
        (.cond ⟨.var "r", .c⟩ (.prepMagic .tState (.var "a")))) }
  else g

def candidate := CallBodyStateReturn.generate cfg offset 0 2 0 (env 0) initial.core
  gadgets target.mergedDecls "refresh" args

theorem accepted : candidate.isSome = true := by decide +kernel

#verify_clean accepted

def call := candidate.get accepted

def returned := CallBodyStateReturn.returned call.result initial.records

theorem reserves_guarded_slot :
    ScopedSparseReplay.boundary (env 0) offset returned.core = 5 := by decide +kernel

#verify_clean reserves_guarded_slot

theorem unconditional_port_resolved :
    (ScopedPortRelocation.resolve (.add (.var "i") (.lit 1))
      (GeneratedCallContinuation.returned 0).core.position.bindings.ports).isOk = true := by
  decide +kernel

#verify_clean unconditional_port_resolved

theorem ambiguous_port_refused :
    (ScopedPortRelocation.resolve (.add (.var "i") (.lit 1))
      returned.core.position.bindings.ports).isOk = false :=
  by decide +kernel

#verify_clean ambiguous_port_refused

def replay := SparseReplay.certifyAll cfg.code target.mergedDecls [before 0]
  (SourceExecution.expand gadgets 1 (context 0) (.call "refresh" args (.gen (.var idxVar))))
  (call.result.compiled.body.tree call.result.compiled.environment)

theorem both_outcomes : (replay.map fun certificate ↦ certificate.after.map fun c ↦
    c.addressing.ancilla 1) =
      some [some ("LogicalAncilla", 4, 0), some ("LogicalAncilla", 3, 0)] := by
  decide +kernel

#verify_clean both_outcomes

end FormalRV.CompilerExportTests.GeneratedGuardedCallReturn
