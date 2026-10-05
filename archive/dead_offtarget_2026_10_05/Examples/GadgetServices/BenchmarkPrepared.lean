import FormalRV.Examples.GadgetServices.PreparedBatch

/-! Runtime audit only: timings are not premises of any resource theorem. -/
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.Examples.GadgetServices

def timed (name : String) (count : Nat)
    (build : Materialize.Bindings → List String → Nat → (program : SysProg) →
      Option (SourceServices.Block QuantifiedNested.timing QuantifiedNested.program.gadgets
        QuantifiedNested.program.witness QuantifiedNested.specFields
        (VerifiedResources.factoryDemand []) [] [] 0 program)) : IO Unit := do
  let start ← IO.monoMsNow
  let result := build [] [] 0 (.call "batch" [.lit count, .lit 7, .lit 11] ⟨.lit 13, .ns⟩)
  let shape := result.map (fun block ↦
    (block.groups.length, (block.groups.flatMap GadgetServices.CertifiedGroup.ops).length,
      (block.actions.map (fun action ↦ match action with
        | .primitive _ => 0
        | .call summary => summary.privateKeys.length)).sum))
  if shape != some (1, 3 * count, count) then
    throw (IO.userError s!"Incorrect assembled trace/interface: {shape}")
  let finish ← IO.monoMsNow
  IO.println s!"{name},{count},{finish - start},{shape}"

def main : IO Unit := do
  IO.println "assembler,trips,elapsed_ms,(groups,physical_ops,private_keys)"
  for count in [10, 50, 100] do
    timed "reconstructed" count (fun _ _ _ ↦ ResolvedBatch.build [] [] 0)
    timed "prepared" count (fun _ _ _ ↦ PreparedBatch.build [] [] 0)
  for count in [1000, 5000, 10000, 40000] do
    timed "prepared" count (fun _ _ _ ↦ PreparedBatch.build [] [] 0)
