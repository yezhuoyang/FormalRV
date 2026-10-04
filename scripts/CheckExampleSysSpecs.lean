import FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec
import FormalRV.QParamSpecSys.Tests.MachineUnitsTests
import FormalRV.QParamSpecSys.Tests.NamedResourceSpecTests
import FormalRV.QParamSpec.Core.ProgramSource

/-! Executable declaration readback through the actual QParamSys/QParamSpecSys readers.
This checks headers and contract coverage, not full instruction bodies or resource admission. -/

open FormalRV.QParamSys.Parser FormalRV.QParamSpecSys
open FormalRV.QParamSpecSys.AuthoredResourceSpec

#guard (parseMachineUnits (renderMachine FormalRV.System.Machine.surface_d3)).toOption =
  some (machineSupply FormalRV.System.Machine.surface_d3 ++
    machineTunables FormalRV.System.Machine.surface_d3)

def checkListing (path : System.FilePath) : IO Nat := do
  let source ← FormalRV.ProgramSource.readText path
  let fields ← match parseNamedResourceSpecs source with
    | .ok values => pure values
    | .error error => throw <| IO.userError s!"{path}: {error}"
  let machine ← match parseMachineUnits source with
    | .ok values => pure values
    | .error error => throw <| IO.userError s!"{path}: {error}"
  unless (MachineContract.supplyOf machine).toOption.isSome do
    throw <| IO.userError s!"{path}: missing machine capacities"
  unless (readBudget fields).isSome && (readFactory fields 0).isSome do
    throw <| IO.userError s!"{path}: missing program or factory specification"
  let mut count := 0
  for line in source.splitOn "\n" do
    if line.startsWith "gadget " then
      match parseGadgetHeader line with
      | none => throw <| IO.userError s!"{path}: unreadable gadget header"
      | some (name, _, _, _) =>
          unless (readBudget fields (name ++ "_")).isSome do
            throw <| IO.userError s!"{path}: missing gadget specification for {name}"
          count := count + 1
  IO.println s!"{path}: program, factory and {count} gadget specifications read"
  return count

partial def checkDirectory (path : System.FilePath) : IO (Nat × Nat) := do
  let mut files := 0
  let mut gadgets := 0
  for entry in ← path.readDir do
    if entry.path.extension == some "sysprog" then
      gadgets := gadgets + (← checkListing entry.path)
      files := files + 1
    else if ← entry.path.isDir then
      let (nf, ng) ← checkDirectory entry.path
      files := files + nf
      gadgets := gadgets + ng
  return (files, gadgets)

def main : IO Unit := do
  let (files, gadgets) ← checkDirectory "FormalRV/Examples"
  if files == 0 then throw <| IO.userError "No system examples found"
  IO.println s!"QParamSys/QParamSpecSys readback: {files} files, {gadgets} gadget specifications"
