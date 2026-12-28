/-
Read the declarations of the example system programs with the library's own readers.

Goes through every `.sysprog` program under `FormalRV/Examples` and checks that the machine
capacities, the resource specification of the program, one for each gadget and, if the program
requests magic states, that of the factory can be read. It prints one line per file and fails on the first declaration it cannot read. A
`#guard` also checks that the printed machine `surface_d3` reads back unchanged.

It does not read the instructions in the gadget bodies, and it does not check that a program meets
its resource specification.

Run: lake env lean --run scripts/lean_checks/CheckExampleSysSpecs.lean
-/
import FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec
import FormalRV.QParamSpecSys.Tests.MachineUnitsTests
import FormalRV.QParamSpecSys.Tests.NamedResourceSpecTests
import FormalRV.QParamSpec.Core.ProgramSource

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
  unless (readBudget fields).isSome do
    throw <| IO.userError s!"{path}: missing program specification"
  -- A listing that requests no magic state has no factory to specify.
  unless (readFactory fields 0).isSome || (source.splitOn "request_magic").length == 1 do
    throw <| IO.userError s!"{path}: missing factory specification"
  let mut count := 0
  for line in source.splitOn "\n" do
    if line.startsWith "gadget " then
      match parseGadgetHeader line with
      | none => throw <| IO.userError s!"{path}: unreadable gadget header"
      | some (name, _, _, _) =>
          unless (readBudget fields (name ++ "_")).isSome do
            throw <| IO.userError s!"{path}: missing gadget specification for {name}"
          count := count + 1
  IO.println s!"{path}: program specification and {count} gadget specifications read"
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
