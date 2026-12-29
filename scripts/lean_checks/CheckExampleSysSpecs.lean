/-
Read the declarations of the example system programs with the library's own readers.

Goes through every `.sysprog` program under `FormalRV/Examples`. A program that declares a machine
and a numeric budget must read in full: the machine capacities, the resource specification of the
program, one for each gadget and, if the program requests magic states, that of the factory. The
first declaration that cannot be read ends the run with an error.

These readers do not cover four kinds of program. The run lists them by name and counts them:
fragments without a machine block, programs without a program budget, programs with `params` whose
budget is an expression in the parameters, and programs that use `resource_interface`. A run that
reads fewer than `minimumRead` programs in full fails, so that a reader that stops accepting the
usual form is not mistaken for a new kind of program.

A `#guard` checks that the printed machine `surface_d3` reads back unchanged. The script does not
read the instructions in the gadget bodies, and it does not check that a program meets its
resource specification.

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

/-- The number of programs that must read in full. -/
def minimumRead : Nat := 450

/-- Why these readers do not cover a program; `none` if the program must read in full. -/
def notCovered (source : String) : Option String :=
  let lines := source.splitOn "\n"
  let budget := match parseNamedResourceSpecs source with
    | .ok fields => (readBudget fields).isSome
    | .error _ => false
  if !lines.any (·.trimAscii.toString.startsWith "machine") then some "no machine block"
  else if (source.splitOn "resource_interface").length > 1 then some "resource_interface"
  else if budget then none
  else if lines.any (·.startsWith "params") then some "symbolic budget"
  else if (parseNamedResourceSpecs source).toOption.isSome then some "no program budget"
  else none

/-- Read every declaration of a program and return the number of its gadgets. -/
def checkListing (path : System.FilePath) (source : String) : IO Nat := do
  let fail {α : Type} (message : String) : IO α := throw <| IO.userError s!"{path}: {message}"
  let fields ← match parseNamedResourceSpecs source with
    | .ok values => pure values
    | .error error => fail error
  let machine ← match parseMachineUnits source with
    | .ok values => pure values
    | .error error => fail error
  unless (MachineContract.supplyOf machine).toOption.isSome do
    fail "missing machine capacities"
  unless (readBudget fields).isSome do
    fail "missing program specification"
  -- A listing that requests no magic state has no factory to specify.
  unless (readFactory fields 0).isSome || (source.splitOn "request_magic").length == 1 do
    fail "missing factory specification"
  let mut count := 0
  for line in source.splitOn "\n" do
    if line.startsWith "gadget " then
      match parseGadgetHeader line with
      | none => fail "unreadable gadget header"
      | some (name, _, _, _) =>
          unless (readBudget fields (name ++ "_")).isSome do
            fail s!"missing gadget specification for {name}"
          count := count + 1
  return count

/-- The `.sysprog` programs below a directory. -/
partial def listings (directory : System.FilePath) : IO (Array System.FilePath) := do
  let mut found := #[]
  for entry in ← directory.readDir do
    if entry.path.extension == some "sysprog" then found := found.push entry.path
    else if ← entry.path.isDir then found := found ++ (← listings entry.path)
  return found

def main : IO Unit := do
  let mut read := 0
  let mut gadgets := 0
  let mut others : Array (String × System.FilePath) := #[]
  for path in ← listings "FormalRV/Examples" do
    let source ← FormalRV.ProgramSource.readText path
    match notCovered source with
    | some reason => others := others.push (reason, path)
    | none =>
        gadgets := gadgets + (← checkListing path source)
        read := read + 1
  for reason in ["no machine block", "no program budget", "symbolic budget",
      "resource_interface"] do
    let paths := others.filter (·.1 == reason)
    IO.println s!"not covered, {reason}: {paths.size}"
    for (_, path) in paths do IO.println s!"  {path}"
  if read < minimumRead then
    throw <| IO.userError s!"only {read} programs read in full, expected at least {minimumRead}"
  IO.println s!"{read} programs read in full with {gadgets} gadget specifications; \
    {others.size} not covered"
