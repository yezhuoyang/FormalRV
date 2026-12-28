/-
Check that the theorems of the library rest on the three standard axioms.

Loads the given modules (default `FormalRV.Targets.All`) and follows every constant declared in the
`FormalRV` modules among their imports down to the axioms. It prints the number of theorems and
declarations. For each axiom other than `propext`, `Classical.choice` and `Quot.sound` it also
prints up to 20 declarations that name it directly, and it then exits with 1. `sorryAx` and the
axioms of `native_decide` are such axioms.

It reads compiled modules, so the modules must be built first. A module that the given ones do not
import is not checked.

Run: lake env lean --run scripts/lean_checks/CheckAxioms.lean [MODULE…]
-/
import Lean

open Lean

/-- The axioms that a declaration may use. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The constants that `info` names in its type and value, and the constructors of an inductive
type. -/
def namedConstants (info : ConstantInfo) : Array Name :=
  let ofValue := match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstants
    | none => #[]
  let ofKind := match info with
    | .inductInfo i => i.ctors.toArray
    | _ => #[]
  info.type.getUsedConstants ++ ofValue ++ ofKind

/-- The axioms that `roots` reach, each with the declarations that name it directly. -/
partial def reachedAxioms (env : Environment) (roots : Array Name) : Std.HashMap Name (Array Name) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut found : Std.HashMap Name (Array Name) := {}
  let mut work := roots
  while h : 0 < work.size do
    let name := work[work.size - 1]
    work := work.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | continue
    for next in namedConstants info do
      if let some (.axiomInfo _) := env.find? next then
        found := found.insert next ((found.getD next #[]).push name)
      unless seen.contains next do work := work.push next
  return found

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let modules := if args.isEmpty then [`FormalRV.Targets.All] else args.map String.toName
  let env ← importModules (modules.map ({ module := · })).toArray {}
  let mut roots := #[]
  let mut theorems := 0
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    if name.getRoot == `FormalRV then
      roots := roots ++ data.constNames
      theorems := theorems + data.constants.foldl (fun n c ↦ if c matches .thmInfo _ then n + 1 else n) 0
  let mut bad := false
  for (ax, users) in reachedAxioms env roots do
    unless standardAxioms.contains ax do
      bad := true
      IO.println s!"axiom {ax}, used by {(users.toList.take 20).map toString}"
  IO.println s!"{theorems} theorems, {roots.size} declarations: {if bad then "FAIL" else "standard axioms only"}"
  return if bad then 1 else 0
