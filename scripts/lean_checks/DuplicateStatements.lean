import Lean

/-!
# Duplicate statements in the built environment

Groups the `FormalRV` theorems by elaborated statement, and the definitions by type and value, up to
alpha-equivalence, and writes one tab-separated line per declaration in a group of two or more:
`group  kind  name  module`. Unlike `scripts/check_duplication.py`, which compares names and source text,
this finds copies under different names. Generated modules (`Examples/CompilerExport`, `Shor/Witness`)
appear in the output and are filtered by the reader. Run after a full build:

    LEAN_NUM_THREADS=3 lake env lean --run scripts/lean_checks/DuplicateStatements.lean OUT.tsv
-/

open Lean

def modOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

def skip (c : Name) : Bool :=
  c.isInternal || c.isImplementationDetail ||
  (match c with
   | .str _ s => s.startsWith "eq_" || s == "eq_def" || s.startsWith "_" || s == "proof_1" ||
                 s.startsWith "match_" || s.startsWith "proof_" || s == "injEq" || s == "inj" ||
                 s == "sizeOf_spec"
   | _ => false)

unsafe def main (args : List String) : IO Unit := do
  let out := args.headD "dups.tsv"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `FormalRV }, { module := `FormalRV.Targets.All }] {} (loadExts := false)
  let mut groups : Std.HashMap UInt64 (Array (Name × String × Expr × Option Expr)) := {}
  for (c, ci) in env.constants.map₁.toList do
    if skip c then continue
    let some m := modOf env c | continue
    unless m.toString.startsWith "FormalRV." do continue
    match ci with
    | .thmInfo t =>
        let h := t.type.hash
        groups := groups.insert h ((groups.getD h #[]).push (c, "theorem", t.type, none))
    | .defnInfo d =>
        if isAuxRecursor env c || isNoConfusion env c then continue
        let h := mixHash d.type.hash d.value.hash
        groups := groups.insert h ((groups.getD h #[]).push (c, "def", d.type, some d.value))
    | _ => pure ()
  let h ← IO.FS.Handle.mk out .write
  let mut gid := 0
  let mut nGroups := 0
  let mut nDecls := 0
  for (_, cs) in groups.toList do
    if cs.size < 2 then continue
    -- split the hash bucket into classes of alpha-equivalent statements (and values)
    let mut classes : Array (Array (Name × String × Expr × Option Expr)) := #[]
    for x in cs do
      match classes.findIdx? (fun cl => let y := cl[0]!; y.2.1 == x.2.1 && y.2.2.1 == x.2.2.1 && y.2.2.2 == x.2.2.2) with
      | some i => classes := classes.modify i (·.push x)
      | none => classes := classes.push #[x]
    for cl in classes do
      if cl.size < 2 then continue
      gid := gid + 1
      nGroups := nGroups + 1
      for (c, k, _, _) in cl do
        nDecls := nDecls + 1
        h.putStrLn s!"{gid}\t{k}\t{c}\t{(modOf env c).getD .anonymous}"
  IO.println s!"{nGroups} groups, {nDecls} declarations"
