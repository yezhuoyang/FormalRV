/-
Find duplicate statements in the built library.

Groups the `FormalRV` theorems by statement and the definitions by type and value, both up to
alpha-equivalence. Each declaration in a group of two or more gives one line of the output file
(default `dups.tsv`), with the columns `group`, `kind`, `name` and `module` separated by tabs.
`scripts/check_duplication.py` compares names and source text; this program also finds copies under
different names.

It needs a full build. The generated modules under `Examples/CompilerExport` and `Shor/Witness` are
in the output, so filter them out when you read it. Statements that are equal only after unfolding
or reordering are not found.

Run: lake env lean --run scripts/lean_checks/DuplicateStatements.lean OUT.tsv
-/
import Lean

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
    -- Split the hash bucket into classes of alpha-equivalent statements and values.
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
