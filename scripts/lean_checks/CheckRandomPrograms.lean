import FormalRV.QParamSpec.Parser
import FormalRV.QParamPPM.File
import FormalRV.Descent.Passes.Printed

/-!
# Random programs, read and compiled in Lean as the compiler does

`fuzz.exe --write DIR` writes random programs with the `.qppm` that the compiler makes of each. For
every pair this check asks that Lean's readers take both files, and that the rules in Lean
(`compileK`) give the same `.qppm`: then a theorem about the rules is about the compiled file.

Four constructs have no rule in `compileK`, and the units that use them are counted and not
compared: a call under `ctrl` and a placement that is no shift, for which the compiler makes a copy
of the gadget (`!ctl!g`, `!at0!g`), a gate with many controls, for which it adds a wire to the
program, and a loop variable that hides another name, which it renames (`__v`). One construct has
no `Circ`: the inverse of a gadget with an `Rz`.

Run: lake build nexpr_canon
     dune exec --root compiler test/fuzz/fuzz.exe -- --count 300 --write DIR
     lake env lean --run scripts/lean_checks/CheckRandomPrograms.lean DIR
-/

open FormalRV.QParam.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpec.ProgParser (Err checkFile resolveRecArgs)
open FormalRV.QParamSpecPPM.DJTransport (railNorm)

/-- What the check finds about one unit, or about a file that is not read. -/
inductive Verdict
  | same
  | noCirc
  | noRule
  | fault (what : String)
  deriving BEq

/-- Is this the name of a copy that the compiler made of a gadget? -/
def isCopy (name : String) : Bool := ["!at", "!ctl!"].any fun mark => (name.splitOn mark).length > 1

/-- Does the compiled program use a name that only the compiler gives? -/
def usesNewName : QParamPPMAST → Bool
  | .call name _ _ => isCopy name
  | .app a b | .ite _ a b => usesNewName a || usesNewName b
  | .cond _ b | .condNot _ b | .embed _ b => usesNewName b
  | .forRange v _ _ b | .forRangeH v _ _ b | .forRangeDown v _ b =>
      v.startsWith "__" || usesNewName b
  | _ => false

/-- A program without the conditions and loops that hold no statement: no file can show them. -/
def withoutEmpty : QParamPPMAST → QParamPPMAST
  | .app a b => .app (withoutEmpty a) (withoutEmpty b)
  | .ite c a b => keep (withoutEmpty a == .nop && withoutEmpty b == .nop)
      (.ite c (withoutEmpty a) (withoutEmpty b))
  | .cond c b => keep (withoutEmpty b == .nop) (.cond c (withoutEmpty b))
  | .condNot c b => keep (withoutEmpty b == .nop) (.condNot c (withoutEmpty b))
  | .forRange v lo hi b => keep (withoutEmpty b == .nop) (.forRange v lo hi (withoutEmpty b))
  | .forRangeH v lo hi b => keep (withoutEmpty b == .nop) (.forRangeH v lo hi (withoutEmpty b))
  | .forRangeDown v hi b => keep (withoutEmpty b == .nop) (.forRangeDown v hi (withoutEmpty b))
  | other => other
where
  keep (empty : Bool) (p : QParamPPMAST) : QParamPPMAST := if empty then .nop else p

/-- Compare one unit with what the rules give for its source. -/
def compareUnit (name : String) (source : Circ) (target : QParamPPMAST) : Verdict :=
  match compileK source with
  | none => .noRule
  | some T =>
    if railNorm (withoutEmpty (printed T)) == target then .same
    else if usesNewName target then .noRule
    else .fault s!"`{name}`: the rules in Lean give another .qppm"

/-- Did the compiler add wires to the program?  Then every record has another number, because the
records are numbered from the last wire on. -/
def takesMoreWires (source target : GExpr) : Bool :=
  GExpr.canonOrSelf source != GExpr.canonOrSelf target

/-- Compare the main program and every gadget, the inverses included. -/
def compareFiles (source target : String) : List Verdict :=
  match FormalRV.QParamSpec.ProgParser.parseFile source, Parser.parseFile target with
  | .error e, _ => [.fault s!"Lean refuses the .prog: {e}"]
  | _, .error e => [.fault s!"Lean refuses the .qppm: {e}"]
  | .ok f, .ok g =>
    let f := resolveRecArgs f
    match checkFile f with
    | .error (.irreversible ..) => [.noCirc]
    | .error e => [.fault s!"Lean refuses the .prog: {e.pretty}"]
    | .ok () =>
      let bodyOf (name : String) : Option Circ :=
        let body (n : String) := (f.env.find? (·.name == n)).map (·.body)
        if isRev name then (body (dropRev name)).map Circ.reverse else body name
      let program :=
        if takesMoreWires f.qubits g.qubits then .noRule else compareUnit "program" f.prog g.prog
      program :: g.gadgets.map fun gadget =>
        match bodyOf gadget.name with
        | some source => compareUnit gadget.name source gadget.body
        | none =>
          if isCopy gadget.name then .noRule
          else .fault s!"no gadget of the .prog is `{gadget.name}`"

def main (folders : List String) : IO UInt32 := do
  let mut seen : List Verdict := []
  for folder in folders do
    for entry in ← System.FilePath.readDir folder do
      if entry.path.extension == some "prog" then
        let verdicts := compareFiles (← IO.FS.readFile entry.path)
          (← IO.FS.readFile (entry.path.withExtension "qppm"))
        for v in verdicts do
          if let .fault what := v then IO.println s!"{entry.fileName}: {what}"
        seen := verdicts ++ seen
  let faults := seen.length - seen.count .same - seen.count .noRule - seen.count .noCirc
  IO.println s!"{seen.count .same} units the same, {seen.count .noRule} without a rule in Lean, \
    {seen.count .noCirc} programs without a `Circ`, {faults} faults"
  return if faults == 0 && seen.count .same > 0 then 0 else 1
