import FormalRV.Audit.Semantic.Shared.Composition.Hoare
import FormalRV.QParamSpec.Hoare.SourceRows
import Lean

/-!
Specification theorem census over the BUILT `Audit.Hoare` environment.

For every theorem declared in an `FormalRV.Audit.*` module this emits one JSON line with:
  * `rows`: the `SpecBlock` constants that occur in its STATEMENT, each with the unit string
    read off the constant's reflected value and the Hoare/legacy heads (`SemanticAt`, `BlockAt`,
    `Block`, `PreparedAt`, `specTriple`, `specOutcomesOf`) that are applied to that constant;
  * `calls`: the unit names of every `Circ.call "unit"` literal in the statement, and whether
    `elabAt` occurs (a search hint; actual source binding requires proof review);
  * `heads`: which rule heads (`Triple`, `InvariantTriple`, `CellStep`) occur in the statement;
  * `resultHeads` and `premiseHeads`: distinguish conclusions from supplied assumptions.
This reports theorem statements; it does not certify complete specification correctness.

Run: lake env lean -M8000 scripts/surveys/SurveyImplementationCensus.lean
(the `#eval` below runs against the environment loaded for this file and streams JSON lines
to tmp/impl-census.jsonl; progress goes to stderr).
-/

open Lean

namespace Census

def specBlock : Name := ``FormalRV.QParamSpec.QParamSpec.SpecBlock

def rowHeads : List Name :=
  [``FormalRV.QParamSpec.Hoare.SemanticAt, ``FormalRV.QParamSpec.Hoare.BlockAt,
   ``FormalRV.QParamSpec.Hoare.Block, ``FormalRV.QParamSpec.Hoare.PreparedAt,
   ``FormalRV.QParamSpec.QParamSpec.Meaning.specTriple,
   ``FormalRV.QParamSpec.QParamSpec.Meaning.specOutcomesOf,
   ``FormalRV.QParamSpec.Hoare.SourceRowAt, ``FormalRV.QParamSpec.Hoare.SourceRow,
   ``FormalRV.QParamSpec.Hoare.SourcePreparedAt, ``FormalRV.QParamSpec.Hoare.SourceSemanticAt,
   ``FormalRV.QParamSpec.Hoare.sourceStateColumn]

def ruleHeads : List Name :=
  [``FormalRV.QParamSpec.Hoare.Triple, ``FormalRV.QParamSpec.Hoare.InvariantTriple,
   ``FormalRV.QParamSpec.CallFrame.CellStep]

def isAudit (env : Environment) (n : Name) : Bool :=
  match env.getModuleFor? n with
  | some m => m.toString.startsWith "FormalRV.Audit."
  | none => false

def strLit? (e : Expr) : Option String :=
  match e with
  | Expr.lit (Literal.strVal s) => some s
  | _ => none

/-- the unit string of a `SpecBlock` constant, following aliases -/
partial def unitOf (env : Environment) (e : Expr) (fuel : Nat := 8) : Option String :=
  if fuel = 0 then none else
  match e.getAppFn with
  | .const c _ =>
    if c == ``FormalRV.QParamSpec.QParamSpec.SpecBlock.mk then
      (e.getAppArgs[0]?).bind strLit?
    else
      match env.find? c with
      | some ci => ci.value?.bind fun v => unitOf env v (fuel - 1)
      | none => none
  | _ => none

/-- Unknown conditions are never treated as absent by the census. -/
partial def conditionOf (env : Environment) (e : Expr) (fuel : Nat := 16) : String :=
  if fuel = 0 then "unknown" else
  match e.getAppFn with
  | .const c _ =>
    if c == ``FormalRV.QParamSpec.QParamSpec.SpecBlock.mk then
      match e.getAppArgs[8]? with
      | some g =>
          if g.isAppOf ``Option.some then "present"
          else if g.isAppOf ``Option.none then "absent" else "unknown"
      | none => "unknown"
    else
      match env.find? c with
      | some ci => match ci.value? with
        | some v => conditionOf env v (fuel - 1)
        | none => "unknown"
      | none => "unknown"
  | _ => "unknown"

/-- Source-owned judgments read every authored condition; legacy heads do not. -/
def conditionHeads : List Name :=
  [``FormalRV.QParamSpec.Hoare.SourceRowAt, ``FormalRV.QParamSpec.Hoare.SourceRow,
   ``FormalRV.QParamSpec.Hoare.SourcePreparedAt, ``FormalRV.QParamSpec.Hoare.SourceSemanticAt,
   ``FormalRV.QParamSpec.Hoare.sourceStateColumn]

/-- `SpecBlock` constants (no parameters) with their unit strings -/
def rowConstants (env : Environment) : Array (Name × String) := Id.run do
  let mut out := #[]
  for (n, ci) in env.constants.toList do
    if ci.type.isConstOf specBlock then
      if let some u := unitOf env (mkConst n) then
        out := out.push (n, u)
  return out

/-- string literals that are the name argument of a `Circ.call` -/
partial def callNames (e : Expr) (acc : List String := []) : List String :=
  let acc :=
    if e.isAppOf ``FormalRV.Shor.Program.GateLang.Circ.call then
      match (e.getAppArgs[0]?).bind strLit? with
      | some s => s :: acc
      | none => acc
    else acc
  match e with
  | .app f a => callNames a (callNames f acc)
  | .lam _ t b _ => callNames b (callNames t acc)
  | .forallE _ t b _ => callNames b (callNames t acc)
  | .letE _ t v b _ => callNames b (callNames v (callNames t acc))
  | .mdata _ b => callNames b acc
  | .proj _ _ b => callNames b acc
  | _ => acc

/-- which of `rowHeads` are applied with `row` as first explicit argument somewhere in `e` -/
def headsAt (e : Expr) (row : Name) : List Name :=
  rowHeads.filter fun h =>
    (e.find? fun s => s.isAppOf h &&
      ((s.getAppArgs[0]?).map (·.isConstOf row) |>.getD false)).isSome

/-- Count asserted conclusions separately from hypotheses and mere predicate arguments. -/
partial def resultHas (e : Expr) (head row : Name) : Bool :=
  if e.isAppOf head && ((e.getAppArgs[0]?).map (·.isConstOf row) |>.getD false) then true
  else match e with
  | .forallE _ _ b _ => resultHas b head row
  | .lam _ _ b _ => resultHas b head row
  | .letE _ _ v b _ => resultHas (b.instantiate1 v) head row
  | .mdata _ b => resultHas b head row
  | .app _ _ =>
      if e.isAppOf ``And || e.isAppOf ``Exists then
        e.getAppArgs.any (fun a => resultHas a head row)
      else if e.isAppOf ``FormalRV.QParamSpec.QParamSpec.underBinders then
        (e.getAppArgs.back?).any (fun a => resultHas a head row)
      else false
  | _ => false

def resultHeadsAt (e : Expr) (row : Name) : List Name :=
  rowHeads.filter fun head => resultHas e head row

/-- Hypothesis occurrences remain visible and never become implementation conclusions. -/
partial def premiseHas (e : Expr) (head row : Name) : Bool :=
  match e with
  | .forallE _ t b _ => (headsAt t row).contains head || premiseHas b head row
  | .lam _ _ b _ => premiseHas b head row
  | .letE _ _ v b _ => premiseHas (b.instantiate1 v) head row
  | .app f a => premiseHas f head row || premiseHas a head row
  | .mdata _ b => premiseHas b head row
  | _ => false

def premiseHeadsAt (e : Expr) (row : Name) : List Name :=
  rowHeads.filter fun head => premiseHas e head row

def escape (s : String) : String :=
  s.foldl (fun acc c =>
    acc ++ (if c == '"' then "\\\"" else if c == '\\' then "\\\\" else c.toString)) ""

def q (s : String) : String := "\"" ++ escape s ++ "\""

def jsonStrList (l : List String) : String := "[" ++ ", ".intercalate (l.map q) ++ "]"

def run : CoreM Unit := do
  let env ← getEnv
  let output ← IO.getEnv "HOARE_CENSUS_OUTPUT"
  let h ← IO.FS.Handle.mk (output.getD "tmp/impl-census.jsonl") IO.FS.Mode.write
  let rows := rowConstants env
  let rowNames := rows.map (·.1)
  let rowUnit : Std.HashMap Name String := rows.foldl (fun m (n, u) => m.insert n u) {}
  h.putStrLn ("{\"rows\": " ++ jsonStrList
    (rows.toList.map fun (n, u) => toString n ++ "=" ++ u) ++ "}")
  h.flush
  let mut count := 0
  for (n, ci) in env.constants.toList do
    unless isAudit env n do continue
    let isThm := match ci with
      | .thmInfo _ => true
      | _ => false
    unless isThm do continue
    let ty := ci.type
    let tyConsts := ty.getUsedConstants
    let rowsHere := rowNames.filter (fun r => tyConsts.contains r)
    let heads := ruleHeads.filter (fun h => tyConsts.contains h)
    let hasElab := tyConsts.contains ``FormalRV.QParam.elabAt
    let calls := (callNames ty).eraseDups
    count := count + 1
    if count % 500 == 0 then IO.eprintln s!"census: {count} theorems"
    let rowsJson := "[" ++ ", ".intercalate (rowsHere.toList.map fun r =>
      "{\"const\": " ++ q (toString r) ++ ", \"unit\": " ++ q (rowUnit.getD r "?")
        ++ ", \"condition\": " ++ q (conditionOf env (mkConst r))
        ++ ", \"heads\": " ++ jsonStrList ((headsAt ty r).map toString)
        ++ ", \"resultHeads\": " ++ jsonStrList ((resultHeadsAt ty r).map toString)
        ++ ", \"premiseHeads\": " ++ jsonStrList ((premiseHeadsAt ty r).map toString) ++ "}") ++ "]"
    let modName := (env.getModuleFor? n).map toString |>.getD "?"
    h.putStrLn ("{\"name\": " ++ q (toString n) ++ ", \"module\": " ++ q modName
      ++ ", \"rows\": " ++ rowsJson ++ ", \"heads\": " ++ jsonStrList (heads.map toString)
      ++ ", \"elabAt\": " ++ (if hasElab then "true" else "false")
      ++ ", \"calls\": " ++ jsonStrList calls ++ "}")
    if count % 200 == 0 then h.flush
  h.flush

end Census

#eval Census.run
