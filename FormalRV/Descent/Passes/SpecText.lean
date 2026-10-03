import FormalRV.QParamSpecPPM.TraceNormSurface
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.Descent.Passes.TraceNormSpec
import FormalRV.QParamSpecPPM.KernelSyntax
import FormalRV.Verifier.ProofGate

/-!
# The spec rows of an artifact are the spec rows of its source (P8)

`Progc.assemble` (`compiler/lib/progc.ml`) writes one `spec <unit>:` block per gadget of the
artifact, in gadget order, then `spec program:`.  Each block is the source's block of the same
name (the program's is the source's `spec <program name>:`, else `spec program:`) with

* the source's `resource` column removed, and the artifact's own `resource` line added;
* `  within ||Tr_anc(.)||_1 <= W` appended to the one `ensures` clause, when the unit requests
  synthesis (`W = E`) or is a paper program (`W = E + (L)`, `L` the logical-error term);
* under such a bound, every `Pr[ P ] ≥ q` conjunct of `outcomes` relaxed to
  `Pr[ P ] ≥ q - E - (L)` (`≤ q` to `≤ q + E + (L)`), `q` bracketed unless it is one number,
  fraction or name (`widen_outcomes`); `=` and `≠` conjuncts are refused.

A unit with no source block gets a block with no clause.

This module checks that relation twice.

* **On the parsed rows** (`transportAll`, the terms the semantic theorems consume).  Both files
  are read with `QParamParser.parseSpecBlock`; the artifact's suffix is cut by
  `TraceNormSurface.cut`.  `spec_transport_def` declares the parsed rows of both files and an
  alignment `plan` as constants, and the paper's `specs_are_the_transport` is an equation between
  them checked by the kernel (`qppm_kernel_rfl`).  The trust boundary is that of
  `qppm_tracenorm_def`: the parsers and the `ToExpr` reflection.
* **On the text** (`checkText`), clause by clause after joining continuation lines and squeezing
  blanks.  It is stricter (it sees spelling the parser normalises) and it is an elaboration-time
  check: `#spec_text_transport` fails the build on a mismatch.  The kernel does not evaluate it.

Program text is read through `SourceLoad.loadProg` (source, `use` followed) and
`ProgramSource.readText` (artifact), so a stage folder is read as its joined text.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Lean Elab
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Parser
open FormalRV.QParamSpecPPM

namespace FormalRV.Descent.Passes.SpecText

/-! ## The parsed rows and their transport -/

/-- The clauses of a spec row, without its `resource` column and declared width. -/
structure Row where
  unit : String
  binders : List (String × Option SExpr)
  requires : SProp'
  assumes : Option Assertion
  ensures : Option Assertion
  given : Option (Band × SExpr)
  outcomes : Outcomes
  /-- The `within ||Tr_anc(.)||_1 <= W` bound of the `ensures` clause. -/
  bound : Option SExpr
  deriving Inhabited, Lean.ToExpr

def Row.ofBlock (b : SpecBlock) (bound : Option SExpr) : Row :=
  ⟨b.unit, b.binders, b.requires, b.assumes, b.ensures, b.given, b.outcomes, bound⟩

/-- Where an artifact row comes from. -/
inductive Slot where
  /-- The source row at this index, under its own name. -/
  | gadget (i : Nat)
  /-- The source row at this index, as the artifact's `spec program:`. -/
  | program (i : Nat)
  /-- No source row: the artifact's block has no clause. -/
  | bare (unit : String)
  deriving Inhabited, Repr, Lean.ToExpr

/-- One artifact row: its origin and the synthesis budget `E` it is transported with. -/
structure Step where
  slot : Slot
  budget : Option SExpr
  deriving Inhabited, Lean.ToExpr

def oneSidedOp : CmpOp → Bool
  | .ge | .gt | .le | .lt => true
  | .eq | .ne => false

/-- Every bound is one-sided: the emitter refuses to relax `=` and `≠`. -/
def oneSided : Outcomes → Bool
  | .none => true
  | .prCmp _ _ op _ => oneSidedOp op
  | .prPred _ op _ => oneSidedOp op
  | .and l r => oneSided l && oneSided r

/-- `widen`, refused on a two-sided bound. -/
def relax (E : SExpr) (o : Outcomes) : Option Outcomes :=
  if oneSided o then some (widen E o) else none

/-- ★ **P8 on one row.**  The source row must be exact.  With no budget and no logical-error term the
row is unchanged.  With a budget `E` the row states `within E` and its outcomes relaxed by `E`;
with a logical-error term `L` as well, `within E + L` and outcomes relaxed by `E`, then by `L`. -/
def transportRow (r : Row) (unit : String) (E L : Option SExpr) : Option Row :=
  match r.bound, r.ensures.bind (·.err) with
  | none, none =>
    match E, L with
    | none, none => some { r with unit := unit }
    | some e, none =>
        (relax e r.outcomes).map fun o ↦ { r with unit := unit, outcomes := o, bound := some e }
    | some e, some l =>
        (relax e r.outcomes).bind fun o ↦ (relax l o).map fun o' ↦
          { r with unit := unit, outcomes := o', bound := some (.add e l) }
    | none, some _ => none
  | _, _ => none

/-- The artifact block a step produces: its unit and its row, `none` for a block with no clause.
Only the program's row carries the logical-error term. -/
def transportStep (L : Option SExpr) (src : List Row) (s : Step) : Option (String × Option Row) :=
  match s.slot with
  | .gadget i => (src[i]?).bind fun r ↦ (transportRow r r.unit s.budget none).map fun r' ↦
      (r.unit, some r')
  | .program i => (src[i]?).bind fun r ↦ (transportRow r "program" s.budget L).map fun r' ↦
      ("program", some r')
  | .bare u => match s.budget with
      | none => some (u, none)
      | some _ => none

/-- ★ **P8 on a file**: the artifact's spec blocks, in order. -/
def transportAll (L : Option SExpr) (src : List Row) :
    List Step → Option (List (String × Option Row))
  | [] => some []
  | s :: rest => (transportStep L src s).bind fun a ↦ (transportAll L src rest).map (a :: ·)

def Slot.source? : Slot → Option Nat
  | .gadget i | .program i => some i
  | .bare _ => none

/-- Every one of `n` source rows is the origin of exactly one artifact row. -/
def usedOnce (plan : List Step) (n : Nat) : Bool :=
  (List.range n).all fun i ↦ (plan.filterMap (·.slot.source?)).count i == 1

/-- At most the last step is the program's. -/
def programLast : List Step → Bool
  | [] => true
  | [_] => true
  | s :: rest => (match s.slot with | .program _ => false | _ => true) && programLast rest

/-! ## Reading the two files -/

/-- An artifact block's row.  `none` when the block has no clause.  An operator-norm bound is
refused: its outcome transport (`within probability`) is not the rule checked here. -/
def artRow (pc : PCtx) (unit : String) (lines : List String) : Except String (Option Row) := do
  let (rest, bound) ← TraceNormSurface.cut pc lines
  let (sem, opBounds) := SpecParse.semanticLines rest
  unless opBounds.isEmpty do
    throw s!"spec `{unit}`: a `within ||.||` bound; only the trace-norm transport is checked"
  if sem.isEmpty then
    if bound.isSome then throw s!"spec `{unit}`: a bound with no clause"
    return none
  let b ← parseSpecBlock pc unit sem
  return some (Row.ofBlock b bound)

/-- The spec blocks of an artifact, parsed, in file order. -/
def artRows (text : String) : Except String (List (String × Option Row)) := do
  let f ← FormalRV.QParamPPM.Parser.parseFile text
  let pc ← SpecParse.pctxOf f
  f.specs.mapM fun (u, lines) ↦ do return (u, ← artRow pc u lines)

/-- The spec blocks of a source, parsed, in file order. -/
def srcRows (text : String) : Except String (List Row) := do
  let f ← parseSpecFile text
  return f.specs.map (Row.ofBlock · none)

def lineHeadName (kw l : String) : Option String :=
  if l.startsWith (kw ++ " ") then
    some (String.ofList ((l.toList.drop (kw.length + 1)).takeWhile
      fun c ↦ c != '(' && c != '[' && c != ':' && c != ' '))
  else none

/-- The gadget names a text declares, in order. -/
def gadgetNames (text : String) : List String :=
  (text.splitOn "\n").filterMap (lineHeadName "gadget")

/-- The name of the first program, if it has one (`program NAME[…]:`). -/
def programName (text : String) : Option String :=
  ((text.splitOn "\n").filterMap (lineHeadName "program")).head?

/-- The source block the artifact's `spec program:` inherits: the program's own name if a block
has it, else `program` (`Progc.assemble`, `prog_inh`). -/
def programKey (text : String) (specNames : List String) : String :=
  match programName text with
  | some n => if specNames.contains n then n else "program"
  | none => "program"

/-- The alignment of an artifact's blocks with the source's, and each row's budget.  With
the flag, the program's budget is the left summand of its bound.  This is a hint: the kernel
checks what it produces. -/
def planOf (lgc : Bool) (key : String) (src : List Row) (art : List (String × Option Row)) :
    List Step :=
  art.map fun (u, r) ↦
    let find (n : String) := src.findIdx? (·.unit == n)
    let bound := r.bind (·.bound)
    if u == "program" then
      match find key with
      | some i => ⟨.program i, match lgc, bound with
          | true, some (.add e _) => some e
          | _, b => b⟩
      | none => ⟨.bare u, bound⟩
    else
      match find u with
      | some i => ⟨.gadget i, bound⟩
      | none => ⟨.bare u, bound⟩

/-- Fields of two rows that differ, compared as reflected terms. -/
def diffRow (a b : Row) : List String :=
  let d {α : Type} [ToExpr α] (n : String) (x y : α) : List String :=
    if toExpr x == toExpr y then [] else [n]
  d "unit" a.unit b.unit ++ d "binders" a.binders b.binders ++ d "requires" a.requires b.requires
    ++ d "assumes" a.assumes b.assumes ++ d "ensures" a.ensures b.ensures ++ d "given" a.given b.given
    ++ d "outcomes" a.outcomes b.outcomes ++ d "bound" a.bound b.bound

/-- The parsed check, evaluated: the mismatches between the artifact's blocks and the transport
of the source's.  `specs_are_the_transport` is the kernel's statement of an empty result. -/
def checkParsed (L : Option SExpr) (srcText artText : String) : Except String (List String) := do
  let src ← srcRows srcText
  let art ← artRows artText
  let key := programKey srcText (src.map (·.unit))
  let plan := planOf L.isSome key src art
  let mut out : List String := []
  for (s, (u, r)) in plan.zip art do
    match transportStep L src s, r with
    | some (u', some r'), some r =>
        let ds := diffRow r' r
        unless u' == u && ds.isEmpty do
          out := out ++ [s!"spec `{u}`: differs from the transported source row in {ds}"]
    | some (_, none), none => pure ()
    | some (_, none), some _ =>
        out := out ++ [s!"spec `{u}`: the artifact has clauses, the source has no such spec"]
    | some (_, some _), none =>
        out := out ++ [s!"spec `{u}`: the artifact has no clause, the source has a spec"]
    | none, _ => out := out ++ [s!"spec `{u}`: the source row has no transport with this budget"]
  for i in List.range src.length do
    let n := (plan.filterMap (·.slot.source?)).count i
    unless n == 1 do
      out := out ++ [s!"source spec `{(src[i]?.map (·.unit)).getD ""}` is the origin of {n} artifact specs"]
  unless art.map (·.1) == gadgetNames artText ++ ["program"] do
    out := out ++ ["the artifact's spec units are not its gadgets, in order, then `program`"]
  return out

/-- `spec_transport_def x from "A.prog" to "A.qppm"` declares `x_source : List Row` (the source's
parsed spec rows, in file order), `x_artifact : List (String × Option Row)` (the artifact's) and
`x_plan : List Step`.  `logical` reads the program's budget as the left summand of its bound. -/
syntax (name := specTransportDef)
  "spec_transport_def " ident " from " str " to " str (" logical")? : command

open Lean.Elab.Command in
@[command_elab specTransportDef]
def elabSpecTransportDef : CommandElab := fun stx => do
  match stx with
  | `(spec_transport_def $nm:ident from $src:str to $art:str $[logical%$lg]?) => do
      let srcText ← liftM (m := IO)
        (FormalRV.QParamSpec.Core.SourceLoad.loadProg src.getString)
      let artText ← liftM (m := IO) (FormalRV.ProgramSource.readText art.getString)
      let s ← match srcRows srcText with
        | .ok s => pure s
        | .error e => throwError "spec_transport_def: {src.getString}: {e}"
      let a ← match artRows artText with
        | .ok a => pure a
        | .error e => throwError "spec_transport_def: {art.getString}: {e}"
      let plan := planOf lg.isSome (programKey srcText (s.map (·.unit))) s a
      liftTermElabM do
        let name := (← getCurrNamespace) ++ nm.getId
        let rowT := mkConst ``Row
        let artT ← Meta.mkAppM ``Prod #[mkConst ``String, mkApp (mkConst ``Option [0]) rowT]
        let add (n : Name) (type value : Expr) : TermElabM Unit :=
          Lean.addAndCompile (.defnDecl {
            name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })
        add (name.appendAfter "_source") (mkApp (mkConst ``List [0]) rowT) (toExpr s)
        add (name.appendAfter "_artifact") (mkApp (mkConst ``List [0]) artT) (toExpr a)
        add (name.appendAfter "_plan") (mkApp (mkConst ``List [0]) (mkConst ``Step)) (toExpr plan)
  | _ => throwUnsupportedSyntax

/-! ## The text check -/

def trimS (s : String) : String := s.trimAscii.toString

/-- Runs of blanks become one blank; leading and trailing blanks go. -/
def squeeze (s : String) : String := " ".intercalate ((s.splitOn " ").filter (· ≠ ""))

def after (s p : String) : String := String.ofList (s.toList.drop p.length)

def occurs (s tok : String) : Bool := (s.splitOn tok).length > 1

/-- The spec blocks of a text: `spec NAME:` at column 0 and the indented lines under it, up to the
next line at column 0 (`Prog.spec_blocks`; blank lines and `#` lines neither end nor join one). -/
def specBlocks (text : String) : List (String × List String) := Id.run do
  let mut out : Array (String × List String) := #[]
  let mut cur : Option (String × List String) := none
  for raw in text.splitOn "\n" do
    let l := raw.replace "\r" ""
    let t := trimS l
    if t.isEmpty || t.startsWith "#" then continue
    if l.startsWith "spec " && t.endsWith ":" then
      if let some b := cur then out := out.push b
      cur := some (trimS (String.ofList ((t.toList.drop 5).dropLast)), [])
    else if l.startsWith " " then
      if let some (u, ls) := cur then cur := some (u, ls ++ [l])
    else
      if let some b := cur then out := out.push b
      cur := none
  if let some b := cur then out := out.push b
  return out.toList

/-- One clause: an inline binder prefix (`∀α .`), the keyword, the text.  A line of binders alone
has kind `binder`. -/
structure Clause where
  binder : String
  kind : String
  body : String
  deriving BEq, Repr, Inhabited

def clauseHeads : List String := ["requires", "assumes", "ensures", "given", "outcomes"]

def clauseOf (c : String) : Clause :=
  match clauseHeads.find? (c.startsWith ·) with
  | some k => ⟨"", k, trimS (after c k)⟩
  | none =>
    match clauseHeads.filterMap (fun k ↦ match c.splitOn (". " ++ k ++ " ") with
        | [b, body] => some (Clause.mk (b ++ ".") k (trimS body))
        | _ => none) with
    | [cl] => cl
    | _ => ⟨c, "binder", ""⟩

/-- The clauses of a block: continuation lines joined (`QParamParser.logicalLines`), blanks
squeezed, the `resource` column dropped. -/
def clausesOf (lines : List String) : List Clause :=
  (((logicalLines (specKeywords ++ ["∀", "∃"]) lines).map squeeze).filter
    (fun l ↦ !l.startsWith "resource")).map clauseOf

def traceMarker : String := "within ||Tr_anc(.)||_1 <="
def opMarker : String := "within ||.|| <="

/-- `Noise_count.lterm`, the logical-error term of a paper program's row. -/
def ltermText : String := "(1 + pL)^(N_L) * (1 + pT)^(N_T) - 1"

inductive Bound where
  | exact
  | trace (W : String)
  | op (W : String)
  deriving BEq, Repr

/-- The bound an artifact `ensures` adds to a source `ensures`: none, or one `within` suffix. -/
def ensuresBound (s a : String) : Except String Bound :=
  if occurs s "within" then
    throw "the source `ensures` carries its own `within` bound; that transport is not checked"
  else if a == s then pure .exact
  else
    let cut (m : String) : Option String :=
      let p := s ++ " " ++ m ++ " "
      if a.startsWith p then some (after a p) else none
    let good (w : String) : Bool := !w.isEmpty && !occurs w "within"
    match cut traceMarker, cut opMarker with
    | some w, _ => if good w then pure (.trace w) else throw "malformed `within` suffix"
    | _, some w => if good w then pure (.op w) else throw "malformed `within` suffix"
    | none, none => throw "differs beyond a `within` suffix"

/-- Split on `sep` outside `(`…`)` and `[`…`]` (`Progc.split_top`). -/
def splitTop (sep : Char) (s : String) : List String := Id.run do
  let mut parts : Array String := #[]
  let mut cur : List Char := []
  let mut depth : Int := 0
  for c in s.toList do
    if c == '(' || c == '[' then depth := depth + 1; cur := c :: cur
    else if c == ')' || c == ']' then depth := depth - 1; cur := c :: cur
    else if depth == 0 && c == sep then
      parts := parts.push (String.ofList cur.reverse); cur := []
    else cur := c :: cur
  return (parts.push (String.ofList cur.reverse)).toList

/-- A bound needs no brackets when it is one number, fraction or name (`Progc.simple_bound`). -/
def simpleBound (q : String) : Bool :=
  !q.isEmpty && q.toList.all fun c ↦ c.isAlphanum || c == '/' || c == '.' || c == '_'

/-- `Pr[ P ] ≥ q` relaxed to `Pr[ P ] ≥ q - E - (L)`; `≤ q` to `≤ q + E + (L)`.  `=`, `≠` and
anything that is not a `Pr[…]` bound are refused (`Progc.widen_outcomes`). -/
def widenOne (E : String) (L : Option String) (conj : String) : Except String String := do
  let t := trimS conj
  unless t.startsWith "Pr[" do throw s!"not a `Pr[…]` bound: {t}"
  let cs := t.toList
  let mut depth : Nat := 0
  let mut stop : Option Nat := none
  let mut i := 2
  for c in cs.drop 2 do
    if stop.isNone then
      if c == '(' || c == '[' then depth := depth + 1
      else if c == ')' || c == ']' then
        if depth == 1 then stop := some (i + 1) else depth := depth - 1
    i := i + 1
  let some stopAt := stop | throw s!"unbalanced outcome: {t}"
  let pr := String.ofList (cs.take stopAt)
  let rest := trimS (String.ofList (cs.drop stopAt))
  let ops : List (String × String) :=
    [("≥", "-"), (">=", "-"), ("≤", "+"), ("<=", "+"), (">", "-"), ("<", "+")]
  let some (op, sign) := ops.find? (fun o ↦ rest.startsWith o.1)
    | throw s!"no one-sided comparison to relax: {t}"
  let q := trimS (after rest op)
  let q := if simpleBound q then q else "(" ++ q ++ ")"
  let l := match L with
    | some l => " " ++ sign ++ " (" ++ l ++ ")"
    | none => ""
  return squeeze (pr ++ " " ++ op ++ " " ++ q ++ " " ++ sign ++ " " ++ E ++ l)

def widenText (E : String) (L : Option String) (o : String) : Except String String := do
  return " ∧ ".intercalate (← (splitTop '∧' o).mapM (widenOne E L))

/-- The synthesis budget and logical-error term of a trace-norm bound: `W = E`, or `W = E + (L)` on a
row that carries it. -/
def budgetOf (lgc : Option String) (W : String) : Except String (String × Option String) :=
  match lgc with
  | none => pure (W, none)
  | some l =>
    let tail := " + (" ++ squeeze l ++ ")"
    if W.endsWith tail && W.length > tail.length then
      pure (String.ofList (W.toList.take (W.length - tail.length)), some (squeeze l))
    else throw "the bound is not `E + (L)` with `L` the logical-error term"

def clip (s : String) : String :=
  if s.length ≤ 400 then s else String.ofList (s.toList.take 400) ++ " …"

/-- ★ **One artifact block against its source block**, as clause lists: the mismatches.
`lgc` is the logical-error term the row must carry (a paper program's row). -/
def checkRow (lgc : Option String) (unit : String) (S A : List Clause) : List String :=
  Id.run do
  let tag := s!"spec `{unit}`: "
  -- a unit with no `ensures` that requests synthesis gets `ensures unspecified within …`
  let S := if !S.any (·.kind == "ensures") && A.length == S.length + 1
      && (A.getLast?.map fun c ↦ c.kind == "ensures" && c.binder.isEmpty
            && c.body.startsWith "unspecified within").getD false
    then S ++ [⟨"", "ensures", "unspecified"⟩] else S
  if S.length != A.length then
    return [tag ++ s!"{S.length} source clauses {S.map (·.kind)}, {A.length} artifact clauses {A.map (·.kind)}"]
  if (A.filter (·.kind == "ensures")).length > 1 then
    return [tag ++ "more than one `ensures` clause"]
  let mut out : List String := []
  let mut bound : Bound := .exact
  for (s, a) in S.zip A do
    if s.kind == "ensures" && a.kind == "ensures" && s.binder == a.binder then
      match ensuresBound s.body a.body with
      | .ok b => bound := b
      | .error e => out := out ++ [tag ++ s!"ensures: {e}\n    source:   {clip s.body}\n    artifact: {clip a.body}"]
  let budget : Except String (Option (String × Option String)) := match bound, lgc with
    | .exact, none => pure none
    | .exact, some _ => throw "the row must carry the logical-error term, and has no bound"
    | .trace w, _ => (budgetOf lgc w).map some
    | .op _, _ => throw "an operator-norm bound; only the trace-norm transport is checked"
  if let .error e := budget then out := out ++ [tag ++ e]
  for (s, a) in S.zip A do
    if s.kind != a.kind || s.binder != a.binder then
      out := out ++ [tag ++ s!"clause `{s.binder} {s.kind}` against `{a.binder} {a.kind}`"]
    else if s.kind == "ensures" then pure ()
    else if s.kind == "outcomes" then
      let expected : Except String String := match budget with
        | .error _ => pure s.body
        | .ok none => pure s.body
        | .ok (some (E, L)) =>
            if s.body == "none" || s.body.isEmpty then pure s.body else widenText E L s.body
      match expected with
      | .error e => out := out ++ [tag ++ s!"outcomes: {e}"]
      | .ok x =>
          unless a.body == x do
            out := out ++ [tag ++ s!"outcomes are not the source's relaxed by the bound\n    expected: {clip x}\n    artifact: {clip a.body}"]
    else
      unless s.body == a.body do
        out := out ++ [tag ++ s!"{s.kind} differs\n    source:   {clip s.body}\n    artifact: {clip a.body}"]
  return out

def isDerived (n : String) : Bool := n.startsWith "!rev!" || n.startsWith "!ctl!"

def duplicates (ns : List String) : List String :=
  (ns.filter fun n ↦ ns.count n > 1).eraseDups

structure Report where
  /-- Artifact blocks compared with a source block. -/
  compared : Nat
  /-- Units with no source spec, whose artifact block has no clause. -/
  bare : List String
  /-- Gadgets of the artifact the compiler derived (`!rev!…`, `!ctl!…`). -/
  derived : List String
  mismatches : List String
  deriving Repr

def Report.ok (r : Report) : Bool := r.mismatches.isEmpty

/-- ★ **The artifact's spec blocks are the source's, up to P8** — on the two texts.  Coverage:
the artifact's spec units are exactly its gadgets, in order, then `program`; its gadgets are the
source's, in order, plus derived twins of source gadgets; every source spec names a gadget or the
program and is compared; no name is specified twice. -/
def checkText (lgc : Option String) (src art : String) : Report := Id.run do
  let sb := specBlocks src
  let ab := specBlocks art
  let sn := sb.map (·.1)
  let an := ab.map (·.1)
  let sg := gadgetNames src
  let ag := gadgetNames art
  let key := programKey src sn
  let mut out : List String := []
  for n in duplicates sn do out := out ++ [s!"source spec `{n}` is written more than once"]
  for n in duplicates an do out := out ++ [s!"artifact spec `{n}` is written more than once"]
  unless an == ag ++ ["program"] do
    for n in an.filter (fun n ↦ n != "program" && !ag.contains n) do
      out := out ++ [s!"artifact spec `{n}` names no gadget of the artifact (extra spec)"]
    for n in (ag ++ ["program"]).filter (!an.contains ·) do
      out := out ++ [s!"artifact unit `{n}` has no spec block (missing spec)"]
    out := out ++ ["the artifact's spec units are not its gadgets, in order, then `program`"]
  let derived := ag.filter isDerived
  unless ag.filter (!isDerived ·) == sg do
    out := out ++ ["the artifact's gadgets (derived twins aside) are not the source's, in order"]
  for n in derived do
    unless sg.contains (after n "!rev!") do
      out := out ++ [s!"derived gadget `{n}` is the twin of no source gadget"]
  for n in sn.eraseDups do
    let target := if n == key then "program" else n
    if n != key && !sg.contains n then
      out := out ++ [s!"source spec `{n}` names neither a gadget nor the program: no artifact spec states it"]
    else unless an.contains target do
      out := out ++ [s!"source spec `{n}` has no artifact spec `{target}` (missing spec)"]
  let mut compared := 0
  let mut bare : List String := []
  for (u, lines) in ab do
    let A := clausesOf lines
    match sb.lookup (if u == "program" then key else u) with
    | some sl =>
        compared := compared + 1
        out := out ++ checkRow (if u == "program" then lgc else none) u (clausesOf sl) A
    | none =>
        if A.isEmpty then bare := bare ++ [u]
        else out := out ++ [s!"spec `{u}`: the artifact states {A.map (·.kind)}, the source has no such spec"]
  return ⟨compared, bare, derived, out⟩

/-- `#spec_text_transport "A.prog" to "A.qppm" logical bare ["g", …]` fails unless the artifact's
spec blocks are the source's up to P8 (`checkText`) and the units with no source spec are exactly
the listed ones.  `logical` requires the program row to carry the logical-error term.
An elaboration-time check: the kernel does not evaluate it. -/
syntax (name := specTextTransport)
  "#spec_text_transport " str " to " str (" logical")? " bare " "[" str,* "]" : command

open Lean.Elab.Command in
@[command_elab specTextTransport]
def elabSpecTextTransport : CommandElab := fun stx => do
  match stx with
  | `(#spec_text_transport $src:str to $art:str $[logical%$lg]? bare [ $bs,* ]) => do
      let srcText ← liftM (m := IO)
        (FormalRV.QParamSpec.Core.SourceLoad.loadProg src.getString)
      let artText ← liftM (m := IO) (FormalRV.ProgramSource.readText art.getString)
      let r := checkText (if lg.isSome then some ltermText else none) srcText artText
      let want := bs.getElems.toList.map (·.getString)
      let extra := if r.bare == want then [] else
        [s!"units with no source spec are {r.bare}, declared {want}"]
      let all := r.mismatches ++ extra
      if all.isEmpty then
        logInfo m!"spec text transport: {art.getString} — {r.compared} spec blocks are the source's up to P8; no source spec: {r.bare}; derived gadgets: {r.derived}"
      else
        throwError "spec text transport: {art.getString} — {all.length} mismatch(es):\n{"\n".intercalate (all.map ("  • " ++ ·))}"
  | _ => throwUnsupportedSyntax

/-! ## The checks fire -/

namespace Test

def src : String :=
"params n
amps α

gadget g(n):
  H q[n]

gadget h(n):
  H q[n]

program demo[q: n + 1, c: 1]:
  call g(n)

spec g:
  ∀α .
    requires  0 < n
    assumes   {{ Σ z < 2^n . α(z) * |z⟩_q[0, n) }}
    ensures   {{ Σ z < 2^n . α(z) * |z⟩_q[0, n) }}
    outcomes  none
    resource  { toffoli: 0,
                t: 0 }

spec demo:
  requires  0 < n
  assumes   {{ |0⟩_q[0, n) }}
  ensures   {{ |0⟩_q[0, n) }}
  outcomes  Pr[ c[0, 1) = 0 ] ≥ 1/2  ∧  Pr[ c[0, 1) = 1 ] ≤ 1 - 1/4
"

def artHead : String :=
"params  n
amps    α

gadget g(n):
  frame X q[n]

gadget h(n):
  frame X q[n]

program[q: n+1, c: n+2]:
  frame X q[n]
"

def specG : String :=
"
spec g:
  ∀α .
  requires  0 < n
  assumes   {{ Σ z < 2^n . α(z) * |z⟩_q[0, n) }}
  ensures   {{ Σ z < 2^n . α(z) * |z⟩_q[0, n) }}
  outcomes  none
  resource   { meas: 0, frame: 1, magicT: 0, synthEps: 0 }
"

def specH : String :=
"
spec h:
  resource   { meas: 0, frame: 1, magicT: 0, synthEps: 0 }
"

def specP : String :=
"
spec program:
  requires  0 < n
  assumes   {{ |0⟩_q[0, n) }}
  ensures {{ |0⟩_q[0, n) }}  within ||Tr_anc(.)||_1 <= synthEps[n]
  outcomes Pr[ c[0, 1) = 0 ]  ≥  1/2 - synthEps[n] ∧ Pr[ c[0, 1) = 1 ]  ≤  (1 - 1/4) + synthEps[n]
  resource   { meas: 0, frame: 1, magicT: 0, synthEps: synthEps[n], bound: exact }
"

def good : String := artHead ++ specG ++ specH ++ specP

/-- The transport holds, `h` is the one unit with no source spec. -/
def accepts (art : String) : Bool :=
  let r := checkText none src art
  r.ok && r.bare == ["h"] && r.compared == 2

def parsedOk (art : String) : Bool :=
  match checkParsed none src art with
  | .ok [] => true
  | _ => false

#guard accepts good
#guard parsedOk good

-- (a) One clause edited: a `requires` conjunct, the `ensures` state, the relaxed outcome bound,
-- an outcome left unrelaxed, the bound and the relaxation disagreeing.
def editRequires : String := good.replace "requires  0 < n\n  assumes   {{ Σ" "requires  1 < n\n  assumes   {{ Σ"
def editEnsures : String := good.replace "ensures {{ |0⟩_q[0, n) }}" "ensures {{ |1⟩_q[0, n) }}"
def editOutcome : String := good.replace "1/2 - synthEps[n]" "3/4 - synthEps[n]"
def unrelaxed : String := good.replace "1/2 - synthEps[n]" "1/2"
def otherBudget : String := good.replace "<= synthEps[n]\n" "<= synthEps[n+1]\n"
#guard editRequires != good && editEnsures != good && editOutcome != good && unrelaxed != good
  && otherBudget != good
#guard !accepts editRequires && !parsedOk editRequires
#guard !accepts editEnsures && !parsedOk editEnsures
#guard !accepts editOutcome && !parsedOk editOutcome
#guard !accepts unrelaxed && !parsedOk unrelaxed
#guard !accepts otherBudget && !parsedOk otherBudget
-- A clause dropped, a clause added.  The text check sees a dropped `outcomes none`; the parser
-- reads an absent `outcomes` clause as `none`, so on parsed rows the two blocks are one row.
#guard !accepts (good.replace "  outcomes  none\n" "") && parsedOk (good.replace "  outcomes  none\n" "")
#guard !accepts (good.replace "  assumes   {{ Σ z < 2^n . α(z) * |z⟩_q[0, n) }}\n  ensures " "  ensures ")
  && !parsedOk (good.replace "  assumes   {{ Σ z < 2^n . α(z) * |z⟩_q[0, n) }}\n  ensures " "  ensures ")
#guard !accepts (good.replace specH (specH ++ "  requires  0 < n\n"))
  && !parsedOk (good.replace specH (specH ++ "  requires  0 < n\n"))

-- (b) A spec missing: the artifact's, or the source's (then the artifact row has no origin).
#guard !accepts (artHead ++ specH ++ specP) && !parsedOk (artHead ++ specH ++ specP)
#guard !accepts (artHead ++ specG ++ specH) && !parsedOk (artHead ++ specG ++ specH)
#guard !(checkText none (src.replace "spec g:" "spec gOld:") good).ok
#guard !(match checkParsed none (src.replace "spec g:" "spec gOld:") good with | .ok [] => true | _ => false)

-- (c) An extra spec: of no gadget, or a second block for one unit; and blocks out of order.
def specX : String := "\nspec x:\n  requires  0 < n\n  resource   { meas: 0, frame: 0, magicT: 0, synthEps: 0 }\n"
#guard !accepts (artHead ++ specG ++ specH ++ specX ++ specP)
  && !parsedOk (artHead ++ specG ++ specH ++ specX ++ specP)
#guard !accepts (artHead ++ specG ++ specG ++ specH ++ specP)
  && !parsedOk (artHead ++ specG ++ specG ++ specH ++ specP)
#guard !accepts (artHead ++ specH ++ specG ++ specP) && !parsedOk (artHead ++ specH ++ specG ++ specP)

-- The logical-error term: required on a row that must carry it, refused elsewhere.
def specPL : String :=
"
spec program:
  requires  0 < n
  assumes   {{ |0⟩_q[0, n) }}
  ensures {{ |0⟩_q[0, n) }}  within ||Tr_anc(.)||_1 <= synthEps[n] + ((1 + pL)^(N_L) * (1 + pT)^(N_T) - 1)
  outcomes Pr[ c[0, 1) = 0 ]  ≥  1/2 - synthEps[n] - ((1 + pL)^(N_L) * (1 + pT)^(N_T) - 1) ∧ Pr[ c[0, 1) = 1 ]  ≤  (1 - 1/4) + synthEps[n] + ((1 + pL)^(N_L) * (1 + pT)^(N_T) - 1)
  resource   { meas: 0, frame: 1, magicT: 0, synthEps: synthEps[n], bound: exact }
"
def lE : SExpr :=
  .sub (.mul (.pow (.add (.lit 1) (.var "pL")) (.var "N_L"))
    (.pow (.add (.lit 1) (.var "pT")) (.var "N_T"))) (.lit 1)
#guard (checkText (some ltermText) src (artHead ++ specG ++ specH ++ specPL)).ok
#guard (match checkParsed (some lE) src (artHead ++ specG ++ specH ++ specPL) with | .ok [] => true | _ => false)
#guard !(checkText (some ltermText) src good).ok
#guard !(match checkParsed (some lE) src good with | .ok [] => true | _ => false)
-- `ltermText` reads as `lE`.
#guard (match parseExpr {} ltermText with | .ok e => toExpr e == toExpr lE | .error _ => false)

-- `=` and `≠` outcomes have no relaxation.
#guard !(widenText "e" none "Pr[ c[0, 1) = 0 ] = 1/2").isOk
#guard (relax (.var "e") (.prPred .tt .eq (.lit 1))).isNone
#guard (widenText "e" none "Pr[ f(c[0, 1), n) ] ≥ 1 - 1/4") == .ok "Pr[ f(c[0, 1), n) ] ≥ (1 - 1/4) - e"

end Test

/-! ## The kernel's side, on a literal -/

namespace Test

def r0 : Row :=
  { unit := "g", binders := [], requires := .tt, assumes := none, ensures := none, given := none,
    outcomes := .prPred .tt .ge (.lit 1), bound := none }

/-- The transport of one row under a budget, computed by the kernel. -/
theorem transport_literal :
    transportAll none [r0] [⟨.gadget 0, some (.var "e")⟩]
      = some [("g", some { r0 with outcomes := .prPred .tt .ge (.sub (.lit 1) (.var "e")),
                                   bound := some (.var "e") })] := by
  qppm_kernel_rfl

/-- A two-sided bound has no transport under a budget. -/
theorem transport_refuses_eq :
    transportAll none [{ r0 with outcomes := .prPred .tt .eq (.lit 1) }]
      [⟨.gadget 0, some (.var "e")⟩] = none := by
  qppm_kernel_rfl

/-- A missing source row has no transport. -/
theorem transport_refuses_missing :
    transportAll none [r0] [⟨.gadget 1, none⟩] = none := by
  qppm_kernel_rfl

/-- A source row used twice, or not at all, is seen. -/
theorem usedOnce_fires :
    usedOnce [⟨.gadget 0, none⟩, ⟨.gadget 0, none⟩] 1 = false ∧
      usedOnce [⟨.bare "h", none⟩] 1 = false ∧ usedOnce [⟨.gadget 0, none⟩] 1 = true := by
  decide

#verify_clean transport_literal
#verify_clean transport_refuses_eq
#verify_clean transport_refuses_missing
#verify_clean usedOnce_fires

end Test

end FormalRV.Descent.Passes.SpecText
