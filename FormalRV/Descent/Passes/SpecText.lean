import FormalRV.QParamSpecPPM.Surface.TraceNormSurface
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.Descent.Passes.TraceNormSpec
import FormalRV.QParamSpecPPM.Surface.KernelSyntax
import FormalRV.Verifier.ProofGate

/-!
# The spec rows of an artifact are the spec rows of its source (P8)

`Progc.assemble` (`compiler/lib/progc.ml`) writes one `spec <unit>:` block per gadget of the
artifact, in gadget order, then `spec program:`.  Each block is the source's block of the same
name (the program's is the source's `spec <program name>:`, else `spec program:`) with

* the source's `resource` column removed, and the artifact's own `resource` line added;
* `  within ||Tr_anc(.)||_1 <= W` appended to the one `ensures` clause of EVERY row (v3, owner
  decision 2026-10-03): a gadget `g` with formals `xs` and synthesis budget `E_g` states
  `W = E_g + 2 * (L_g)` (`W = 2 * (L_g)` when `E_g = 0`), `L_g = pL * NL_g(xs) + pT * NT_g(xs) +
  pI * N_I` its own logical-error term, `g` spelled as an identifier (`!rev!` -> `rev_`, `!ctl!` ->
  `ctl_`, `countIdent`); the program states `W = E + 2 * (L)` with `L = pL * N_L + pT * N_T + pI * N_I`;
* under that bound every `Pr[ P ] ≥ q` conjunct of `outcomes` relaxed to `Pr[ P ] ≥ q - E - (L)`
  (`≤ q` to `≤ q + E + (L)`; `- E` absent when `E = 0`), `q` bracketed unless it is one number,
  fraction or name (`widen_outcomes`); `Pr[ P ] = q` becomes the two relaxed conjuncts
  `Pr[ P ] ≥ q - … ∧ Pr[ P ] ≤ q + …`; `≠` is refused;
* a record-conditioned row reads `ensures {{ … }} given c[…] = m  within …` (the source's `given`
  clause moves onto the `ensures` line, before the bound).

A unit with no source block gets `ensures unspecified within E_u + 2 * (L_u)`; a library's program
row (no program body) has no clause.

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

/-- No `≠` bound (`NoNe`, computed): a probability known up to an error refutes no single value. -/
def noNeB : Outcomes → Bool
  | .none => true
  | .prCmp _ _ .ne _ => false
  | .prCmp _ _ _ _ => true
  | .prPred _ .ne _ => false
  | .prPred _ _ _ => true
  | .and l r => noNeB l && noNeB r

/-- The conjuncts of an outcome clause, left to right. -/
def conjuncts : Outcomes → List Outcomes
  | .and l r => conjuncts l ++ conjuncts r
  | o => [o]

/-- Conjuncts nested to the right, as the parser reads `A ∧ B ∧ C` (`parseOutcomes` splits at the
first top-level `∧`). -/
def nestRight : List Outcomes → Outcomes
  | [] => .none
  | [o] => o
  | o :: o' :: os => .and o (nestRight (o' :: os))

/-- An outcome clause with its conjunctions nested to the right. -/
def renest (o : Outcomes) : Outcomes := nestRight (conjuncts o)

/-- `widen` (an `=` bound becomes its two relaxed one-sided bounds, `widenCmp`), refused on a `≠`
bound, the conjunction nested to the right as the printed text reads. -/
def relax (E : SExpr) (o : Outcomes) : Option Outcomes :=
  if noNeB o then some (renest (widen E o)) else none

section Renest
open FormalRV.Framework FormalRV.QParamSpec.QParamSpec.Meaning

theorem holds_nestRight (de : DefEnv) (fuel : Nat) (c : Ctx) {dim : Nat} (ρ : DensityMat dim) :
    ∀ os : List Outcomes,
      outcomesHolds de fuel c dim ρ (nestRight os) ↔ ∀ o ∈ os, outcomesHolds de fuel c dim ρ o
  | [] => by simp [nestRight, outcomesHolds]
  | [o] => by simp [nestRight]
  | o :: o' :: os => by
      show outcomesHolds de fuel c dim ρ (.and o (nestRight (o' :: os))) ↔ _
      simp only [outcomesHolds, holds_nestRight de fuel c ρ (o' :: os), List.mem_cons,
        forall_eq_or_imp]

theorem holds_conjuncts (de : DefEnv) (fuel : Nat) (c : Ctx) {dim : Nat} (ρ : DensityMat dim) :
    ∀ o : Outcomes,
      (∀ x ∈ conjuncts o, outcomesHolds de fuel c dim ρ x) ↔ outcomesHolds de fuel c dim ρ o
  | .and l r => by
      simp only [conjuncts, List.mem_append, outcomesHolds]
      rw [← holds_conjuncts de fuel c ρ l, ← holds_conjuncts de fuel c ρ r]
      constructor
      · intro h; exact ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩
      · rintro ⟨hl, hr⟩ x (hx | hx)
        exacts [hl x hx, hr x hx]
  | .none => by simp [conjuncts]
  | .prCmp _ _ _ _ => by simp [conjuncts]
  | .prPred _ _ _ => by simp [conjuncts]

/-- ★ **Re-nesting a conjunction changes nothing it says.** -/
theorem renest_holds (de : DefEnv) (fuel : Nat) (c : Ctx) {dim : Nat} (ρ : DensityMat dim)
    (o : Outcomes) : outcomesHolds de fuel c dim ρ (renest o) ↔ outcomesHolds de fuel c dim ρ o := by
  rw [renest, holds_nestRight, holds_conjuncts]

end Renest

/-- The located bound of a row: `E + 2 * L`, or `2 * L` when the synthesis budget is `0` (absent).
A trace-norm distance `2 * L` moves a probability by at most `L`. -/
def locBound (E : Option SExpr) (l : SExpr) : SExpr :=
  match E with
  | none => .mul (.lit 2) l
  | some e => .add e (.mul (.lit 2) l)

/-- ★ **P8 on one row.**  The source row must be exact.  With no budget and no logical-error term the
row is unchanged.  With a budget `E` alone the row states `within E` and its outcomes relaxed by `E`.
With a logical-error term `L` it states `within E + 2 * L` (`within 2 * L` with no budget) and its
outcomes relaxed by `E` (if any), then by `L`. -/
def transportRow (r : Row) (unit : String) (E L : Option SExpr) : Option Row :=
  match r.bound, r.ensures.bind (·.err) with
  | none, none =>
    match E, L with
    | none, none => some { r with unit := unit }
    | some e, none =>
        (relax e r.outcomes).map fun o ↦ { r with unit := unit, outcomes := o, bound := some e }
    | some e, some l =>
        (relax e r.outcomes).bind fun o ↦ (relax l o).map fun o' ↦
          { r with unit := unit, outcomes := o', bound := some (locBound (some e) l) }
    | none, some l =>
        (relax l r.outcomes).map fun o ↦
          { r with unit := unit, outcomes := o, bound := some (locBound none l) }
  | _, _ => none

/-- A derived gadget's name spelled as an identifier, as characters: `!rev!` and `!ctl!` at the front
become `rev_` and `ctl_`, repeatedly (`Noise_count.ident_of`; `NoiseRender.countNameL` of the
row-errors port). -/
def countIdentL : List Char → List Char
  | '!' :: 'r' :: 'e' :: 'v' :: '!' :: r => 'r' :: 'e' :: 'v' :: '_' :: countIdentL r
  | '!' :: 'c' :: 't' :: 'l' :: '!' :: r => 'c' :: 't' :: 'l' :: '_' :: countIdentL r
  | r => r

/-- The identifier of a gadget's count functions: `!rev!!ctl!g` is `rev_ctl_g`. -/
def countIdent (n : String) : String :=
  if n.startsWith "!" then String.ofList (countIdentL n.toList) else n

/-- ★ **The logical-error term of gadget `g`'s row**: `pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I`, its
own counts at its formals `xs`. -/
def gadgetLterm (g : String) (xs : List String) : SExpr :=
  .add (.add (.mul (.var "pL") (.app ("NL_" ++ countIdent g) (xs.map SExpr.var)))
    (.mul (.var "pT") (.app ("NT_" ++ countIdent g) (xs.map SExpr.var))))
    (.mul (.var "pI") (.var "N_I"))

/-- The program's logical-error term `pL * N_L + pT * N_T + pI * N_I` (`LocatedNoise.lsumE`). -/
def programLterm : SExpr :=
  .add (.add (.mul (.var "pL") (.var "N_L")) (.mul (.var "pT") (.var "N_T")))
    (.mul (.var "pI") (.var "N_I"))

/-- The row `ensures unspecified within W` of a unit with no source spec. -/
def unspecRow (u : String) (W : SExpr) : Row :=
  ⟨u, [], .tt, none, none, none, .none, some W⟩

/-- The artifact block a step produces: its unit and its row, `none` for a block with no clause.
Every gadget row carries its own logical-error term, read at its formals in `fs` (the artifact's
gadgets, name and formals); the program's row carries `L` (`none` for a library, whose program row
has no clause). -/
def transportStep (L : Option SExpr) (fs : List (String × List String)) (src : List Row)
    (s : Step) : Option (String × Option Row) :=
  match s.slot with
  | .gadget i => (src[i]?).bind fun r ↦ (fs.lookup r.unit).bind fun xs ↦
      (transportRow r r.unit s.budget (some (gadgetLterm r.unit xs))).map fun r' ↦
        (r.unit, some r')
  | .program i => (src[i]?).bind fun r ↦ (transportRow r "program" s.budget L).map fun r' ↦
      ("program", some r')
  | .bare u =>
      if u == "program" then
        match L, s.budget with
        | none, none => some (u, none)
        | none, some _ => none
        | some l, b => some (u, some (unspecRow u (locBound b l)))
      else (fs.lookup u).map fun xs ↦ (u, some (unspecRow u (locBound s.budget (gadgetLterm u xs))))

/-- ★ **P8 on a file**: the artifact's spec blocks, in order. -/
def transportAll (L : Option SExpr) (fs : List (String × List String)) (src : List Row) :
    List Step → Option (List (String × Option Row))
  | [] => some []
  | s :: rest => (transportStep L fs src s).bind fun a ↦ (transportAll L fs src rest).map (a :: ·)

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

/-- `ensures {{ … }} given G` (the bound already cut) is the two clauses `ensures {{ … }}` and
`given G`, as the source writes them. -/
def splitGiven (l : String) : List String :=
  match l.splitOn "}} given " with
  | [a, b] => if a.trimAscii.toString.startsWith "ensures" then [a ++ "}}", "given " ++ b] else [l]
  | _ => [l]

/-- The line `ensures unspecified` (the bound already cut). -/
def isUnspecified (l : String) : Bool :=
  " ".intercalate ((l.trimAscii.toString.splitOn " ").filter (· ≠ "")) == "ensures unspecified"

/-- An artifact block's row.  `none` when the block has no clause.  An operator-norm bound is
refused: its outcome transport (`within probability`) is not the rule checked here.
`ensures unspecified within W` is read as no `ensures` clause with the bound `W`. -/
def artRow (pc : PCtx) (unit : String) (lines : List String) : Except String (Option Row) := do
  let (rest, bound) ← TraceNormSurface.cut pc lines
  let rest := rest.flatMap splitGiven
  let unspec := rest.filter isUnspecified
  let rest := rest.filter (!isUnspecified ·)
  if unspec.length > 1 then throw s!"spec `{unit}`: more than one `ensures unspecified`"
  if unspec.length == 1 && bound.isNone then
    throw s!"spec `{unit}`: `ensures unspecified` with no bound"
  let (sem, opBounds) := SpecParse.semanticLines rest
  unless opBounds.isEmpty do
    throw s!"spec `{unit}`: a `within ||.||` bound; only the trace-norm transport is checked"
  if sem.isEmpty then
    match bound with
    | some W =>
        if unspec.length == 1 then return some (unspecRow unit W)
        throw s!"spec `{unit}`: a bound with no clause"
    | none => return none
  let b ← parseSpecBlock pc unit sem
  if unspec.length == 1 && b.ensures.isSome then
    throw s!"spec `{unit}`: `ensures unspecified` beside an `ensures` assertion"
  return some (Row.ofBlock b bound)

/-- The spec blocks of an artifact, parsed, in file order. -/
def artRows (text : String) : Except String (List (String × Option Row)) := do
  let f ← FormalRV.QParamPPM.Parser.parseFile text
  let pc ← SpecParse.pctxOf f
  f.specs.mapM fun (u, lines) ↦ do return (u, ← artRow pc u lines)

/-- The gadgets of an artifact, parsed: name and formals, in file order. -/
def artFormals (text : String) : Except String (List (String × List String)) := do
  let f ← FormalRV.QParamPPM.Parser.parseFile text
  return f.gadgets.map fun g ↦ (g.name, g.params)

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

/-- The synthesis budget of a located bound: `e` of `e + 2 * L`, nothing of `2 * L`. -/
def budgetOfBound : Option SExpr → Option SExpr
  | some (.add e (.mul (.lit 2) _)) => some e
  | _ => none

/-- The alignment of an artifact's blocks with the source's, and each row's budget: the left
summand of a gadget's bound (every gadget row is located), and of the program's with the flag.
This is a hint: the kernel checks what it produces. -/
def planOf (lgc : Bool) (key : String) (src : List Row) (art : List (String × Option Row)) :
    List Step :=
  art.map fun (u, r) ↦
    let find (n : String) := src.findIdx? (·.unit == n)
    let bound := r.bind (·.bound)
    if u == "program" then
      let b := if lgc then budgetOfBound bound else bound
      match find key with
      | some i => ⟨.program i, b⟩
      | none => ⟨.bare u, b⟩
    else
      match find u with
      | some i => ⟨.gadget i, budgetOfBound bound⟩
      | none => ⟨.bare u, budgetOfBound bound⟩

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
  let fs ← artFormals artText
  let key := programKey srcText (src.map (·.unit))
  let plan := planOf L.isSome key src art
  let mut out : List String := []
  for (s, (u, r)) in plan.zip art do
    match transportStep L fs src s, r with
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
parsed spec rows, in file order), `x_artifact : List (String × Option Row)` (the artifact's),
`x_formals : List (String × List String)` (the artifact's gadgets, name and formals) and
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
      let fs ← match artFormals artText with
        | .ok fs => pure fs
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
        let fT ← Meta.mkAppM ``Prod #[mkConst ``String, mkApp (mkConst ``List [0]) (mkConst ``String)]
        add (name.appendAfter "_formals") (mkApp (mkConst ``List [0]) fT) (toExpr fs)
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

/-- `Noise_count.lterm`, the logical-error term of a program's row. -/
def ltermText : String := "pL * N_L + pT * N_T + pI * N_I"

/-- `Noise_count.gadget_lterm`, the logical-error term of gadget `g`'s row at its formals. -/
def gadgetLtermText (g : String) (xs : List String) : String :=
  let args := "(" ++ ", ".intercalate xs ++ ")"
  "pL * NL_" ++ countIdent g ++ args ++ " + pT * NT_" ++ countIdent g ++ args ++ " + pI * N_I"

/-- The gadgets a text declares, with their formals (`gadget NAME(x, y):`). -/
def gadgetFormals (text : String) : List (String × List String) :=
  (text.splitOn "\n").filterMap fun raw ↦
    let l := raw.replace "\r" ""
    (lineHeadName "gadget" l).map fun n ↦
      let inner := (("(".intercalate ((l.splitOn "(").drop 1)).splitOn ")").head?.getD ""
      (n, ((inner.splitOn ",").map trimS).filter (· ≠ ""))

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

def clip0 (s : String) : String :=
  if s.length ≤ 200 then s else String.ofList (s.toList.take 200) ++ " …"

/-- A bound needs no brackets when it is one number, fraction or name (`Progc.simple_bound`). -/
def simpleBound (q : String) : Bool :=
  !q.isEmpty && q.toList.all fun c ↦ c.isAlphanum || c == '/' || c == '.' || c == '_'

/-- `Pr[ P ] ≥ q` relaxed to `Pr[ P ] ≥ q - E - (L)`; `≤ q` to `≤ q + E + (L)` (`- E` absent with
no budget); `Pr[ P ] = q` to `Pr[ P ] ≥ q - E - (L) ∧ Pr[ P ] ≤ q + E + (L)`.  `≠` and anything that
is not a `Pr[…]` bound are refused (`Progc.widen_outcomes`). -/
def widenOne (E : Option String) (L : Option String) (conj : String) : Except String String := do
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
  let relaxed (op sign q : String) : String :=
    let q := if simpleBound q then q else "(" ++ q ++ ")"
    let e := match E with
      | some e => " " ++ sign ++ " " ++ e
      | none => ""
    let l := match L with
      | some l => " " ++ sign ++ " (" ++ l ++ ")"
      | none => ""
    squeeze (pr ++ " " ++ op ++ " " ++ q ++ e ++ l)
  match ops.find? (fun o ↦ rest.startsWith o.1) with
  | some (op, sign) => return relaxed op sign (trimS (after rest op))
  | none =>
    if rest.startsWith "=" then
      let q := trimS (after rest "=")
      return relaxed "≥" "-" q ++ " ∧ " ++ relaxed "≤" "+" q
    else throw s!"no comparison to relax (`≠` has none): {t}"

def widenText (E : Option String) (L : Option String) (o : String) : Except String String := do
  return " ∧ ".intercalate (← (splitTop '∧' o).mapM (widenOne E L))

/-- The synthesis budget and logical-error term of a trace-norm bound: `W = E`, or, on a row that
carries the logical-error term `L`, `W = E + 2 * (L)` or `W = 2 * (L)` (no budget). -/
def budgetOf (lgc : Option String) (W : String) : Except String (Option String × Option String) :=
  match lgc with
  | none => pure (some W, none)
  | some l =>
    let l := squeeze l
    let whole := "2 * (" ++ l ++ ")"
    let tail := " + " ++ whole
    if W == whole then pure (none, some l)
    else if W.endsWith tail && W.length > tail.length then
      pure (some (String.ofList (W.toList.take (W.length - tail.length))), some l)
    else throw s!"the bound is not `E + 2 * (L)` or `2 * (L)` with `L` = `{clip0 l}`"

def clip (s : String) : String :=
  if s.length ≤ 400 then s else String.ofList (s.toList.take 400) ++ " …"

/-- `ensures {{ … }} given G within W` (an artifact clause) is the clauses `ensures {{ … }} within W`
and `given G`, as the source writes them. -/
def splitGivenClause (a : Clause) : List Clause :=
  if a.kind != "ensures" then [a] else
  match a.body.splitOn "}} given " with
  | [x, rest] =>
      match rest.splitOn (" " ++ traceMarker ++ " ") with
      | [g, w] => [⟨a.binder, "ensures", x ++ "}} " ++ traceMarker ++ " " ++ w⟩, ⟨"", "given", trimS g⟩]
      | [g] => [⟨a.binder, "ensures", x ++ "}}"⟩, ⟨"", "given", trimS g⟩]
      | _ => [a]
  | _ => [a]

/-- ★ **One artifact block against its source block**, as clause lists: the mismatches.
`lgc` is the logical-error term the row must carry (every gadget row; a program row). -/
def checkRow (lgc : Option String) (unit : String) (S A : List Clause) : List String :=
  Id.run do
  let tag := s!"spec `{unit}`: "
  let A := A.flatMap splitGivenClause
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
  let budget : Except String (Option (Option String × Option String)) := match bound, lgc with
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

/-- The source gadget a derived gadget is the twin of: every `!rev!`/`!ctl!` marker stripped. -/
partial def baseName (n : String) : String :=
  if isDerived n then baseName (after n "!rev!") else n

/-- The value of a field of a block's `resource` line (`{ meas: …, synthEps: …, … }`). -/
def resourceField (lines : List String) (key : String) : Option String :=
  let r := ((logicalLines (specKeywords ++ ["∀", "∃"]) lines).map squeeze).find? (·.startsWith "resource")
  r.bind fun r ↦
    let inner := (("{".intercalate ((r.splitOn "{").drop 1)).splitOn "}").head?.getD ""
    ((splitTop ',' inner).map trimS).findSome? fun f ↦
      if f.startsWith (key ++ ":") then some (trimS (after f (key ++ ":"))) else none

/-- One pair of outer brackets removed, when they enclose the whole text. -/
def unparen (s : String) : String := Id.run do
  let cs := s.toList
  unless cs.head? == some '(' && cs.getLast? == some ')' do return s
  let mut depth : Nat := 0
  let mut i := 0
  for c in cs do
    if c == '(' then depth := depth + 1
    else if c == ')' then
      depth := depth - 1
      if depth == 0 && i + 1 < cs.length then return s
    i := i + 1
  return String.ofList ((cs.drop 1).dropLast)

/-- The synthesis budget the row's bound states, against its `resource` line's `synthEps`. -/
def budgetNote (u : String) (lgc : Option String) (A : List Clause) (lines : List String) :
    Option String :=
  let ens := (A.flatMap splitGivenClause).find? (·.kind == "ensures")
  let W := ens.bind fun c ↦ match c.body.splitOn (" " ++ traceMarker ++ " ") with
    | [_, w] => some (trimS w)
    | _ => none
  let E := W.bind fun w ↦ match budgetOf lgc w with
    | .ok (e, _) => some (e.getD "0")
    | .error _ => none
  match E, resourceField lines "synthEps" with
  | some e, some r =>
      if squeeze (unparen e) == squeeze (unparen r) then none
      else some s!"spec `{u}`: bound budget `{clip0 e}` vs resource synthEps `{clip0 r}`"
  | _, _ => none

def duplicates (ns : List String) : List String :=
  (ns.filter fun n ↦ ns.count n > 1).eraseDups

structure Report where
  /-- Artifact blocks compared with a source block. -/
  compared : Nat
  /-- Units with no source spec, whose artifact block has no clause. -/
  bare : List String
  /-- Units with no source spec, whose artifact block is `ensures unspecified within …`. -/
  unspec : List String
  /-- Rows whose bound's synthesis budget is not their `resource` line's `synthEps` (not a P8 rule;
  reported beside it). -/
  budgetNotes : List String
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
  let formals := gadgetFormals art
  unless ag.filter (!isDerived ·) == sg do
    out := out ++ ["the artifact's gadgets (derived twins aside) are not the source's, in order"]
  for n in derived do
    unless sg.contains (baseName n) do
      out := out ++ [s!"derived gadget `{n}` is the twin of no source gadget"]
  for n in sn.eraseDups do
    let target := if n == key then "program" else n
    if n != key && !sg.contains n then
      out := out ++ [s!"source spec `{n}` names neither a gadget nor the program: no artifact spec states it"]
    else unless an.contains target do
      out := out ++ [s!"source spec `{n}` has no artifact spec `{target}` (missing spec)"]
  let mut compared := 0
  let mut bare : List String := []
  let mut unspec : List String := []
  let mut notes : List String := []
  for (u, lines) in ab do
    let A := clausesOf lines
    let lgcU : Option String :=
      if u == "program" then lgc else (formals.lookup u).map (gadgetLtermText u)
    if u != "program" && lgcU.isNone then
      out := out ++ [s!"spec `{u}`: no gadget header gives its formals"]
    if let some n := budgetNote u lgcU A lines then notes := notes ++ [n]
    match sb.lookup (if u == "program" then key else u) with
    | some sl =>
        compared := compared + 1
        out := out ++ checkRow lgcU u (clausesOf sl) A
    | none =>
        match A, lgcU with
        | [], none => bare := bare ++ [u]
        | [], some _ =>
            out := out ++ [s!"spec `{u}`: no clause; every row must state its logical error"]
        | [a], some l =>
            if a.kind == "ensures" && a.binder.isEmpty && a.body.startsWith "unspecified within" then
              let p := "unspecified " ++ traceMarker ++ " "
              if a.body.startsWith p then
                match budgetOf (some l) (after a.body p) with
                | .ok _ => unspec := unspec ++ [u]
                | .error e => out := out ++ [s!"spec `{u}`: {e}"]
              else out := out ++ [s!"spec `{u}`: not `ensures unspecified within ||Tr_anc(.)||_1 <= …`"]
            else out := out ++ [s!"spec `{u}`: the artifact states {A.map (·.kind)}, the source has no such spec"]
        | _, _ =>
            out := out ++ [s!"spec `{u}`: the artifact states {A.map (·.kind)}, the source has no such spec"]
  return ⟨compared, bare, unspec, notes, derived, out⟩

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
        logInfo m!"spec text transport: {art.getString} — {r.compared} spec blocks are the source's up to P8; no source spec: {r.bare}; unspecified rows: {r.unspec}; derived gadgets: {r.derived}; budget notes: {r.budgetNotes}"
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

gadget r(n):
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

spec r:
  requires  0 < n
  assumes   {{ |0⟩_q[0, n) }}
  ensures   {{ |0⟩_q[0, n) }}
  given     c[0, 1) = m
  outcomes  Pr[ c[0, 1) = 0 ] = 1/2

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

gadget r(n):
  frame X q[n]

gadget !rev!g(n):
  frame X q[n]

program[q: n+1, c: n+2]:
  frame X q[n]
"

def lG : String := "pL * NL_g(n) + pT * NT_g(n) + pI * N_I"
def lR : String := "pL * NL_r(n) + pT * NT_r(n) + pI * N_I"
def lP : String := "pL * N_L + pT * N_T + pI * N_I"

def specG : String :=
"
spec g:
  ∀α .
  requires  0 < n
  assumes   {{ Σ z < 2^n . α(z) * |z⟩_q[0, n) }}
  ensures   {{ Σ z < 2^n . α(z) * |z⟩_q[0, n) }}  within ||Tr_anc(.)||_1 <= 2 * (" ++ lG ++ ")
  outcomes  none
  resource   { meas: 0, frame: 1, magicT: 0, synthEps: 0 }
"

def specH : String :=
"
spec h:
  ensures    unspecified  within ||Tr_anc(.)||_1 <= 2 * (pL * NL_h(n) + pT * NT_h(n) + pI * N_I)
  resource   { meas: 0, frame: 1, magicT: 0, synthEps: 0 }
"

def specR : String :=
"
spec r:
  requires  0 < n
  assumes   {{ |0⟩_q[0, n) }}
  ensures   {{ |0⟩_q[0, n) }} given c[0, 1) = m  within ||Tr_anc(.)||_1 <= synthEps[n] + 2 * (" ++ lR ++ ")
  outcomes  Pr[ c[0, 1) = 0 ]  ≥  1/2 - synthEps[n] - (" ++ lR ++ ") ∧ Pr[ c[0, 1) = 0 ]  ≤  1/2 + synthEps[n] + (" ++ lR ++ ")
  resource   { meas: 0, frame: 1, magicT: 0, synthEps: synthEps[n] }
"

def specD : String :=
"
spec !rev!g:
  ensures    unspecified  within ||Tr_anc(.)||_1 <= 2 * (pL * NL_rev_g(n) + pT * NT_rev_g(n) + pI * N_I)
  resource   { meas: 0, frame: 1, magicT: 0, synthEps: 0 }
"

def specP : String :=
"
spec program:
  requires  0 < n
  assumes   {{ |0⟩_q[0, n) }}
  ensures {{ |0⟩_q[0, n) }}  within ||Tr_anc(.)||_1 <= synthEps[n] + 2 * (" ++ lP ++ ")
  outcomes Pr[ c[0, 1) = 0 ]  ≥  1/2 - synthEps[n] - (" ++ lP ++ ") ∧ Pr[ c[0, 1) = 1 ]  ≤  (1 - 1/4) + synthEps[n] + (" ++ lP ++ ")
  resource   { meas: 0, frame: 1, magicT: 0, synthEps: synthEps[n], bound: exact }
"

def good : String := artHead ++ specG ++ specH ++ specR ++ specD ++ specP

/-- The transport holds; `h` and the derived `!rev!g` are the units with no source spec, each with
its `ensures unspecified` row. -/
def accepts (art : String) : Bool :=
  let r := checkText (some ltermText) src art
  r.ok && r.bare == [] && r.unspec == ["h", "!rev!g"] && r.compared == 3 && r.budgetNotes == []

def parsedOk (art : String) : Bool :=
  match checkParsed (some programLterm) src art with
  | .ok [] => true
  | _ => false

def rejects (art : String) : Bool := art != good && !accepts art && !parsedOk art

#guard accepts good
#guard parsedOk good
#guard (gadgetFormals good) == [("g", ["n"]), ("h", ["n"]), ("r", ["n"]), ("!rev!g", ["n"])]

-- (a) One clause edited: a `requires` conjunct, the `ensures` state, the relaxed outcome bound,
-- an outcome left unrelaxed, the bound and the relaxation disagreeing.
#guard rejects (good.replace "requires  0 < n\n  assumes   {{ Σ" "requires  1 < n\n  assumes   {{ Σ")
#guard rejects (good.replace "ensures {{ |0⟩_q[0, n) }}  within" "ensures {{ |1⟩_q[0, n) }}  within")
#guard rejects (good.replace "1/2 - synthEps[n] - (pL * N_L" "3/4 - synthEps[n] - (pL * N_L")
#guard rejects (good.replace "1/2 - synthEps[n] - (pL * N_L" "1/2 - (pL * N_L")
#guard rejects (good.replace "<= synthEps[n] + 2 * (pL * N_L" "<= synthEps[n+1] + 2 * (pL * N_L")
-- A clause dropped, a clause added.  The text check sees a dropped `outcomes none`; the parser
-- reads an absent `outcomes` clause as `none`, so on parsed rows the two blocks are one row.
#guard !accepts (good.replace "  outcomes  none\n" "") && parsedOk (good.replace "  outcomes  none\n" "")
#guard rejects (good.replace "  assumes   {{ Σ z < 2^n . α(z) * |z⟩_q[0, n) }}\n  ensures " "  ensures ")
-- A second `requires` in a block: the text check sees it (the parser keeps one of the two).
#guard !accepts (good.replace specG (specG ++ "  requires  0 < n\n"))
#guard rejects (good.replace specH (specH ++ "  requires  0 < n\n"))

-- (b) A spec missing: the artifact's, or the source's (then the artifact row has no origin).
#guard rejects (artHead ++ specH ++ specR ++ specD ++ specP)
#guard rejects (artHead ++ specG ++ specH ++ specR ++ specD)
#guard !(checkText (some ltermText) (src.replace "spec g:" "spec gOld:") good).ok
#guard !(match checkParsed (some programLterm) (src.replace "spec g:" "spec gOld:") good with | .ok [] => true | _ => false)

-- (c) An extra spec: of no gadget, or a second block for one unit; and blocks out of order.
def specX : String := "\nspec x:\n  requires  0 < n\n  resource   { meas: 0, frame: 0, magicT: 0, synthEps: 0 }\n"
#guard rejects (artHead ++ specG ++ specH ++ specR ++ specD ++ specX ++ specP)
#guard rejects (artHead ++ specG ++ specG ++ specH ++ specR ++ specD ++ specP)
#guard rejects (artHead ++ specH ++ specG ++ specR ++ specD ++ specP)

-- (d) Every row states its own logical error.
-- An old exact gadget row (no suffix) is rejected.
#guard rejects (good.replace ("}}  within ||Tr_anc(.)||_1 <= 2 * (" ++ lG ++ ")") "}}")
-- The gadget row read with the program's term, another gadget's counts, or other formals.
#guard rejects (good.replace ("<= 2 * (" ++ lG ++ ")") ("<= 2 * (" ++ lP ++ ")"))
#guard rejects (good.replace "NL_g(n)" "NL_h(n)")
#guard rejects (good.replace "NL_g(n) + pT * NT_g(n)" "NL_g(m) + pT * NT_g(m)")
-- The sum once (`E + (L)`), and an outcome relaxed by `2 * (L)`.
#guard rejects (good.replace ("<= 2 * (" ++ lG ++ ")") ("<= (" ++ lG ++ ")"))
#guard rejects (good.replace ("<= synthEps[n] + 2 * (" ++ lR) ("<= synthEps[n] + (" ++ lR))
#guard rejects (good.replace "1/2 - synthEps[n] - (pL * N_L" "1/2 - synthEps[n] - 2 * (pL * N_L")
-- An `=` outcome kept as `=`, unrelaxed or relaxed on one side only.
#guard rejects (good.replace ("Pr[ c[0, 1) = 0 ]  ≥  1/2 - synthEps[n] - (" ++ lR ++ ") ∧ Pr[ c[0, 1) = 0 ]  ≤  1/2 + synthEps[n] + (" ++ lR ++ ")") "Pr[ c[0, 1) = 0 ] = 1/2")
#guard rejects (good.replace ("Pr[ c[0, 1) = 0 ]  ≥  1/2 - synthEps[n] - (" ++ lR ++ ") ∧ Pr[ c[0, 1) = 0 ]  ≤  1/2 + synthEps[n] + (" ++ lR ++ ")") ("Pr[ c[0, 1) = 0 ]  =  1/2 - synthEps[n] - (" ++ lR ++ ")"))
#guard rejects (good.replace (" ∧ Pr[ c[0, 1) = 0 ]  ≤  1/2 + synthEps[n] + (" ++ lR ++ ")") "")
-- The `given` changed, or dropped.
#guard rejects (good.replace "given c[0, 1) = m  within" "given c[0, 1) = k  within")
#guard rejects (good.replace " given c[0, 1) = m  within" "  within")
-- The `given` on its own line (the stored, exact form) states the same row.
#guard accepts (good.replace "}} given c[0, 1) = m  within ||Tr_anc(.)||_1 <= synthEps[n] + 2 * (pL * NL_r(n) + pT * NT_r(n) + pI * N_I)"
    "}}  within ||Tr_anc(.)||_1 <= synthEps[n] + 2 * (pL * NL_r(n) + pT * NT_r(n) + pI * N_I)\n  given c[0, 1) = m")
-- A unit with no source spec: no clause, or its count functions under the raw derived name.
#guard rejects (good.replace specH "\nspec h:\n  resource   { meas: 0, frame: 1, magicT: 0, synthEps: 0 }\n")
#guard rejects (good.replace "NL_rev_g(n)" "NL_!rev!g(n)")
#guard rejects (good.replace "NL_rev_g(n)" "NL_g(n)")
-- The bound's budget against the `resource` line: reported, not a P8 mismatch.
#guard (checkText (some ltermText) src (good.replace "synthEps: synthEps[n] }" "synthEps: 0 }")).budgetNotes.length == 1

-- A library: no program body, no program spec; its program row has no clause.
def srcLib : String :=
  (src.replace "program demo[q: n + 1, c: 1]:\n  call g(n)\n" "").replace
    "\nspec demo:\n  requires  0 < n\n  assumes   {{ |0⟩_q[0, n) }}\n  ensures   {{ |0⟩_q[0, n) }}\n  outcomes  Pr[ c[0, 1) = 0 ] ≥ 1/2  ∧  Pr[ c[0, 1) = 1 ] ≤ 1 - 1/4\n" ""
def artLib : String :=
  artHead.replace "program[q: n+1, c: n+2]:\n  frame X q[n]\n" "" ++ specG ++ specH ++ specR ++ specD ++
    "\nspec program:\n  resource   { meas: 0, frame: 0, magicT: 0, synthEps: 0, bound: library-no-entry-point }\n"
#guard srcLib != src && artLib != good
#guard (checkText none srcLib artLib).ok && (checkText none srcLib artLib).bare == ["program"]
#guard (match checkParsed none srcLib artLib with | .ok [] => true | _ => false)
-- …and a program row is required to carry the program's term when there is a program.
#guard !(checkText (some ltermText) srcLib artLib).ok

-- `ltermText` reads as `programLterm`; a gadget's text term reads as `gadgetLterm`.
#guard (match parseExpr {} ltermText with | .ok e => toExpr e == toExpr programLterm | .error _ => false)
#guard (match parseExpr {} (gadgetLtermText "!rev!!ctl!g" ["a", "b"]) with
  | .ok e => toExpr e == toExpr (gadgetLterm "!rev!!ctl!g" ["a", "b"]) | .error _ => false)
#guard gadgetLtermText "!rev!!ctl!g" ["a", "b"] == "pL * NL_rev_ctl_g(a, b) + pT * NT_rev_ctl_g(a, b) + pI * N_I"

-- `=` is two relaxed bounds, with or without a budget; `≠` has no relaxation.
#guard (widenText (some "e") (some "L") "Pr[ c[0, 1) = 0 ] = 1/2") ==
  .ok "Pr[ c[0, 1) = 0 ] ≥ 1/2 - e - (L) ∧ Pr[ c[0, 1) = 0 ] ≤ 1/2 + e + (L)"
#guard (widenText none (some "L") "Pr[ c[0, 1) = 0 ] = 1/2") ==
  .ok "Pr[ c[0, 1) = 0 ] ≥ 1/2 - (L) ∧ Pr[ c[0, 1) = 0 ] ≤ 1/2 + (L)"
#guard !(widenText (some "e") none "Pr[ c[0, 1) = 0 ] ≠ 1/2").isOk
#guard (relax (.var "e") (.prPred .tt .ne (.lit 1))).isNone
#guard (widenText (some "e") none "Pr[ f(c[0, 1), n) ] ≥ 1 - 1/4") == .ok "Pr[ f(c[0, 1), n) ] ≥ (1 - 1/4) - e"

end Test

/-! ## The kernel's side, on a literal -/

namespace Test

def r0 : Row :=
  { unit := "g", binders := [], requires := .tt, assumes := none, ensures := none, given := none,
    outcomes := .prPred .tt .ge (.lit 1), bound := none }

def fs0 : List (String × List String) := [("g", ["n"])]

/-- The transport of one gadget row under a budget: `within e + 2 * L_g`, the outcome relaxed by
`e`, then by `L_g`, the gadget's own term at its formals. -/
theorem transport_literal :
    transportAll none fs0 [r0] [⟨.gadget 0, some (.var "e")⟩]
      = some [("g", some { r0 with
          outcomes := .prPred .tt .ge (.sub (.sub (.lit 1) (.var "e")) (gadgetLterm "g" ["n"])),
          bound := some (.add (.var "e") (.mul (.lit 2) (gadgetLterm "g" ["n"]))) })] := by
  qppm_kernel_rfl

/-- With no budget: `within 2 * L_g`; an `=` bound becomes its two relaxed one-sided bounds. -/
theorem transport_eq :
    transportAll none fs0 [{ r0 with outcomes := .prPred .tt .eq (.lit 1) }] [⟨.gadget 0, none⟩]
      = some [("g", some { r0 with
          outcomes := .and (.prPred .tt .ge (.sub (.lit 1) (gadgetLterm "g" ["n"])))
            (.prPred .tt .le (.add (.lit 1) (gadgetLterm "g" ["n"]))),
          bound := some (.mul (.lit 2) (gadgetLterm "g" ["n"])) })] := by
  qppm_kernel_rfl

/-- A `≠` bound has no transport. -/
theorem transport_refuses_ne :
    transportAll none fs0 [{ r0 with outcomes := .prPred .tt .ne (.lit 1) }]
      [⟨.gadget 0, some (.var "e")⟩] = none := by
  qppm_kernel_rfl

/-- A missing source row, or a gadget with no formals, has no transport. -/
theorem transport_refuses_missing :
    transportAll none fs0 [r0] [⟨.gadget 1, none⟩] = none ∧
      transportAll none [] [r0] [⟨.gadget 0, none⟩] = none := by
  constructor <;> qppm_kernel_rfl

/-- A unit with no source spec: `ensures unspecified within 2 * L_u`; a library's program row has
no clause, and with no program term a program row under a budget has no transport. -/
theorem transport_bare :
    transportAll none [("!rev!g", ["n"])] [] [⟨.bare "!rev!g", none⟩]
        = some [("!rev!g", some (unspecRow "!rev!g" (.mul (.lit 2) (gadgetLterm "!rev!g" ["n"]))))] ∧
      transportAll none [] [] [⟨.bare "program", none⟩] = some [("program", none)] ∧
      transportAll none [] [] [⟨.bare "program", some (.var "e")⟩] = none := by
  refine ⟨?_, ?_, ?_⟩ <;> qppm_kernel_rfl

/-- The derived gadget's count functions are named by its identifier. -/
theorem derived_name :
    gadgetLterm "!rev!g" ["n"] = .add (.add (.mul (.var "pL") (.app "NL_rev_g" [.var "n"]))
      (.mul (.var "pT") (.app "NT_rev_g" [.var "n"]))) (.mul (.var "pI") (.var "N_I")) := by
  qppm_kernel_rfl

/-- The program row under a budget and the program's term: `within e + 2 * l`, outcomes relaxed
by `e`, then by `l`. -/
theorem transport_located :
    transportAll (some (.var "l")) [] [r0] [⟨.program 0, some (.var "e")⟩]
      = some [("program", some { r0 with
          unit := "program"
          outcomes := .prPred .tt .ge (.sub (.sub (.lit 1) (.var "e")) (.var "l"))
          bound := some (.add (.var "e") (.mul (.lit 2) (.var "l"))) })] := by
  qppm_kernel_rfl

/-- A source row used twice, or not at all, is seen. -/
theorem usedOnce_fires :
    usedOnce [⟨.gadget 0, none⟩, ⟨.gadget 0, none⟩] 1 = false ∧
      usedOnce [⟨.bare "h", none⟩] 1 = false ∧ usedOnce [⟨.gadget 0, none⟩] 1 = true := by
  decide

#verify_clean transport_literal
#verify_clean transport_eq
#verify_clean transport_refuses_ne
#verify_clean transport_refuses_missing
#verify_clean transport_bare
#verify_clean derived_name
#verify_clean transport_located
#verify_clean usedOnce_fires
#verify_clean renest_holds

end Test

end FormalRV.Descent.Passes.SpecText
