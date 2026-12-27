import FormalRV.QParamSpecPPM.CompilationClauses.CheckedCompilation
import FormalRV.QParamSpecPPM.Semantics.ApproximateOutcomes
import FormalRV.QParamSpecPPM.Resources.ResourceColumn
import FormalRV.QParamSpecPPM.Resources.AuthoredResourceColumn

/-!
# Same-file bodies and proof obligations

The two commands in this module reflect one selected body together with its own specification,
definitions, compilation checks, outcome budget, and complete resource column. Gadget selection
is explicit; program selection means the unique nameless program and `spec program:` row.
Missing or ambiguous declarations are errors. In particular a library's default `nop` is never
accepted as a program, and the file parser's last-spec resource field is never consulted.

The trust boundary is the existing parser and `ToExpr` reflection, as in `FromQppm` and
`SpecParse`. Parsing supplies data, never correctness proofs. The proof endpoints below pin
existing semantic interpretations to that data; they introduce no new program semantics.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.BoundContract

open Lean Lean.Elab Lean.Elab.Command
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec

/-- Program selection is nameless and cannot accidentally select a gadget called `program`. -/
inductive Selection where
  | gadget (name : String)
  | program
  deriving Repr, DecidableEq, Lean.ToExpr

private inductive Selected where
  | gadget (definition : PPMGadget)
  | program
  deriving Lean.ToExpr

/-- Constructed only by the strict reader. Every projection belongs to the same parsed file. -/
structure Contract (Resource : Type := ResourceColumn.Column) where
  private mk ::
  sourcePath : String
  file : QppmFile
  private selected : Selected
  spec : SpecBlock
  defs : DefEnv
  checks : List CompilationChecks.Check
  outcomeError : Option SExpr
  resource : Resource
  deriving Lean.ToExpr

def Contract.selection {Resource : Type} (c : Contract Resource) : Selection :=
  match c.selected with
  | .gadget g => .gadget g.name
  | .program => .program

def Contract.unit {Resource : Type} (c : Contract Resource) : String :=
  match c.selected with
  | .gadget g => g.name
  | .program => "program"

def Contract.body {Resource : Type} (c : Contract Resource) : QParamPPMAST :=
  match c.selected with
  | .gadget g => g.body
  | .program => c.file.prog

def Contract.params {Resource : Type} (c : Contract Resource) : List String :=
  match c.selected with
  | .gadget g => g.params
  | .program => c.file.params

/-- Lexical splitting only: expressions are still parsed by the shared strict resource reader. -/
private def splitFields (s : String) : Except String (List String) := do
  let mut stack : List Char := []
  let mut fields : List String := []
  let mut current := ""
  for ch in s.toList do
    if ch == ',' && stack.isEmpty then
      if current.trimAscii.toString.isEmpty then throw "empty resource field"
      fields := fields ++ [current.trimAscii.toString]
      current := ""
    else
      if ch == '(' then stack := ')' :: stack
      else if ch == '[' then stack := ']' :: stack
      else if ch == '{' then stack := '}' :: stack
      else if ch == ')' || ch == ']' || ch == '}' then
        match stack with
        | expected :: rest =>
            if ch != expected then throw "mismatched resource delimiter"
            stack := rest
        | [] => throw "unexpected resource closing delimiter"
      current := current.push ch
  if !stack.isEmpty then throw "unclosed resource delimiter"
  if current.trimAscii.toString.isEmpty then throw "empty resource field"
  return fields ++ [current.trimAscii.toString]

/-- Read only the selected row, retaining multiline fields and rejecting malformed entries. -/
def resourceFieldsOf (f : QppmFile) (unit : String) :
    Except String (List (String × String)) := do
  let [(_, lines)] := f.specs.filter (fun row => row.1 == unit)
    | throw s!"expected exactly one `spec {unit}:` block"
  let heads := Parser.specKeywords ++ ["∀", "∃", "verify"]
  let rows := (Parser.logicalLines heads lines).filter
    (fun line => line.trimAscii.toString.startsWith "resource")
  let [line] := rows | throw s!"expected exactly one resource column in `spec {unit}:`"
  let body := ((line.trimAscii.toString.drop 8).toString).trimAscii.toString
  if !(body.startsWith "{" && body.endsWith "}") then
    throw "expected resource { key: expression, ... }"
  let entries ← splitFields (((body.drop 1).toString.dropEnd 1).toString)
  let fields ← entries.mapM fun entry => do
    let [key, value] := entry.splitOn ":" | throw s!"malformed resource field `{entry}`"
    let key := key.trimAscii.toString
    let value := value.trimAscii.toString
    if key.isEmpty || value.isEmpty then throw s!"empty resource key or value in `{entry}`"
    pure (key, value)
  pure fields

def resourceOf (f : QppmFile) (unit : String) : Except String ResourceColumn.Column := do
  ResourceColumn.parseFields (← SpecParse.pctxOf f) (← resourceFieldsOf f unit)

def authoredResourceOf (f : QppmFile) (unit : String) (de : DefEnv) :
    Except String AuthoredResourceColumn.Column := do
  let column ← AuthoredResourceColumn.parseFields (← SpecParse.pctxOf f)
    (← resourceFieldsOf f unit)
  let missing := column.unresolved f de
  if !missing.isEmpty then
    throw s!"resource column has unresolved definitions {missing.apps} or amplitudes {missing.amps}"
  pure column

/-- The source structure is checked once before a row or whole-file selection. -/
private def readSurface (src : String) : Except String (QppmFile × Nat) := do
  let f ← FormalRV.QParamPPM.Parser.parseFile src
  let names := f.gadgets.map (·.name)
  if names.eraseDups.length != names.length then throw "duplicate gadget declaration"
  if names.contains "program" then throw "a gadget cannot use the reserved name `program`"
  let programs := (FormalRV.QParamPPM.Parser.layout src).filter
    (fun (_, indent, line) => indent == 0 && line.startsWith "program[")
  if programs.length > 1 then throw "duplicate program declaration"
  return (f, programs.length)

private def select (f : QppmFile) (programs : Nat) (selection : Selection) :
    Except String Selected := do
  match selection with
  | .gadget name =>
      if name == "program" then throw "`program` is reserved for nameless program selection"
      let [g] := f.gadgets.filter (fun g => g.name == name)
        | throw s!"expected exactly one gadget `{name}`"
      pure (Selected.gadget g)
  | .program =>
      if programs != 1 then throw "expected exactly one explicit program declaration"
      pure Selected.program

private def checkRows (f : QppmFile) (programs : Nat) : Except String Unit := do
  let specNames := f.specs.map Prod.fst
  if specNames.eraseDups.length != specNames.length then
    throw "duplicate specification declaration"
  for name in specNames do
    if name == "program" then
      if programs != 1 then throw "orphan `spec program:` without an explicit program"
    else if !f.gadgets.any (fun g => g.name == name) then
      throw s!"orphan `spec {name}:` without a gadget declaration"

private def authoredPreparedResourceOf (prepared : SpecParse.PreparedFile) (unit : String) :
    Except String AuthoredResourceColumn.Column := do
  let column ← AuthoredResourceColumn.parseFields prepared.context
    (← resourceFieldsOf prepared.file unit)
  let missing := column.unresolved prepared.file prepared.defs
  if !missing.isEmpty then
    throw s!"resource column has unresolved definitions {missing.apps} or amplitudes {missing.amps}"
  pure column

private def bindPrepared {Resource : Type}
    (readResource : SpecParse.PreparedFile → String → Except String Resource)
    (path src : String) (prepared : SpecParse.PreparedFile) (programs : Nat)
    (selected : Selected) : Except String (Contract Resource) := do
  let unit := match selected with
    | .gadget g => g.name
    | .program => "program"
  let (spec, defs, checks, outcomeError) ←
    SpecParse.checkedBlockWithOutcomePrepared prepared unit
  let spec ← match selected with
    | .gadget _ => pure spec
    | .program => do
        let some width := Parser.parseQWidth prepared.context unit (src.splitOn "\n")
          | throw "cannot read the explicit program record base from its q: header"
        pure { spec with qWidth := some width }
  let resource ← readResource prepared unit
  checkRows prepared.file programs
  return ⟨path, prepared.file, selected, spec, defs, checks, outcomeError, resource⟩

private def parsePreparedWith {Resource : Type}
    (readResource : SpecParse.PreparedFile → String → Except String Resource)
    (path src : String) (selection : Selection) : Except String (Contract Resource) := do
  let (f, programs) ← readSurface src
  let selected ← select f programs selection
  let unit := match selected with | .gadget g => g.name | .program => "program"
  if (f.specs.filter (fun s => s.1 == unit)).length != 1 then
    throw s!"expected exactly one `spec {unit}:` block"
  bindPrepared readResource path src (← SpecParse.prepareFile f) programs selected

/-- Legacy resource-reader customization, with the same explicit body selection and checks. -/
def parseWith {Resource : Type}
    (readResource : QppmFile → String → DefEnv → Except String Resource)
    (path src : String) (selection : Selection) : Except String (Contract Resource) :=
  parsePreparedWith (fun prepared unit => readResource prepared.file unit prepared.defs)
    path src selection

def parse (path src : String) (selection : Selection) : Except String Contract :=
  parsePreparedWith (fun prepared unit => do
    ResourceColumn.parseFields prepared.context (← resourceFieldsOf prepared.file unit))
    path src selection

abbrev AuthoredContract := Contract AuthoredResourceColumn.Column

private structure BoundRow (Resource : Type) where
  selected : Selected
  spec : SpecBlock
  checks : List CompilationChecks.Check
  outcomeError : Option SExpr
  resource : Resource
  deriving Lean.ToExpr

/-- A strict file bundle shares its parsed file and definition environment across every row. -/
structure Bundle (Resource : Type) where
  private mk ::
  sourcePath : String
  file : QppmFile
  defs : DefEnv
  private rows : List (BoundRow Resource)
  deriving Lean.ToExpr

def Bundle.contracts {Resource : Type} (b : Bundle Resource) : List (Contract Resource) :=
  b.rows.map fun r ↦
    ⟨b.sourcePath, b.file, r.selected, r.spec, b.defs, r.checks, r.outcomeError, r.resource⟩

def Bundle.select? {Resource : Type} (b : Bundle Resource) (s : Selection) :
    Option (Contract Resource) :=
  b.contracts.find? (fun c ↦ c.selection == s)

/-- Selection requires evidence that this exact named row exists; there is no fallback body. -/
def Bundle.get {Resource : Type} (b : Bundle Resource) (s : Selection)
    (h : (b.select? s).isSome) : Contract Resource :=
  (b.select? s).get h

theorem Bundle.get_mem {Resource : Type} (b : Bundle Resource) (s : Selection)
    (h : (b.select? s).isSome) : b.get s h ∈ b.contracts :=
  List.get_find?_mem h

theorem Bundle.get_selection {Resource : Type} (b : Bundle Resource) (s : Selection)
    (h : (b.select? s).isSome) : (b.get s h).selection = s := by
  have he : b.contracts.find? (fun c ↦ c.selection == s) = some (b.get s h) :=
    (Option.some_get h).symm
  have hp := List.find?_some he
  simpa only [beq_iff_eq] using! hp

theorem Bundle.get_defs {Resource : Type} (b : Bundle Resource) (s : Selection)
    (h : (b.select? s).isSome) : (b.get s h).defs = b.defs := by
  obtain ⟨r, _, he⟩ := List.mem_map.mp (b.get_mem s h)
  exact congrArg Contract.defs he.symm

abbrev AuthoredBundle := Bundle AuthoredResourceColumn.Column

def parseAuthored (path src : String) (selection : Selection) : Except String AuthoredContract :=
  parsePreparedWith authoredPreparedResourceOf path src selection

/-- Bind every actual gadget and explicit program after one source/definition parse.
Every row passes the same strict core as individually selected contracts. -/
def parseAuthoredBundle (path src : String) : Except String AuthoredBundle := do
  let (f, programs) ← readSurface src
  let prepared ← SpecParse.prepareFile f
  let selections := f.gadgets.map Selected.gadget ++
    (if programs == 1 then [Selected.program] else [])
  let contracts ← selections.mapM (bindPrepared authoredPreparedResourceOf path src prepared programs)
  checkRows f programs
  return ⟨path, f, prepared.defs, contracts.map fun c ↦
    ⟨c.selected, c.spec, c.checks, c.outcomeError, c.resource⟩⟩

def parseAllAuthored (path src : String) : Except String (List AuthoredContract) := do
  return (← parseAuthoredBundle path src).contracts

/-- A program's classical record base is fixed by its own header. Gadgets use the calling
context because the current gadget header declares parameters but no standalone register width. -/
def RecordBaseBound {Resource : Type} (c : Contract Resource)
    (env : VarEnv) (arrays : ArrEnv) (context : Ctx) : Prop :=
  match c.selection with
  | .program => context.rbase = c.file.qubits.eval env arrays
  | .gadget _ => True

private noncomputable def outcomeWithin (de : DefEnv) (fuel : Nat) (context : Ctx)
    (dataEnd : Nat) : Outcomes → Prop
  | .none => True
  | .prCmp band _ _ _ => ∀ w ∈ band.wires de fuel context, w < dataEnd
  | .prPred pred _ _ =>
      ∀ j < Meaning.eventWidth de fuel context pred, context.recBase + j < dataEnd
  | .and a b => outcomeWithin de fuel context dataEnd a ∧ outcomeWithin de fuel context dataEnd b

/-- Program placement is its parsed quantum plus classical width. A gadget's caller placement
must contain every named pre/post wire, classical assertion band, and outcome readout. -/
noncomputable def DataEndBound {Resource : Type} (c : Contract Resource) (fuel : Nat)
    (env : VarEnv) (arrays : ArrEnv) (context : Ctx) (dataEnd : GExpr) : Prop :=
  match c.selection with
  | .program => dataEnd.eval env arrays =
      c.file.qubits.eval env arrays + c.file.cwidth.eval env arrays
  | .gadget _ => underBinders c.defs fuel c.spec.binders context fun bound ↦
      (∀ a ∈ [c.spec.assumes, c.spec.ensures].filterMap id,
        ∀ w ∈ a.wires c.defs fuel bound ++
          a.creg.flatMap (fun entry ↦ entry.1.wires c.defs fuel bound),
          w < dataEnd.eval env arrays) ∧
      outcomeWithin c.defs fuel bound (dataEnd.eval env arrays) c.spec.outcomes

/-- Placement is checked at every environment admitted by the selected parsed precondition. -/
noncomputable def DataEndBoundUnder {Resource : Type} (c : Contract Resource) (fuel : Nat)
    (dataEnd : GExpr) : Prop :=
  ∀ dim env arrays context, ApproximateObligation.ContextFor dim env arrays context →
    c.spec.pre c.defs fuel context → DataEndBound c fuel env arrays context dataEnd

theorem DataEndBound.program_eq {Resource : Type} {c : Contract Resource} {fuel : Nat}
    {env : VarEnv} {arrays : ArrEnv} {context : Ctx} {dataEnd : GExpr}
    (hs : c.selection = .program) (h : DataEndBound c fuel env arrays context dataEnd) :
    dataEnd.eval env arrays = c.file.qubits.eval env arrays + c.file.cwidth.eval env arrays := by
  simpa only [DataEndBound, hs] using! h

/-- A program's logical register is its own parsed header. A gadget's caller-supplied logical
width must cover its complete parsed quantum, classical, and outcome footprint. -/
noncomputable def SourceWidthBound {Resource : Type} (c : Contract Resource) (fuel : Nat)
    (env : VarEnv) (arrays : ArrEnv) (context : Ctx) (width : Nat) : Prop :=
  DataEndBound c fuel env arrays context (.lit width)

/-- All source directives retain their existing fixed meanings, attached to this body and row. -/
structure CompilationVerified {Resource : Type} {dim : Nat} (c : Contract Resource)
    (w : CheckedCompilation.Witness dim) :
    Prop where
  target_eq : w.target = c.body
  spec_eq : w.targetSpec = c.spec
  defs_eq : w.defs = c.defs
  gadgets_eq : w.rawGadgets = c.file.gadgets
  record_base : RecordBaseBound c w.env w.arrays w.context
  source_width : SourceWidthBound c w.specFuel w.env w.arrays w.context w.logicalWidth.val
  compilation : CheckedCompilation.Verified w c.checks

/-- Resource correctness is a separate obligation for the actual successful scoped expansion.
Placement is tied to this selected file's header or gadget footprint.
The current shared `Correct` meaning specializes to exact instructions (`synthEps = 0`). -/
noncomputable def ResourceObligation (c : Contract) (depth : Nat) (expanded : QParamPPMAST)
    (ancWidth dataEnd : GExpr) : Prop :=
  ScopedCalls.inlineCallsScoped c.file.gadgets depth c.body = some (expanded, ancWidth) ∧
    ResourceColumn.Correct c.resource expanded ancWidth dataEnd ∧
    ∀ fuel, DataEndBoundUnder c fuel dataEnd

/-- The same exact-instruction obligation, guarded by this selected row's parsed precondition. -/
noncomputable def ResourceObligationUnder (c : Contract) (fuel depth : Nat)
    (expanded : QParamPPMAST) (ancWidth dataEnd : GExpr) : Prop :=
  ScopedCalls.inlineCallsScoped c.file.gadgets depth c.body = some (expanded, ancWidth) ∧
    ResourceColumn.CorrectUnder c.resource c.spec c.defs fuel expanded ancWidth dataEnd ∧
    DataEndBoundUnder c fuel dataEnd

/-- Authored sums and definitions are interpreted in the same selected context and fuel. -/
noncomputable def AuthoredResourceObligationUnder (c : AuthoredContract) (fuel depth : Nat)
    (expanded : QParamPPMAST) (ancWidth dataEnd : GExpr) : Prop :=
  ScopedCalls.inlineCallsScoped c.file.gadgets depth c.body = some (expanded, ancWidth) ∧
    AuthoredResourceColumn.CorrectUnder c.resource c.spec c.defs fuel expanded ancWidth dataEnd ∧
    DataEndBoundUnder c fuel dataEnd

/-- Pending requests must first be resolved by the very policy used by compilation.
Successful resolution alone is not its resource or quantum-correctness certificate. -/
noncomputable def ResolvedAuthoredResourceObligationUnder {dim : Nat} (c : AuthoredContract)
    (w : CheckedCompilation.Witness dim) (depth : Nat) (expanded : QParamPPMAST)
    (ancWidth dataEnd : GExpr) : Prop :=
  ∃ gadgets body,
    Synthesis.resolveGadgets w.policy c.file.gadgets = some gadgets ∧
    Synthesis.resolve w.policy c.body = some body ∧
    ScopedCalls.inlineCallsScoped gadgets depth body = some (expanded, ancWidth) ∧
    AuthoredResourceColumn.CorrectUnder c.resource c.spec c.defs w.specFuel
      expanded ancWidth dataEnd ∧ DataEndBoundUnder c w.specFuel dataEnd

/-- Admission at one explicitly bound source context. This does not discharge the universal
`CorrectUnder` obligation. Pending instructions are resolved by the compilation witness's own
policy, and both the complete source footprint and the physical reservation are checked. -/
structure AuthoredResourceVerifiedAt {dim : Nat} (c : AuthoredContract)
    (w : CheckedCompilation.Witness dim) (depth : Nat) (expanded : QParamPPMAST)
    (ancWidth dataEnd : GExpr) : Prop where
  context_bound : ApproximateObligation.ContextFor w.logicalWidth.val w.env w.arrays w.context
  requires : c.spec.pre c.defs w.specFuel w.context
  source_width : SourceWidthBound c w.specFuel w.env w.arrays w.context w.logicalWidth.val
  data_end : DataEndBound c w.specFuel w.env w.arrays w.context dataEnd
  resolved_expansion : ∃ gadgets body,
    Synthesis.resolveGadgets w.policy c.file.gadgets = some gadgets ∧
    Synthesis.resolve w.policy c.body = some body ∧
    ScopedCalls.inlineCallsScoped gadgets depth body = some (expanded, ancWidth)
  upper : c.resource.bound = .upper
  supported : ResourceUsage.supported expanded = true
  error_matches : AuthoredResourceColumn.ErrorBoundMatches c.resource c.spec
  column : AuthoredResourceColumn.CorrectAt c.resource c.defs w.specFuel w.context
    expanded ancWidth dataEnd w.env w.arrays
  allocation : w.ancBase.eval w.env w.arrays = dataEnd.eval w.env w.arrays ∧
    w.recordBase.eval w.env w.arrays =
      dataEnd.eval w.env w.arrays + ancWidth.eval w.env w.arrays ∧
    w.measurementAnc.eval w.env w.arrays = dataEnd.eval w.env w.arrays +
      ancWidth.eval w.env w.arrays + (ToCirc.mWidth expanded).eval w.env w.arrays
  embedding_fits : toN (SExpr.evalF c.defs w.specFuel w.context c.resource.embedding) ≤ dim

theorem AuthoredResourceVerifiedAt.execution_cost {dim : Nat} {c : AuthoredContract}
    {w : CheckedCompilation.Witness dim} {depth : Nat} {expanded : QParamPPMAST}
    {ancWidth dataEnd : GExpr}
    (h : AuthoredResourceVerifiedAt c w depth expanded ancWidth dataEnd)
    (choose : List Nat → Bool) :
    (ResourceUsage.costAt false choose w.env w.arrays expanded).LE
      (c.resource.cost c.defs w.specFuel w.context) := by
  rw [← h.column.reserved_eq]
  exact ResourceUsage.execution_le_reserved expanded w.env w.arrays choose

theorem AuthoredResourceVerifiedAt.layout_fits {dim : Nat} {c : AuthoredContract}
    {w : CheckedCompilation.Witness dim} {depth : Nat} {expanded : QParamPPMAST}
    {ancWidth dataEnd : GExpr}
    (h : AuthoredResourceVerifiedAt c w depth expanded ancWidth dataEnd) :
    (ResourceColumn.Layout.mk (dataEnd.eval w.env w.arrays)
      (ancWidth.eval w.env w.arrays) ((ToCirc.mWidth expanded).eval w.env w.arrays)).width
      ≤ dim := by
  have he := h.column.2.2.2.2.2.2
  simpa only [he, toN, toI_natCast, Int.toNat_natCast, ResourceColumn.Layout.width,
    ResourceColumn.Layout.parityWire] using! h.embedding_fits

/-- Universal resource verification specializes to a concrete admitted source and allocation. -/
theorem CompilationVerified.authored_resources_at {dim : Nat} {c : AuthoredContract}
    {w : CheckedCompilation.Witness dim} (h : CompilationVerified c w)
    {depth : Nat} {expanded : QParamPPMAST} {ancWidth dataEnd : GExpr}
    (hr : ResolvedAuthoredResourceObligationUnder c w depth expanded ancWidth dataEnd)
    (hp : c.spec.pre c.defs w.specFuel w.context)
    (ha : w.ancBase.eval w.env w.arrays = dataEnd.eval w.env w.arrays ∧
      w.recordBase.eval w.env w.arrays =
        dataEnd.eval w.env w.arrays + ancWidth.eval w.env w.arrays ∧
      w.measurementAnc.eval w.env w.arrays = dataEnd.eval w.env w.arrays +
        ancWidth.eval w.env w.arrays + (ToCirc.mWidth expanded).eval w.env w.arrays)
    (hfit : toN (SExpr.evalF c.defs w.specFuel w.context c.resource.embedding) ≤ dim) :
    AuthoredResourceVerifiedAt c w depth expanded ancWidth dataEnd := by
  obtain ⟨gadgets, body, hg, hb, he, hc, hd⟩ := hr
  have hctx := (h.compilation.get .parameterBindings).1
  exact ⟨hctx, hp, h.source_width,
    hd w.logicalWidth.val w.env w.arrays w.context hctx hp, ⟨gadgets, body, hg, hb, he⟩,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2 _ _ _ _ hctx hp, ha, hfit⟩

theorem ResourceObligation.toUnder {c : Contract} {depth : Nat} {expanded : QParamPPMAST}
    {ancWidth dataEnd : GExpr} (h : ResourceObligation c depth expanded ancWidth dataEnd)
    (fuel : Nat) : ResourceObligationUnder c fuel depth expanded ancWidth dataEnd :=
  ⟨h.1, h.2.1.toCorrectUnder c.spec c.defs fuel, h.2.2 fuel⟩

/-- Resource execution consumes the same parsed precondition and parameter bindings. -/
theorem CompilationVerified.resource_cost {dim : Nat} {c : Contract}
    {w : CheckedCompilation.Witness dim} (h : CompilationVerified c w)
    {depth : Nat} {expanded : QParamPPMAST} {ancWidth dataEnd : GExpr}
    (hr : ResourceObligationUnder c w.specFuel depth expanded ancWidth dataEnd)
    (hpre : c.spec.pre c.defs w.specFuel w.context) (choose : List Nat → Bool) :
    (ResourceUsage.costAt false choose w.env w.arrays expanded).LE
      (c.resource.cost w.env w.arrays) := by
  exact hr.2.1.execution_cost w.logicalWidth.val w.env w.arrays w.context
    (h.compilation.get .parameterBindings).1 hpre choose

theorem CompilationVerified.authored_resource_cost {dim : Nat} {c : AuthoredContract}
    {w : CheckedCompilation.Witness dim} (h : CompilationVerified c w)
    {depth : Nat} {expanded : QParamPPMAST} {ancWidth dataEnd : GExpr}
    (hr : AuthoredResourceObligationUnder c w.specFuel depth expanded ancWidth dataEnd)
    (hpre : c.spec.pre c.defs w.specFuel w.context) (choose : List Nat → Bool) :
    (ResourceUsage.costAt false choose w.env w.arrays expanded).LE
      (c.resource.cost c.defs w.specFuel w.context) := by
  exact hr.2.1.execution_cost w.logicalWidth.val w.env w.arrays w.context
    (h.compilation.get .parameterBindings).1 hpre choose

theorem CompilationVerified.resolved_authored_resource_cost {dim : Nat}
    {c : AuthoredContract} {w : CheckedCompilation.Witness dim} (h : CompilationVerified c w)
    {depth : Nat} {expanded : QParamPPMAST} {ancWidth dataEnd : GExpr}
    (hr : ResolvedAuthoredResourceObligationUnder c w depth expanded ancWidth dataEnd)
    (hpre : c.spec.pre c.defs w.specFuel w.context) (choose : List Nat → Bool) :
    (ResourceUsage.costAt false choose w.env w.arrays expanded).LE
      (c.resource.cost c.defs w.specFuel w.context) := by
  obtain ⟨_, _, _, _, _, correct, _⟩ := hr
  exact correct.execution_cost w.logicalWidth.val w.env w.arrays w.context
    (h.compilation.get .parameterBindings).1 hpre choose

/-- Interpret the selected outcome row on the denotation of the selected body. Successful
execution is obtained from compilation verification, not assumed by the parser. -/
noncomputable def OutcomeObligation {Resource : Type} {dim : Nat} (c : Contract Resource)
    (w : CheckedCompilation.Witness dim) : Prop :=
  ∀ actual : BaseCom dim,
    Synthesis.denote w.policy c.file.gadgets w.targetFuel w.arrays dim
      w.ancBase w.recordBase w.measurementAnc w.env c.body = some actual →
    ApproximateOutcomes.approxSpecOutcomesOf c.spec c.outcomeError c.defs
      w.specFuel w.context dim actual

/-- Compilation correctness cannot be detached from the selected body and specification. -/
theorem CompilationVerified.sound {Resource : Type} {dim : Nat} {c : Contract Resource}
    {w : CheckedCompilation.Witness dim} (h : CompilationVerified c w) :
    Circ.toQParamPPMAST w.source = some c.body ∧
      (FormalRV.QParam.elabAt w.sourceGadgets w.arrays w.sourceFuel w.env w.source).toBaseCom
        w.arrays dim w.env 0 = some w.sourceModel ∧
      ∃ actual : BaseCom dim,
        Synthesis.denote w.policy c.file.gadgets w.targetFuel w.arrays dim
          w.ancBase w.recordBase w.measurementAnc w.env c.body = some actual ∧
        ApproximateSpec.approxSpecTriple c.spec c.defs w.specFuel w.context dim actual := by
  simpa only [h.target_eq, h.spec_eq, h.defs_eq, h.gadgets_eq] using! h.compilation.sound

/-- Both quantum and outcome claims refer to the same successfully compiled execution. -/
theorem CompilationVerified.with_outcomes {Resource : Type} {dim : Nat} {c : Contract Resource}
    {w : CheckedCompilation.Witness dim} (h : CompilationVerified c w)
    (ho : OutcomeObligation c w) :
    ∃ actual : BaseCom dim,
      Synthesis.denote w.policy c.file.gadgets w.targetFuel w.arrays dim
        w.ancBase w.recordBase w.measurementAnc w.env c.body = some actual ∧
      ApproximateSpec.approxSpecTriple c.spec c.defs w.specFuel w.context dim actual ∧
      ApproximateOutcomes.approxSpecOutcomesOf c.spec c.outcomeError c.defs
        w.specFuel w.context dim actual := by
  obtain ⟨actual, hd, hs⟩ := h.sound.2.2
  exact ⟨actual, hd, hs, ho actual hd⟩

private def declareContract (name : Name) (path : String) (selection : Selection) :
    CommandElabM Unit := do
  let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg path)
  let value ← match parse path src selection with
    | .error e => throwError "{path}: {e}"
    | .ok c => pure c
  let fullName := (← getCurrNamespace) ++ name
  liftTermElabM do
    Lean.addAndCompile (.defnDecl {
      name := fullName, levelParams := [],
      type := mkApp (mkConst ``Contract) (mkConst ``ResourceColumn.Column),
      value := toExpr value, hints := .abbrev, safety := .safe })
    Lean.enableRealizationsForConst fullName

private def declareAuthoredContract (name : Name) (path : String) (selection : Selection) :
    CommandElabM Unit := do
  let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg path)
  let value ← match parseAuthored path src selection with
    | .error e => throwError "{path}: {e}"
    | .ok c => pure c
  let fullName := (← getCurrNamespace) ++ name
  liftTermElabM do
    Lean.addAndCompile (.defnDecl {
      name := fullName, levelParams := [],
      type := mkApp (mkConst ``Contract) (mkConst ``AuthoredResourceColumn.Column),
      value := toExpr value, hints := .abbrev, safety := .safe })
    Lean.enableRealizationsForConst fullName

private def declareAuthoredBundle (name : Name) (path : String) : CommandElabM Unit := do
  let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg path)
  let value ← match parseAuthoredBundle path src with
    | .error e => throwError "{path}: {e}"
    | .ok b => pure b
  let fullName := (← getCurrNamespace) ++ name
  liftTermElabM do
    Lean.addAndCompile (.defnDecl {
      name := fullName, levelParams := [],
      type := mkApp (mkConst ``Bundle) (mkConst ``AuthoredResourceColumn.Column),
      value := toExpr value, hints := .abbrev, safety := .safe })
    Lean.enableRealizationsForConst fullName

syntax (name := qppmAuthoredContractsDef)
  "qppm_authored_contracts_def " ident " from " str : command

@[command_elab qppmAuthoredContractsDef]
def elabQppmAuthoredContractsDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_authored_contracts_def $name:ident from $path:str) =>
      declareAuthoredBundle name.getId path.getString
  | _ => throwUnsupportedSyntax

syntax (name := qppmGadgetContractDef)
  "qppm_gadget_contract_def " ident " from " str " for " str : command

@[command_elab qppmGadgetContractDef]
def elabQppmGadgetContractDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_gadget_contract_def $name:ident from $path:str for $unit:str) =>
      declareContract name.getId path.getString (.gadget unit.getString)
  | _ => throwUnsupportedSyntax

syntax (name := qppmProgramContractDef)
  "qppm_program_contract_def " ident " from " str : command

@[command_elab qppmProgramContractDef]
def elabQppmProgramContractDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_program_contract_def $name:ident from $path:str) =>
      declareContract name.getId path.getString .program
  | _ => throwUnsupportedSyntax

syntax (name := qppmAuthoredGadgetContractDef)
  "qppm_authored_gadget_contract_def " ident " from " str " for " str : command

@[command_elab qppmAuthoredGadgetContractDef]
def elabQppmAuthoredGadgetContractDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_authored_gadget_contract_def $name:ident from $path:str for $unit:str) =>
      declareAuthoredContract name.getId path.getString (.gadget unit.getString)
  | _ => throwUnsupportedSyntax

syntax (name := qppmAuthoredProgramContractDef)
  "qppm_authored_program_contract_def " ident " from " str : command

@[command_elab qppmAuthoredProgramContractDef]
def elabQppmAuthoredProgramContractDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_authored_program_contract_def $name:ident from $path:str) =>
      declareAuthoredContract name.getId path.getString .program
  | _ => throwUnsupportedSyntax

#verify_clean CompilationVerified.sound
#verify_clean Bundle.get_mem
#verify_clean Bundle.get_selection
#verify_clean Bundle.get_defs
#verify_clean DataEndBound.program_eq
#verify_clean CompilationVerified.with_outcomes
#verify_clean ResourceObligation.toUnder
#verify_clean CompilationVerified.resource_cost
#verify_clean CompilationVerified.authored_resource_cost
#verify_clean CompilationVerified.resolved_authored_resource_cost
#verify_clean AuthoredResourceVerifiedAt.execution_cost
#verify_clean AuthoredResourceVerifiedAt.layout_fits
#verify_clean CompilationVerified.authored_resources_at

end FormalRV.QParamSpecPPM.BoundContract
