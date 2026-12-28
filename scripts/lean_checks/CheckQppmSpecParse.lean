/-
Check that the spec blocks of the `.qppm` programs parse and use only names that the file declares.

`SExpr.evalF` reads an undeclared function name as 0, so a block with such a name parses but states
something else than intended. For every spec block of every unit in `corpusUnits` the program parses
the lines as they are stored and again as `semanticLines`. In the second parse it looks for `define`
names and amplitude families that the file's own `define` and `amps` lines do not declare, and it
says which of them the `.prog` source declares. As a control it first reads `Grover` without its
tables, which must give undeclared names.

`semanticLines` removes the suffix `within ||.|| <= …` and not `within ||Tr_anc(.)||_1 <= …`, so a
block with the second suffix does not parse here. The program does not check array parameters, and
it does not check that a specification holds.

Run: lake env lean --run scripts/lean_checks/CheckQppmSpecParse.lean
-/
import FormalRV.QParamPPM.File
import FormalRV.QParamSpec.QParam.QParamParser
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpecPPM.Surface.SpecParse
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.Descent.CoherentPPM
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Parser
open FormalRV.QParamSpec.Core
open FormalRV.QParamSpecPPM.SourceSpecs
open FormalRV.QParamSpecPPM.SpecParse

/-- The units to check: every unit in `corpusUnits`. -/
def corpus : List String := corpusUnits

/-! The name walk `namesOfBlock` and `semanticLines` are those of `SpecParse`. -/

/-! ## §3 The report -/

/-- Why the reader refuses a block. The report counts the refusals by cause. -/
inductive Cause where
  | resourceKey | dotOperator | withinSuffix | other (msg : String)
  deriving Inhabited

def Cause.label : Cause → String
  | .resourceKey => "PPM resource key (`frame`/`magicT`/`synthEps`/`bound`) — §2.1"
  | .dotOperator => "`·` for multiplication — §2.2"
  | .withinSuffix => "`within ||.|| <=` suffix on the ket — §2.3"
  | .other m     => "OTHER: " ++ m

def classify (e : String) : Cause :=
  if (e.splitOn "unknown resource key").length > 1 then .resourceKey
  else if (e.splitOn "·").length > 1 then .dotOperator
  else if (e.splitOn "doubly braced").length > 1 then .withinSuffix
  else .other ((e.take 60).toString)

structure Row where
  file        : String
  unit        : String
  /-- why the reader refuses the stored lines -/
  rawErr      : Option Cause
  /-- why the reader refuses the semantic lines -/
  normErr     : Option String
  hasTriple   : Bool
  /-- applied `define` names that the file does not declare -/
  unboundApps : List String
  /-- amplitude families that no `amps` line of the file declares -/
  unboundAmps : List String

/-- One row per spec block of a unit. `useTable := false` ignores the file's `define` and `amps`
lines. That run is the control: it must find undeclared names. -/
def checkFile (nm : String) (useTable : Bool := true) : IO (List Row) := do
  let txt ← FormalRV.ProgramSource.readText (← resolveQppm nm)
  match Parser.parseFile txt with
  | .error e => return [⟨nm, "<file>", some (.other ((e.take 60).toString)), some "file", false, [], []⟩]
  | .ok f =>
    -- Only the tables of the file itself are used. Another file can define the same name
    -- differently.
    let fAmps := if useTable then f.amps else []
    let fDefs := if useTable then f.defines else []
    let defLines := logicalLines ["define"] fDefs
    let raws := defLines.filterMap (fun l =>
      if l.trim.startsWith "define" then (parseDefineHead l).toOption else none)
    let pcHead : PCtx := { amps := fAmps }
    let (de, pde) := (collectDefines pcHead raws).toOption.getD ([], [])
    let pc : PCtx := { amps := fAmps, pdefs := pde }
    let defNames := de.map Prod.fst
    let mut rows : List Row := []
    for (unit, lines) in f.specs do
      let rawErr := match parseSpecBlock pc unit lines with
                    | .error e => some (classify e)
                    | .ok _    => none
      let parsed := do
        let (outcomeLines, _) ← FormalRV.QParamSpecPPM.OutcomeErrorSurface.read pc lines
        let (sem, _) := semanticLines outcomeLines
        parseSpecBlock pc unit sem
      match parsed with
      | .error e => rows := rows ++ [⟨nm, unit, rawErr, some ((e.take 70).toString), false, [], []⟩]
      | .ok b =>
          let ns := namesOfBlock b
          let triple := b.assumes.isSome && b.ensures.isSome
          -- The undeclared names. `SExpr.evalF` reads an undeclared function name as 0.
          let badApps := ns.apps.filter (fun x => !defNames.contains x)
          let badAmps := ns.amps.filter (fun x => !fAmps.contains x)
          rows := rows ++ [⟨nm, unit, rawErr, none, triple, badApps, badAmps⟩]
    return rows

/-- The `define` names and the `amps` names that the `.prog` source declares. -/
def progTables (nm : String) : IO (List String × List String) := do
  let src ← try SourceLoad.loadProg (← resolveProg nm) catch _ => pure ""
  if src.isEmpty then return ([], [])
  match parseSpecFile src with
  | .error _ => return ([], [])
  | .ok sf   => return (sf.defenv.map Prod.fst |>.eraseDups, sf.amps)

def main : IO Unit := do
  -- Self-test: the name walk must find the calls in each kind of term, and nothing in a term
  -- without calls.
  let eApp   : SExpr := .app "groverProb" [.var "n", .var "k"]
  let eNest  : SExpr := .add (.lit 1) (.mul (.var "n") (.app "hIter" [.lit 2]))
  let eFun   : SExpr := .appFun "grvMark" [.var "s", .var "α"] (.var "x")
  let eDeep  : SExpr := .sum "x" (.pow (.lit 2) (.var "n")) (.app "bit" [.var "x"])
  let kSum   : Ket   := .sum "x" (.lit 4) (.smul (.appFun "l1Update" [.var "s"] (.var "x"))
                                                 (.w (.ketConst false (.one .q (.lit 0)))))
  let checks : List (String × Bool) :=
    [ ("app name found",            (namesE eApp).apps == ["groverProb"])
    , ("nested app found",          (namesE eNest).apps == ["hIter"])
    , ("appFun name found",         (namesE eFun).apps == ["grvMark"])
    , ("app under a Σ binder found",(namesE eDeep).apps == ["bit"])
    , ("app under a Ket Σ found",   (namesK kSum).apps == ["l1Update"])
    , ("amp name found",            (namesE (.amp "α" (.var "x"))).amps == ["α"])
    , ("idx name found",            (namesE (.idx "synthEps" (.lit 1))).idxs == ["synthEps"])
    , ("ampAt found",               (namesK (.ampAt "α" (.lit 0))).amps == ["α"])
    , -- a term without calls gives no names
      ("app-free expression is empty", (namesE (.add (.var "n") (.lit 1))).isEmpty)
    , ("app-free ket is empty",
        (namesK (.w (.tensor (.ketConst false (.one .q (.var "a")))
                             (.ketPlus (.range .q (.lit 0) (.var "n")))))).isEmpty)
    , ("resource column is walked",
        (namesOfBlock { unit := "u", binders := [], requires := .tt, assumes := none
                      , ensures := none, outcomes := .none
                      , resource := [(.meas, .app "f" [])] }).apps == ["f"])
    , ("binder bound is walked",
        (namesOfBlock { unit := "u", binders := [("x", some (.app "g" []))], requires := .tt
                      , assumes := none, ensures := none, outcomes := .none
                      , resource := [] }).apps == ["g"]) ]
  for (nm, ok) in checks do
    if !ok then IO.println s!"[self-test] ⚠ FAILED: {nm}"
  let selfOK := checks.all Prod.snd
  IO.println s!"[self-test] the name walk finds calls and stays quiet on call-free terms: \
{if selfOK then s!"{checks.length}/{checks.length} OK" else "FAILED"}"
  if !selfOK then IO.println "⚠ self-test FAILED — not reporting"; return

  -- Control: `Grover` read without its tables must have undeclared names.
  let ctlOff ← checkFile "Grover" (useTable := false)
  let ctlOn  ← checkFile "Grover" (useTable := true)
  let gapOff := (ctlOff.filter (fun r => !(r.unboundApps ++ r.unboundAmps).isEmpty)).length
  let gapOn  := (ctlOn.filter  (fun r => !(r.unboundApps ++ r.unboundAmps).isEmpty)).length
  IO.println s!"[control] Grover with its `define`/`amps` table SUPPRESSED: \
{gapOff} blocks unresolved (must be > 0)"
  IO.println s!"[control] Grover with its table CARRIED:                   \
{gapOn} blocks unresolved"
  if gapOff == 0 then
    IO.println "⚠⚠ CONTROL DID NOT FIRE — the unresolved-name filter is dead. Not reporting."
    return
  IO.println ""

  let mut totalBlocks := 0
  let mut rawParsed := 0
  let mut totalParsed := 0
  let mut totalTriples := 0
  let mut triplesClean := 0     -- all names are declared in the file
  let mut triplesUnbound := 0   -- some name is not declared in the file
  let mut allUnbound : List String := []
  let mut recoverable : List String := []   -- not in the file, but in the `.prog`
  let mut orphan : List String := []        -- neither in the file nor in the `.prog`
  let mut causes : List String := []
  let mut normFails : List Row := []
  for nm in corpus do
    let (pdefs, pamps) ← progTables nm
    let rows ← checkFile nm
    let mut nParsed := 0; let mut nTrip := 0; let mut nBad := 0
    for r in rows do
      totalBlocks := totalBlocks + 1
      match r.rawErr with
      | some c => causes := causes ++ [c.label]
      | none   => rawParsed := rawParsed + 1
      match r.normErr with
      | some _ => normFails := normFails ++ [r]
      | none =>
        nParsed := nParsed + 1; totalParsed := totalParsed + 1
        if r.hasTriple then
          nTrip := nTrip + 1; totalTriples := totalTriples + 1
          let bad := r.unboundApps ++ r.unboundAmps
          if bad.isEmpty then triplesClean := triplesClean + 1
          else
            nBad := nBad + 1; triplesUnbound := triplesUnbound + 1
            allUnbound := allUnbound ++ bad
            for x in r.unboundApps do
              if pdefs.contains x then recoverable := recoverable ++ [x]
              else orphan := orphan ++ [x]
            for x in r.unboundAmps do
              if pamps.contains x then recoverable := recoverable ++ [x]
              else orphan := orphan ++ [x]
    let mark := if nBad == 0 && nParsed == rows.length then "OK  " else "GAP "
    IO.println s!"  {mark}  {nm}: {rows.length} blocks, {nParsed} parse as semantic lines, \
{nTrip} with a triple, {nBad} of those would read a `define` call as 0"
  IO.println ""
  IO.println "═══ (1) THE READER, RUN RAW ON THE ARTIFACT'S OWN LINES ═══"
  IO.println s!"  {rawParsed}/{totalBlocks} spec blocks are accepted by \
`QParamParser.parseSpecBlock` as written."
  IO.println "  The reader is given exactly the `(unit, lines)` pair `QppmFile.specs` stores; a refusal"
  IO.println "  below is its verdict on a block as the artifact stores it."
  IO.println "  Refusals by cause:"
  for c in causes.eraseDups do
    IO.println s!"      {(causes.filter (· == c)).length}  {c}"
  IO.println ""
  IO.println "═══ (2) THE SAME BLOCKS, FED AS SEMANTIC LINES (§2's three normalisations) ═══"
  IO.println s!"  {totalParsed}/{totalBlocks} parse."
  if !normFails.isEmpty then
    IO.println s!"  ⚠ {normFails.length} STILL REFUSED — these need real work, not normalisation:"
    for r in normFails.take 20 do
      IO.println s!"      {r.file} / {r.unit}: {r.normErr.getD ""}"
  IO.println ""
  IO.println "═══ (3) WOULD THE PARSE MEAN ANYTHING? ═══"
  -- Without a parsed block there is nothing to count.
  if totalParsed == 0 then
    IO.println "  ⛔ NOT MEASURABLE — no block parsed, so there is no denominator and no verdict."
    IO.println "     Fix (1) before reading anything below as a number."
    return
  IO.println s!"  Of the {totalTriples} parsed blocks carrying a full assumes+ensures triple:"
  IO.println s!"      {triplesClean} resolve EVERY name they mention against the artifact's own \
`amps`/`define` table;"
  IO.println s!"      {triplesUnbound} mention at least one name the artifact cannot resolve — \
each of those denotes 0."
  IO.println ""
  if triplesUnbound != 0 then
    let ru := recoverable.eraseDups
    let ou := orphan.eraseDups
    IO.println s!"  THE UNRESOLVED NAMES ({allUnbound.eraseDups.length} distinct):"
    IO.println s!"    {ru.length} ARE declared by the `.prog` the artifact was compiled from — so the"
    IO.println s!"      information exists and simply does not ride across:"
    IO.println s!"        {ru.take 24}"
    if !ou.isEmpty then
      IO.println s!"    ⚠ {ou.length} are NOT declared by the source either — a `.prog` defect, not \
a transfer gap:"
      IO.println s!"        {ou.take 24}"
    IO.println ""
  if triplesUnbound == 0 then
    IO.println s!"NO MEANING GAP across {totalTriples} triples — every name resolves against the \
artifact alone."
  else
    IO.println s!"⇒ ⚠⚠ PARSING A `.qppm` SPEC AGAINST THE ARTIFACT ALONE IS VACUOUS FOR \
{triplesUnbound} OF {totalTriples} TRIPLES."
    IO.println   "   `SExpr.evalF`'s `.app` arm is `| none => 0`, so `ensures {{ Σ x . l1Update(…)(x) * … }}`"
    IO.println   "   would denote the ZERO VECTOR and the obligation would be a claim about annihilation."
    IO.println   "   The spec text equals the `.prog`'s (`CheckQppmClauseTransfer`), so no text-level check"
    IO.println   "   can see this: these names resolve only if the artifact carries the `define` table and"
    IO.println   "   the `amps` line, as it carries `params`."
