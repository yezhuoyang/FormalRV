/-
  scripts/lean_checks/CheckQppmSpecParse.lean
  ───────────────────────────────
  **CAN A `.qppm`'s OWN SPEC TEXT BECOME AN OBLIGATION — AND WOULD IT MEAN ANYTHING?**

      LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/CheckQppmSpecParse.lean

  ★★ THE PLAN THIS CHECKS.  `QppmFile.specs : List (String × List String)` is RAW TEXT; there is no
  `specTriple` on the PPM side.  The fix is to parse those lines into the `SpecBlock` that
  `QParamMeaning.specTriple` already consumes — and `QParamParser.parseSpecBlock` takes EXACTLY the
  `(unit, lines)` pair the field already stores.  So step one is: does it parse?

  ⚠⚠ AND STEP TWO IS THE ONE THAT MATTERS, BECAUSE PARSING IS NOT MEANING.  `SExpr.evalF`'s `.app`
  arm is `| none => 0` (`QParamExpr.lean:439`) and `parseAtom` emits `.app f ps` for ANY name,
  declared or not.  A spec block parsed against an EMPTY `DefEnv` therefore reads every call to a
  `define`d function as the number ZERO — silently, with no error and no warning.  `SpecFile.defenv`
  carries a docstring about precisely this: until 2026-08-21 the `.prog` rail threw its `define`
  table away, and `outcomes Pr[ c[0,n) = s ] = groverProb(n,k)` MEANT `Pr[…] = 0`.

  ★ NO `.qppm` IN THE CORPUS CARRIES A `define` LINE OR AN `amps` LINE.  Their `.prog` sources carry
  both.  So parsing a `.qppm`'s spec text against what the `.qppm` ITSELF affords would reintroduce
  the 2026-08-21 bug on the new rail — and every resource number would still check out, and
  `CheckQppmClauseTransfer` would still be byte-green, because the TEXT is identical.  The defect is
  not in the text; it is in what the text can be read AGAINST.

  This script measures that gap instead of asserting it: for every spec block in the corpus it
  parses the block, walks the parse for every applied `define` name / amplitude family / array
  parameter, and reports which of those the artifact supplies no binding for — and confirms the
  missing names ARE defined in the `.prog` the artifact was compiled from.  The conclusion is a
  count, not a claim: the table has to ride into the artifact.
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

/-- ⚠⚠ WAS A HAND-WRITTEN 14 AGAINST AN EMITTER THAT WRITES 22 — so `Shor`, `ShorLegacy`,
`CainXu2026` and the `9x` ladder were measured by no gate.  `corpusUnits` is the one list. -/
def corpus : List String := corpusUnits

/-! The audit uses the maintained name walker and semantic-column reader from
`SpecParse`. Keeping another copy here previously hid multiline resources and new
compilation clauses from this audit. -/

/-! ## §3 THE REPORT -/

/-- Why a block was refused, bucketed so 227 failures do not read as 227 problems. -/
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
  /-- refusal when the block is fed to the reader RAW -/
  rawErr      : Option Cause
  /-- refusal when the block is fed as its SEMANTIC lines (§2) -/
  normErr     : Option String
  hasTriple   : Bool
  /-- applied `define` names with NO binding available from the artifact -/
  unboundApps : List String
  /-- amplitude families not declared by an `amps` line in the artifact -/
  unboundAmps : List String

/-- `useTable := false` runs the file as it stood BEFORE the table was carried across — the
negative control for §3's headline number.  ⚠ WITHOUT IT, "0 unbound" is indistinguishable from a
filter that never fires, which is this corpus's most-repeated defect (two counters agreeing on
zero is not agreement). -/
def checkFile (nm : String) (useTable : Bool := true) : IO (List Row) := do
  let txt ← FormalRV.ProgramSource.readText (← resolveQppm nm)
  match Parser.parseFile txt with
  | .error e => return [⟨nm, "<file>", some (.other ((e.take 60).toString)), some "file", false, [], []⟩]
  | .ok f =>
    -- ★★ THE ENVIRONMENT THE ARTIFACT ITSELF AFFORDS — no other file is consulted, which is the
    --   whole point: an obligation read against a DIFFERENT file's dictionary is the pairing risk
    --   `QParamFromProg` §2 names, and it is not a parse of this artifact.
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
          -- ★ THE MEASUREMENT: which applied names the artifact's OWN table fails to resolve.
          --   Each of these would denote `0` — silently — at `SExpr.evalF`.
          let badApps := ns.apps.filter (fun x => !defNames.contains x)
          let badAmps := ns.amps.filter (fun x => !fAmps.contains x)
          rows := rows ++ [⟨nm, unit, rawErr, none, triple, badApps, badAmps⟩]
    return rows

/-- The `define` names and `amps` names the SOURCE `.prog` declares. -/
def progTables (nm : String) : IO (List String × List String) := do
  let src ← try SourceLoad.loadProg (← resolveProg nm) catch _ => pure ""
  if src.isEmpty then return ([], [])
  match parseSpecFile src with
  | .error _ => return ([], [])
  | .ok sf   => return (sf.defenv.map Prod.fst |>.eraseDups, sf.amps)

def main : IO Unit := do
  -- ═══ SELF-TESTS — a walk that returned `{}` for everything would report a clean corpus ═══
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
    , -- ⚠ THE NEGATIVE CONTROL: an app-free expression must come back EMPTY, or "every block has
      --   an unbound name" would be an artifact of the walk rather than a finding.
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

  -- ═══ THE NEGATIVE CONTROL, ON THE REAL CORPUS ═══
  -- ⚠ `Grover` with its table SUPPRESSED must report a gap.  If this comes back clean, the
  --   headline "0 unbound" below measures a filter that never fires, not a corpus that resolves.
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
  let mut triplesClean := 0     -- a triple whose every name the artifact could resolve
  let mut triplesUnbound := 0   -- a triple that would silently read a `define` call as 0
  let mut allUnbound : List String := []
  let mut recoverable : List String := []   -- unbound here, but DEFINED in the `.prog`
  let mut orphan : List String := []        -- unbound here and not in the `.prog` either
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
  IO.println "  ⚠ THE HANDOFF SAYS THE REUSE IS \"NEARLY FREE\" BECAUSE THE FUNCTION TAKES EXACTLY"
  IO.println "    THE `(unit, lines)` PAIR `QppmFile.specs` STORES.  It does take it — and refuses it."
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
  -- ⚠⚠ A RATIO OFF A ZERO DENOMINATOR IS NOT A RESULT.  The first draft of this script printed
  --   "NO GAP — every triple resolves" when NOTHING had parsed, which is the corpus's own named
  --   failure mode (a tally is not a text) reproduced inside the tool built to catch it.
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
    IO.println   "   The text is already byte-identical to the `.prog`'s — `CheckQppmClauseTransfer` is green"
    IO.println   "   and stays green — so no text-level check can see this.  THE `define` TABLE AND THE"
    IO.println   "   `amps` LINE HAVE TO RIDE INTO THE ARTIFACT, exactly as `params` already does."
