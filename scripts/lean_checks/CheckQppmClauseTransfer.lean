/-
  scripts/lean_checks/CheckQppmClauseTransfer.lean
  ────────────────────────────────────
  **STEP 0 OF THE TRANSPORT: IS THE `.qppm`'s SPEC REALLY THE `.prog`'s SPEC?**

      LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/CheckQppmClauseTransfer.lean

  ★★ EVERY TRANSPORT ARGUMENT FOR THIS LAYER STARTS FROM ONE PREMISE:

        `Circ.toQParamPPMAST` compiles the SAME circuit, so the states a gadget assumes and ensures are
        unchanged by lowering; the PPM layer adds an ERROR TERM and nothing else.

  which is why the emitter transfers `assumes`/`ensures`/`outcomes`/`requires` VERBATIM rather than
  re-deriving them.  If that premise is false — if a clause was dropped, truncated or re-indented
  on the way across — then a `.qppm` states something its `.prog` does not, and no transport
  theorem built on top of it means anything.  Every resource number would still check out.

  ⚠ AND THE TRANSFER IS A HAND-ROLLED LINE SLICER WITH FOUR SKIP RULES (`specBlocksOf`): it drops
  the `resource` line and its continuations, drops blanks, drops `#` comments, and re-indents to
  two spaces.  It had never been checked against its own sources.  This holds all 217 units to it,
  by INVERTING the emitter's two edits and demanding the text that comes back be equal:

      qppm block  −  the appended `resource { … }` line
                  −  the appended `within ||.|| <= …` suffix
                  −  an `ensures unspecified` line the emitter ADDS when there was no `ensures`
      ==          the `.prog` block, sliced by the SAME `specBlocksOf`

  ★ AND IT REPORTS HOW MANY UNITS HAVE NO CLAUSES AT ALL.  A unit whose `.prog` never stated an
  `assumes`/`ensures` transports nothing — its `.qppm` block is a resource line and silence.  That
  number is the honest ceiling on what a transport theorem could ever discharge, and quoting "217
  units" without it would describe the corpus as specified when most of it is not.
-/
import FormalRV.QParamPPM.Render
import FormalRV.QParamPPM.File
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpecPPM.Surface.CompilationChecks
import FormalRV.QParamSpecPPM.Surface.SpecParse
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.Descent.CoherentPPM
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM
open FormalRV.QParamSpec.Core
open FormalRV.QParamSpecPPM.SourceSpecs

/-- ⚠⚠ WAS A HAND-WRITTEN 14 AGAINST AN EMITTER THAT WRITES 22 — see `corpusUnits`.  ★ AND THIS
FILE ALREADY IMPORTED `SourceSpecs` FOR `specBlocksOf` WHILE ADDRESSING THE ARTIFACT BY HAND: the
resolver it needed was in scope the whole time. -/
def corpus : List String := corpusUnits

/-- ★ THE SUFFIX AS THE EMITTER APPENDS IT, LEADING SPACES AND ALL — cutting at anything shorter
would not restore the original line. -/
def withinSuffix : String := "  within ||.|| <= "

/-- The line the emitter invents when a unit approximates but had no `ensures` to hang it on. -/
def unspecifiedEnsures : String := "  ensures    unspecified"

/-- **INVERT THE EMITTER'S EDITS**, so what remains should be the inherited text exactly.
Returns `none` if the block does not end in the `resource` line the emitter always appends —
that is a malformed block, not a mismatched one, and the two must not be reported as one. -/
def stripEmitted (lines : List String) : Option (List String) :=
  match lines.reverse with
  | [] => none
  | last :: restRev =>
      if !last.trim.startsWith "resource" then none
      else
        let body := FormalRV.QParamSpecPPM.CompilationChecks.semanticPart restRev.reverse
        let cut := body.map (fun l =>
          match l.splitOn withinSuffix with
          | [before, _] => before
          | _           => l)
        some (cut.filter (fun l => l != unspecifiedEnsures))

/-- The production inverse validates a probability annotation before stripping it. The legacy
resource/state-only helper remains available with its original signature. -/
def stripEmittedChecked (pc : FormalRV.QParamSpec.QParamSpec.Parser.PCtx)
    (lines : List String) : Except String (List String) := do
  let (cleaned, _) ← FormalRV.QParamSpecPPM.OutcomeErrorSurface.read pc lines
  match stripEmitted cleaned with
  | some result => return result
  | none => throw "block does not end in a `resource` line"
structure Fail where
  file : String
  unit : String
  what : String

/-- The `.prog` block this unit inherits from, using the emitter's OWN lookup order. -/
def inheritedFor (srcSpecs : List (String × List String)) (progName unit : String) :
    List String :=
  if unit == "program" then
    ((srcSpecs.find? (fun s => s.1 == progName)).map Prod.snd).getD
      (((srcSpecs.find? (fun s => s.1 == "program")).map Prod.snd).getD [])
  else ((srcSpecs.find? (fun s => s.1 == unit)).map Prod.snd).getD []

/-- ★★ THE UNIT IS TRANSPORTABLE ONLY IF IT HAS **BOTH** CLAUSES.

⚠ `specTriple` (`QParamMeaning.lean`) dispatches `match b.assumes, b.ensures with | some, some => …
| _, _ => False` — **an omitted `ensures` is `False`, not `True`**, deliberately, so that a spec
promising nothing does not read as satisfied.  So a unit missing either clause is not a unit whose
transport is easy; it is a unit that has no triple to transport at all. -/
def hasTriple (want : List String) : Bool :=
  want.any (fun l => l.trim.startsWith "assumes") && want.any (fun l => l.trim.startsWith "ensures")

/-- Returns (units checked, units with a full triple, failures). -/
def checkFile (nm : String) : IO (Nat × Nat × List Fail) := do
  -- ⚠⚠⚠ **THE HARDCODED `PPM/Examples/` PATH — the papers do not live there.**  `dstOf` routes
  --   `GE2021`, `Gidney2025` and `CainXu2026` to `Audit/<Paper>/`, so this read two
  --   abandoned 2026-08-29 orphans and never saw a shipping paper artifact.  `resolveQppm` consults
  --   the same table the emitter writes through.
  let txt ← FormalRV.ProgramSource.readText (← resolveQppm nm)
  let src ← try SourceLoad.loadProg (srcOf nm) catch e => pure s!"\x00{e}"
  if src.startsWith "\x00" || src.isEmpty then
    return (0, 0, [⟨nm, "<source>", s!"SOURCE UNREADABLE — {srcOf nm}"⟩])
  let progName :=
    match Exercise.Parser.parseFile src with
    | .ok pf   => pf.progName
    | .error _ => "program"
  let srcSpecs := specBlocksOf src
  match Parser.parseFile txt with
  | .error e => return (0, 0, [⟨nm, "<file>", "REFUSED BY ITS OWN READER: " ++ (e.take 60).toString⟩])
  | .ok f =>
    let .ok pc := FormalRV.QParamSpecPPM.SpecParse.pctxOf f
      | return (0, 0, [⟨nm, "<definitions>", "invalid same-file definition context"⟩])
    let mut fails : List Fail := []
    let mut checked := 0
    let mut withClauses := 0
    for (unit, lines) in f.specs do
      checked := checked + 1
      match FormalRV.QParamSpecPPM.CompilationChecks.readComplete lines with
      | .error e => fails := fails ++ [⟨nm, unit, e⟩]
      | .ok _ => pure ()
      let want := inheritedFor srcSpecs progName unit
      if hasTriple want then withClauses := withClauses + 1
      match stripEmittedChecked pc lines with
      | .error e =>
          fails := fails ++ [⟨nm, unit, e⟩]
      | .ok got =>
          if got != want then
            -- report the FIRST line that differs, which is the only form that says what to fix
            let d := (got.zip want).findSome? (fun (a, b) => if a == b then none else some (a, b))
            let msg :=
              match d with
              | some (a, b) => s!"clause differs — qppm `{a}` vs prog `{b}`"
              | none        => s!"clause COUNT differs — qppm has {got.length}, prog has {want.length}"
            fails := fails ++ [⟨nm, unit, msg⟩]
    return (checked, withClauses, fails)

def main : IO Unit := do
  -- ★ A CHECK THAT CANNOT FAIL IS NOT A CHECK.  The inverter is shown removing exactly the three
  --   things the emitter adds, REFUSING a block with no resource line, and — the one that matters —
  --   still reporting a difference when a clause has been mangled.
  let inherited := ["  requires    0 < n", "  ensures     {{ |y⟩_q[0] }}"]
  let emittedExact := inherited ++ ["  resource   { meas: 1 }"]
  let emittedApprox :=
    ["  requires    0 < n", "  ensures     {{ |y⟩_q[0] }}" ++ withinSuffix ++ "(n·synthEps[1])"
    , "  resource   { meas: 1 }"]
  let emittedInvented :=
    ["  requires    0 < n", unspecifiedEnsures ++ withinSuffix ++ "(3)", "  resource   { meas: 1 }"]
  let outcomeText := ["  outcomes Pr[ c[0] = 0 ] = 1", "  ∧ Pr[ c[1] = 1 ] ≥ 0"]
  let checks : List (String × Bool) :=
    [ ("validated probability suffix removed",
        (stripEmittedChecked {} [outcomeText[0]!, outcomeText[1]! ++
          "  within probability <= (2^(2*dim) * eps)", "  resource { }"]).toOption ==
          some outcomeText)
    , ("malformed probability suffix refused",
        (stripEmittedChecked {} ["outcomes Pr[ c[0] = 0 ] = 1 within probability <= (",
          "resource { }"]).toOption.isNone)
    , ("misplaced probability suffix refused",
        (stripEmittedChecked {} ["ensures {{ |0⟩_q[0] }} within probability <= eps",
          "resource { }"]).toOption.isNone)
    , ("resource line removed",       stripEmitted emittedExact == some inherited)
    , ("within suffix removed",       stripEmitted emittedApprox == some inherited)
    , ("invented ensures removed",    stripEmitted emittedInvented == some ["  requires    0 < n"])
    , ("no resource line refused",    (stripEmitted ["  requires 0 < n"]).isNone)
    , ("empty block refused",         (stripEmitted []).isNone)
    , -- ⚠ THE LOAD-BEARING ONE: a MANGLED clause must still come back different.
      ("mangled clause still differs",
        stripEmitted ["  requires    0 < m", "  ensures     {{ |y⟩_q[0] }}", "  resource   { }"]
          != some inherited)
    , ("dropped clause still differs",
        stripEmitted ["  ensures     {{ |y⟩_q[0] }}", "  resource   { }"] != some inherited) ]
  for (nm, ok) in checks do
    if !ok then IO.println s!"[self-test] ⚠ FAILED: {nm}"
  let selfOK := checks.all Prod.snd
  let verdict := if selfOK then s!"{checks.length}/{checks.length} OK" else "FAILED"
  IO.println s!"[self-test] the inverter strips what the emitter adds and nothing else: {verdict}"
  if !selfOK then
    IO.println "⚠ self-test FAILED — not reporting"
    return
  let mut totalUnits := 0
  let mut totalWith := 0
  let mut allFails : List Fail := []
  for nm in corpus do
    let (n, w, fs) ← checkFile nm
    totalUnits := totalUnits + n
    totalWith := totalWith + w
    allFails := allFails ++ fs
    let mark := if fs.isEmpty then "OK  " else "FAIL"
    IO.println s!"  {mark}  {nm}: {n} units, {w} with a full triple, {fs.length} problem(s)"
  IO.println ""
  if allFails.isEmpty then
    IO.println s!"EVERY `.qppm` SPEC IS ITS `.prog` SPEC, VERBATIM — {totalUnits} units, \
{totalWith} of them carrying a full assumes+ensures triple"
  else
    IO.println s!"{allFails.length} PROBLEM(S) across {totalUnits} units:"
    for x in allFails.take 40 do
      IO.println s!"    {x.file} / {x.unit}: {x.what}"
  IO.println ""
  IO.println s!"⚠ TRANSPORT CEILING: {totalWith} of {totalUnits} units have BOTH an `assumes` and \
an `ensures`,"
  IO.println s!"  so at most that many have a triple to transport.  The other \
{totalUnits - totalWith} have NO triple at all —"
  IO.println s!"  `specTriple` reads a missing `ensures` as False, not as satisfied.  A transport \
theorem cannot"
  IO.println s!"  discharge them; the `.prog` lane has to state them first."
