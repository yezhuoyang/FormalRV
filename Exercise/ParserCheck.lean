/-
  Exercise.ParserCheck — THE `.prog` ACCEPTANCE GATE.

  `Exercise/Programs.lean` DEFINES each program as the parse of its file (`prog_def`), so "the file
  and the Lean term agree" is now true by identity and is no longer a check worth writing.  What is
  still real, and what this module gates:

    (1) TEXT ROUND-TRIP        `parse (print (parse t)) = parse t` — the file says what it means,
                               so a reader who trusts the text is not being misled by the printer.
    (2) GADGET AGREEMENT       every `gadget` block equals the canonical library entry
                               (`Exercise/ProgramsQ.lean` §2 states this as theorems; here it is
                               re-run cache-proof, over the file text).
    (3) THE DECLARATION CHECKS `q:` / `c:` / call-name / call-arity all pass — AND ARE
                               NON-VACUOUS: the decided-vs-residual counts are printed and pinned.
    (4) ★★ THE DELETIONS HOLD  no parsed program contains `Circ.prim`, and `Circ.embed` /
                               `forRangeH` / `forRangeDown` occur ONLY where the grammar documents
                               them (Shor, 5 sites).  This is what stops the legacy dialect
                               creeping back in through a gadget body.
    (5) ★★ THE RECORD DISCIPLINE  — REPLACES the old "measure-self-records" pin, which asserted
                               `q = c` and was retired when the lowering started honouring the
                               record index.  `checkFile` enforces, per unit: each slot written AT
                               MOST ONCE; no `when c[k]:` on a slot no `measure` wrote; slots
                               CONSECUTIVE IN TIME ORDER from the unit's own base; a record origin
                               under a loop INDEXED BY that loop; no two origins that can both run
                               at the same slot; and a unit that OWNS records declaring a `c:`.
                               All are refusals, so they cannot pass silently.

  ⚠⚠ WHAT (5) DOES **NOT** SAY — 2026-08-19, and stated here because the shorter sentence above
  reads stronger than the code is.  Each of these is a MEASURED acceptance, not a suspicion:
    · `c:` is OPTIONAL in the grammar and defaults to `0`.  What is enforced is narrower: a unit
      with a record ORIGIN must declare one (§11 (iv)).  A unit with no records omits it legally.
    · "written at most once" is a property of the SYNTAX TREE, not of an execution.  `recWrites`
      has no `.call` arm, so two writes separated by a call are invisible to `slotWrittenTwice`
      (`recOriginsCollide` now catches the case where they open at the SAME slot, and only that).
      And a compile-time `if` writing the same slot in both arms is refused although only one arm
      ever runs — clause (1b) is neither sound nor complete for the runtime property.
    · "consecutive in time order" holds ACROSS CALLS only as an ANCHOR: origin #1 sits at the
      unit's own base, and every other origin sits somewhere on that base's `+`/`-` spine.  Gaps
      and overlaps between sibling callees are NOT detected; `Err.recOriginsCollide` records why.
    · `slotOutOfOrder` FALSE-REFUSES three or more direct measurements at a symbolic base, because
      `normE` does not reassociate.  Pinned as a control in §8 rather than left to be rediscovered.
    · the `@map`-is-mandatory rule is a PARSER rule (§13).  `checkFile` has no `Err` for it, and
      `Circ.call nm args MapExpr.idM` built in Lean bypasses it entirely.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  ⚠⚠ THE STALENESS TRAP.  MEASURED, NOT ARGUED, AND STILL PRESENT UNDER `lake build`.
  ══════════════════════════════════════════════════════════════════════════════════════════════
  Lake's module trace is the source hash plus the imports' traces, with no input-file list.  So a
  `.prog` edit does NOT invalidate this module's olean and `lake build` REPLAYS a stale verdict.
  `include_str` was expected to fix this and DOES NOT — tested: edit `DJ.qprog` so its oracle
  genuinely differs, `lake build Exercise.ParserCheck` stays green; change one character of THIS
  file and it goes red.  `include_str` is kept because it makes the sources compile-time values,
  but it must NOT be described as fixing the staleness.

  ★★ THE GATE THAT CANNOT REPLAY — this is what CI runs:

      lake env lean Exercise/ParserCheck.lean     # exit 1 on drift, 0 on agreement

  Direct elaboration has no olean to replay.  (The permanent fix is `lakefile.lean` with the
  `.prog` files as `inputFile` targets; TOML cannot express an extra file dependency.)

  ⚠ AND THE `#eval` THROWS.  An earlier version PRINTED its verdict and returned `()`, so a failure
  left `lake build` at EXIT 0 with the only trace a line in a log nobody greps.  An `#eval` that
  raises is an elaboration error; that is the difference between a gate and a decoration.
-/
import Exercise.Show
import Exercise.GadgetLibrary

namespace Exercise.ParserCheck

open FormalRV.Shor.Program.GateLang
open Exercise.Parser

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## The five sources, as COMPILE-TIME DEPENDENCIES -/

def djSrc        : String := include_str "programs/DJ.prog"
def groverSrc    : String := include_str "programs/Grover.prog"
def measAdderSrc : String := include_str "programs/MeasAdder.prog"
def lookupSrc    : String := include_str "programs/Lookup.prog"
def shorSrc      : String := include_str "programs/Shor.prog"

/-! ## §4's census — the constructs the grammar deleted -/

/-- Counts of the constructors the grammar has no production for, or documents as legacy. -/
structure LegacyCensus where
  prim         : Nat := 0
  embed        : Nat := 0
  forRangeH    : Nat := 0
  forRangeDown : Nat := 0
  deriving Repr, DecidableEq, Inhabited

private def add (a b : LegacyCensus) : LegacyCensus :=
  { prim := a.prim + b.prim, embed := a.embed + b.embed
  , forRangeH := a.forRangeH + b.forRangeH, forRangeDown := a.forRangeDown + b.forRangeDown }

partial def census : Circ → LegacyCensus
  | .prim _ _            => { prim := 1 }
  | .embed _ b           => add { embed := 1 } (census b)
  | .forRangeH _ _ _ b   => add { forRangeH := 1 } (census b)
  | .forRangeDown _ _ b  => add { forRangeDown := 1 } (census b)
  | .seq a b | .ite _ a b => add (census a) (census b)
  | .cif _ b | .ctrl _ b => census b
  | .forRange _ _ _ b    => census b
  | _                    => {}

/-- The census of a whole file: the program plus every gadget body it defines. -/
def fileCensus (f : ProgFile) : LegacyCensus :=
  (f.gadgets.map (fun d => census d.body)).foldl add (census f.prog)

/-! ## §5 — THE ALIAS PIN IS GONE

`measuresSelfRecord` lived here and asserted `measure q c ⇒ q == c`.  It was true of every program
because the GRAMMAR had nowhere to write the second index, and it was necessary because
`Circ.toBaseCom` discarded that index — an outcome survived only on the qubit it came from.

Both facts changed on 2026-08-18.  The lowering records into the slot, so the alias is neither
required nor desirable, and pinning it here would now FORBID the feature.  The replacement lives in
`Parser.checkFile` and is a refusal rather than a report: write-once, read-after-write, and slots
consecutive in time order.  A program that violates any of the three does not parse-and-check, so
this module sees only programs that already satisfy them. -/

/-! ## The checks, as a PURE function -/

/-- Compare two gadget definitions up to `seq`-association (and ignoring `doc`, which the surface
    does not carry — a docstring edit must not break the correspondence). -/
private def sameDef (a b : GadgetDef) : Bool :=
  a.name == b.name && a.params == b.params && nSeq a.body == nSeq b.body

/-- ★ THE PLACEMENT LEDGER, PINNED.  Every call now CARRIES a map — the grammar refuses a bare
    call — but carrying one and being placed BY one are different things.  `atIdentity` counts the
    sites where the callee's local wires land where they lie and the placement, if any, rides in a
    wire-valued PARAMETER instead (`andChain(n, anc)`); `placed` counts the sites where the map
    does the work.  Pinning both is what stops "every call has a placement" from being read as
    "every call is placed by its map" — which is the exact overclaim
    `Exercise/Spec/Placement.lean` was written to correct. -/
private def checkSrc (file src : String) (expected : LegacyCensus)
    (expPlaced expId expBlocks : Nat) : Except String String :=
  match parseFile src with
  | .error e => .error s!"{file}: PARSE ERROR — {e}"
  | .ok f =>
    match checkFile f with
    | .error e => .error s!"{file}: DECLARATION CHECK REFUSED — {e.pretty}"
    | .ok rep =>
      let okRT  := match Exercise.Show.roundTrips src with | .ok b => b | .error _ => false
      let bad := f.env.filterMap (fun d =>
        match Exercise.GadgetLibrary.fullEnv.find? (fun e => e.name == d.name) with
        | none   => some (d.name ++ " (not in the canonical env)")
        | some e => if sameDef d e then none else some d.name)
      let cen := fileCensus f
      let okCensus := cen == expected
      let okPlace := rep.placed == expPlaced && rep.atIdentity == expId && rep.blocks == expBlocks
      if okRT && bad.isEmpty && okCensus && okPlace then
        .ok s!"  ✓ {file}: round-trips · {f.gadgets.length} gadget(s) · {rep.decided} wire bound(s) decided, {rep.obligations.length} residual · placement {rep.placed} call-by-map / {rep.blocks} block-by-map / {rep.atIdentity} at-identity · legacy {repr cen}"
      else
        .error <| file ++ ":"
          ++ (if okRT then "" else " text round-trip FAILED;")
          ++ (if bad.isEmpty then "" else s!" GADGET definitions differ: {bad};")
          ++ (if okCensus then "" else
                s!" LEGACY CENSUS MOVED — expected {repr expected}, got {repr cen};")
          ++ (if okPlace then "" else
                s!" PLACEMENT LEDGER MOVED — expected {expPlaced}/{expBlocks}/{expId}, got                    {rep.placed}/{rep.blocks}/{rep.atIdentity};")

/-! ## ★ THE GATE.  Throws on any mismatch, so a drifting `.prog` is a BUILD ERROR.

⚠ THE EXPECTED CENSUS IS THE POINT OF THIS BLOCK, and it is deliberately written out rather than
computed: four files must be at ZERO on every legacy constructor, and Shor's sites are enumerated.
A gadget body that grows a `forRangeH`, or a program that reintroduces `embed` outside Shor, turns
the build red.  ★ `prim` is zero EVERYWHERE and has no production at all. -/
#eval show IO Unit from do
  IO.println "═══ .prog acceptance — one grammar, and the deletions hold ═══"
  -- (file, source, expected legacy census, calls-by-map, at-identity, blocks-by-map)
  let cases : List (String × String × LegacyCensus × Nat × Nat × Nat) :=
    [ ("DJ.prog",        djSrc,        {}, 0, 1, 0)
    , ("Grover.prog",    groverSrc,    {}, 0, 5, 0)
    , ("MeasAdder.prog", measAdderSrc, {}, 0, 11, 0)
    , ("Lookup.prog",    lookupSrc,    {}, 0, 4, 0)
      -- ⚠ Shor's legacy sites, all in gadget bodies shared with the FROZEN Cuccaro/Shor column:
      --   `embed` from `@ shift(bits)` in modMulMCP and `@ shift(m)` in the modexp loop;
      --   `forRangeH` in majChain; `forRangeDown` in umaChainRev and majChainInv.
      --   See Shor.prog's header and DEMOLITION.md M1/M2/M3.
    , ("Shor.prog",      shorSrc,      { embed := 2, forRangeH := 1, forRangeDown := 2 }, 0, 36, 2) ]
  let mut errs : List String := []
  for (fl, s, cen, ep, ei, eb) in cases do
    match checkSrc fl s cen ep ei eb with
    | .ok msg  => IO.println msg
    | .error e => errs := errs ++ [e]
  if !errs.isEmpty then
    throw <| IO.userError <|
      "\n⚠⚠ .prog ACCEPTANCE FAILED:\n  " ++ String.intercalate "\n  " errs
        ++ "\nThe `.prog` files are the SOURCE; fix the file or the library, never both silently."
  IO.println "═══ ALL FIVE OK ═══"

/-! ## §5b ★ ONE TAG FUNCTION, SO EVERY CONTROL BELOW NAMES ITS CLAUSE

⚠⚠ A control that asserts the bare string `"REFUSED"` survives the deletion of the clause it exists
to test, as long as SOME other clause refuses the same fixture.  That was real here and not
hypothetical, and the audit that produced this block found TWO instances: §7's "slot 0 written
TWICE" could not distinguish `slotWrittenTwice` from `slotOutOfOrder`, and §8's `c[5] under c: 4`
was never refused by the width clause at all -- `slotsDoNotStartAtZero` fires first.  Every
`expect` below compares a CONSTRUCTOR NAME.

★ MEASURED, NOT PREDICTED.  Every expected value in §6-§13 was read off a probe run before being
written here.  That is how "slots descend (1 then 0)" turned out to fire `slotsDoNotStartAtZero`
rather than the `slotOutOfOrder` its own comment claimed, and how §8's second width fixture turned
out to be testing a different clause than its heading. -/

def errTag : Exercise.Parser.Err → String
  | .unknownGadget ..             => "unknownGadget"
  | .gadgetArity ..               => "gadgetArity"
  | .tooManyRecords ..            => "tooManyRecords"
  | .wireOutOfWidth ..            => "wireOutOfWidth"
  | .undeclaredRecords ..         => "undeclaredRecords"
  | .irreversible ..              => "irreversible"
  | .slotWrittenTwice ..          => "slotWrittenTwice"
  | .slotReadBeforeWrite ..       => "slotReadBeforeWrite"
  | .slotOutOfOrder ..            => "slotOutOfOrder"
  | .slotOutOfWidth ..            => "slotOutOfWidth"
  | .slotsDoNotStartAtZero ..     => "slotsDoNotStartAtZero"
  | .recBaseNotOwn ..             => "recBaseNotOwn"
  | .recBaseDoesNotStartAtBase .. => "recBaseDoesNotStartAtBase"
  | .recBaseAmbiguous ..          => "recBaseAmbiguous"
  | .recOriginLoopInvariant ..    => "recOriginLoopInvariant"
  | .recOriginsCollide ..         => "recOriginsCollide"

/-- The verdict on a whole source, as a CLAUSE NAME.  `parse error` is kept separate from every
    checker clause: a grammar refusal and a check refusal are different guarantees. -/
def verdictOf (src : String) : String :=
  match Exercise.Parser.parseFile src with
  | .error _ => "parse error"
  | .ok f    => match Exercise.Parser.checkFile f with
                | .error e => errTag e
                | .ok _    => "accepted"

/-! ## §6 ★★★★★ NEGATIVE CONTROLS FOR `uncompute` — the check that `Circ.inv` could not have

Grover's `uncompute andChain(n, anc) @ id()` is the only reversed call in the suite, and
`andChain` is CCX-only, so `checkFile`'s reversibility clause is exercised only where it PASSES.
A clause seen only at a permissive input is not a tested clause.  These three refutations put it
at inputs where it must REFUSE, and each names the reason:

  1. `Rz` in the callee            — `Circ.reverse` leaves `Rz q k` alone, but `diag(1, e^{−iπ/2^k})`
                                     has a fixed sign and its conjugate is not an `Rz`.
  2. `Rz` in something the callee CALLS — the closure is TRANSITIVE, which is the whole content of
                                     `reverseClosureOk`; a one-level check would accept this.
  3. `measure` in the callee       — irreversible outright.

⚠ (2) IS THE ONE THAT MATTERS.  It is the case an `inv` NODE could never have decided: over an
arbitrary term at a symbolic `n` the eventual body is unknown, so there was nothing to check.  On
a call the callee is named, so the closure is finite and decidable HERE. -/

private def revSrc (callee : String) (extra : String) : String :=
  "params n\nmap id()(i) = i\n\n" ++ extra ++
  "gadget rot[q: n + 4](n):\n  Rz(0, 2)\n\ngadget meas[q: n + 4, c: 1](n):\n  measure 0 -> c[0]\n\n" ++
  "gadget safe[q: n + 4](n):\n  CCX(0, 1, 2)\n\nprogram[q: n + 4, c: 4]:\n  uncompute " ++
  callee ++ "(n) @ id()\n"

-- The three refusals, and the pass that makes them attributable: same file shape, same call,
-- only the callee differs — so a refusal is caused by the CALLEE'S BODY and nothing else.
#eval show IO Unit from do
  let expect (callee body verdict : String) : IO Unit := do
    let got := verdictOf (revSrc callee body)
    if got != verdict then
      throw <| IO.userError s!"uncompute control `{callee}`: expected {verdict}, got {got}"
    IO.println s!"  ✓ uncompute {callee}(n) → {got}"
  -- the callee itself carries an `Rz`
  expect "rot"  "" "irreversible"
  -- …and a callee that merely CALLS one is refused too — the closure is transitive
  expect "wrap" "gadget wrap[q: n + 4](n):\n  rot(n) @ id()\n\n" "irreversible"
  -- …as is an irreversible `measure`
  expect "meas" "" "irreversible"
  -- ★ ATTRIBUTABLE: the identical file with a CCX-only callee is ACCEPTED, so the refusals above
  -- are caused by the callee's body and not by `uncompute` being rejected wholesale.
  expect "safe" "" "accepted"
  IO.println "═══ uncompute: 3 refusals + 1 accept ═══"

/-! ## §7 ★★★ NEGATIVE CONTROLS FOR THE CLASSICAL REGISTER

All five programs SATISFY the record discipline, so every clause of it is exercised only where it
passes.  A clause seen only at a passing input is not a tested clause.  These four put each clause
at an input where it must REFUSE, and one attributable accept shows the refusals come from the
clause and not from the shape of the fixture. -/

private def recSrc (body : String) : String :=
  "params n
map id()(i) = i

program[q: n + 4, c: 4]:
" ++ body


#eval show IO Unit from do
  let expect (why body verdict : String) : IO Unit := do
    let got := verdictOf (recSrc body)
    if got != verdict then
      throw <| IO.userError s!"record control ({why}): expected {verdict}, got {got}"
    IO.println s!"  ✓ {why} → {got}"
  -- ★ THE ATTRIBUTABLE ACCEPT: one measurement into slot 0, read once.  Every case below
  --   differs from this by ONE property, so each refusal is caused by that property alone.
  expect "measure 0 -> c[0] ; when c[0]" "  measure 0 -> c[0]\n  when c[0]:\n    X(1)\n" "accepted"
  -- WRITE-ONCE: a slot written twice would XOR the two outcomes together
  expect "slot 0 written TWICE" "  measure 0 -> c[0]\n  measure 1 -> c[0]\n" "slotWrittenTwice"
  -- READ-AFTER-WRITE: records start at 0, so this branch can never be taken
  expect "when c[0] with no measure" "  when c[0]:\n    X(1)\n" "slotReadBeforeWrite"
  -- FIRST COME, FIRST SERVE: slots must be consecutive in time order.  ⚠ The second fixture does
  -- NOT reach `slotOutOfOrder` — its head slot is the closed `1`, so `slotsDoNotStartAtZero` (an
  -- earlier clause) fires.  The comment here used to claim otherwise; the tag is measured.
  expect "slots skip (0 then 2)" "  measure 0 -> c[0]\n  measure 1 -> c[2]\n" "slotOutOfOrder"
  expect "slots descend (1 then 0)" "  measure 0 -> c[1]\n  measure 1 -> c[0]\n"
    "slotsDoNotStartAtZero"
  IO.println "═══ records: 4 refusals + 1 accept ═══"

/-! ## §8 ★★★ THE SLOT MUST BE INSIDE THE DECLARED CLASSICAL WIDTH

⚠ THIS IS THE HOLE THE OWNER FOUND ON 2026-08-18, AND IT WAS REAL.  `Shor.prog` declared
`gadget measurePhase[q: rec + n, c: 1]` and wrote `c[rec+i]` for `i < n` — `n` slots, at indices
nowhere near `1` — and it PASSED.  The only classical check was `Err.tooManyRecords`, which counts
measurement SITES, and a loop is ONE site however many trips it runs.  So a wrong width could not
be detected by construction.

`c: K` now means what `q: W` means: the TOP of the index range.  Every slot expression is compared
against it by the same machinery that compares wires — closed cases DECIDED, symbolic ones returned
as OBLIGATIONS.  These controls put it at inputs where it must refuse, and one accept that differs
by the declared number alone, so a refusal is attributable to the width and nothing else. -/

#eval show IO Unit from do
  let expect (why body verdict : String) : IO Unit := do
    let got := verdictOf body
    if got != verdict then
      throw <| IO.userError s!"slot-width control ({why}): expected {verdict}, got {got}"
    IO.println s!"  ✓ {why} → {got}"
  -- the SHIPPED shape of the bug: a loop writing n slots under `c: 1`
  expect "c: 1 but the loop writes n slots" "params n\nmap id()(i) = i\n\ngadget g[q: n + 4, c: 1](n):\n  for 0 <= i < n:\n    measure i -> c[i]\n\nprogram[q: n + 4, c: n]:\n  g(n) @ id()\n" "slotOutOfWidth"
  -- ★ ATTRIBUTABLE: the identical file with an honest width is ACCEPTED
  expect "same loop, honest c: n" "params n\nmap id()(i) = i\n\ngadget g[q: n + 4, c: n](n):\n  for 0 <= i < n:\n    measure i -> c[i]\n\nprogram[q: n + 4, c: n]:\n  g(n) @ id()\n" "accepted"
  -- and a CLOSED slot past a closed width
  -- and a CLOSED slot past a closed width.
  -- ⚠⚠ THIS FIXTURE USED TO BE `measure 0 -> c[5]` UNDER `c: 4`, ASSERTING THE BARE STRING
  -- "REFUSED".  MEASURED 2026-08-19: that input is refused by `slotsDoNotStartAtZero`, not by the
  -- width clause this block exists to test — its first slot is `5`, and (1c) runs before (2b).  So
  -- §8 had TWO fixtures for the width and only ONE of them ever reached it.  The replacement below
  -- starts at `0` and is consecutive, so the ONLY thing wrong with it is that the third slot is
  -- outside `c: 2`.
  expect "slots 0,1,2 under c: 2" "params n\nmap id()(i) = i\n\nprogram[q: 4, c: 2]:\n  measure 0 -> c[0]\n  measure 1 -> c[1]\n  measure 2 -> c[2]\n" "slotOutOfWidth"
  -- ★ ATTRIBUTABLE: the identical file, one digit wider.
  expect "slots 0,1,2 under c: 3" "params n\nmap id()(i) = i\n\nprogram[q: 4, c: 3]:\n  measure 0 -> c[0]\n  measure 1 -> c[1]\n  measure 2 -> c[2]\n" "accepted"
  -- ⚠⚠★ AND A NEWLY MEASURED INCOMPLETENESS IN A NEIGHBOURING CLAUSE, PINNED HERE RATHER THAN
  -- LEFT TO BE REDISCOVERED.  The SAME file with a SYMBOLIC `q:` is refused as OUT OF ORDER:
  -- `slotOutOfOrder` compares `normE (prev + 1)` with `normE next`, and `normE`
  -- (`Exercise/Core/Normalise.lean`) does not REASSOCIATE — so `((n+4)+1)+1` and `(n+4)+2` are
  -- different terms for the same number.  ⇒ THREE OR MORE DIRECT measurements at a symbolic base
  -- cannot pass, whatever slots they use.  It has never bitten because every shipped program
  -- measures inside a LOOP, and a loop is ONE entry in `slotsInOrder`.  Not fixed here: the repair
  -- is in `normE`, which every wire bound in the suite also goes through.
  expect "the same file at a SYMBOLIC base — false refusal, `normE` does not reassociate"
    "params n\nmap id()(i) = i\n\nprogram[q: n + 4, c: 3]:\n  measure 0 -> c[0]\n  measure 1 -> c[1]\n  measure 2 -> c[2]\n"
    "slotOutOfOrder"
  IO.println "═══ slot width: 2 refusals + 1 accept + 1 pinned incompleteness ═══"

/-! ## §9 ★ SLOTS START AT ZERO — the rule `slotOutOfOrder` alone did not give

Consecutiveness made `c[8], c[9], c[10]` legal, and that is exactly what every program shipped
until 2026-08-18: `measurePhase` wrote `c[rec+i]`, so slots `0 … rec-1` were dead.  MEASURED on the
elaborated programs before the repair: Shor wrote `[8, 9, 10]` at `rec = 8`, DJ `[4, 5, 6]` at
`rec = 4`.  First-come-first-serve has to say WHERE the serving starts. -/

#eval show IO Unit from do
  -- ⚠ NAMES THE CLAUSE, not merely "REFUSED".  Since 2026-08-19 the record-base clause (1d)
  -- can also fire on this fixture, so a bare "REFUSED" would stop attributing the refusal to
  -- `slotsDoNotStartAtZero` -- the very thing this control exists to demonstrate.
  let expect (why body verdict : String) : IO Unit := do
    let got :=
      match Exercise.Parser.parseFile body with
      | .error _ => "parse error"
      | .ok f    => match Exercise.Parser.checkFile f with
                    | .error (.slotsDoNotStartAtZero ..)      => "slotsDoNotStartAtZero"
                    | .error (.recBaseDoesNotStartAtBase ..)  => "recBaseDoesNotStartAtBase"
                    | .error (.recBaseNotOwn ..)              => "recBaseNotOwn"
                    | .error _ => "REFUSED (other clause)"
                    | .ok _    => "accepted"
    if got != verdict then
      throw <| IO.userError s!"start-at-zero control ({why}): expected {verdict}, got {got}"
    IO.println s!"  ✓ {why} → {got}"
  expect "first slot is c[3]" "params n\nmap id()(i) = i\n\nprogram[q: n + 4, c: 8]:\n  measure 0 -> c[3]\n  when c[3]:\n    X(1)\n" "slotsDoNotStartAtZero"
  -- ★ ATTRIBUTABLE: same file, same width, first slot moved to 0
  expect "first slot is c[0]" "params n\nmap id()(i) = i\n\nprogram[q: n + 4, c: 8]:\n  measure 0 -> c[0]\n  when c[0]:\n    X(1)\n" "accepted"
  IO.println "═══ start at zero: 1 refusal + 1 accept ═══"

/-! ## §10. ★★★ THE RECORD BASE, ACROSS CALLS ══════════

§9 checks the first slot a unit writes DIRECTLY.  It is structurally blind to a program that
measures NOTHING and delegates everything -- `slotsInOrder` has no `.call` arm -- and that is the
exact shape in which `MeasAdder.prog` and `Lookup.prog` shipped a FREE record base, leaving
slots `[0, cb)` dead at the top level.  Clause (1d) treats a CALL as a record origin.

★ Each pair below differs by ONE token, and the expected value names the CLAUSE, so a refusal
that happened for some other reason cannot be mistaken for this one. -/

#eval show IO Unit from do
  let tag (body : String) : String :=
    match Exercise.Parser.parseFile body with
    | .error _ => "parse error"
    | .ok f    => match Exercise.Parser.checkFile f with
                  | .error (.recBaseNotOwn ..)             => "recBaseNotOwn"
                  | .error (.recBaseDoesNotStartAtBase ..) => "recBaseDoesNotStartAtBase"
                  | .error (.recBaseAmbiguous ..)          => "recBaseAmbiguous"
                  | .error (.slotsDoNotStartAtZero ..)     => "slotsDoNotStartAtZero"
                  | .error _ => "REFUSED (other clause)"
                  | .ok _    => "accepted"
  let expect (why body verdict : String) : IO Unit := do
    let got := tag body
    if got != verdict then
      throw <| IO.userError s!"record-base control ({why}): expected {verdict}, got {got}"
    IO.println s!"  ✓ {why} → {got}"

  -- (a) THE SHIPPED DEFECT: the program hands its callee a FREE parameter as the record base,
  --     so nothing ties the band to the program and slots [0, cb) are dead.
  expect "callee based at a free `cb`"
    "params n, cb\nmap id()(i) = i\n\ngadget rel[q: 3, c: cb+1](cb):\n  measure 0 -> c[cb]\n  when c[cb]:\n    X(1)\n\nprogram[q: 4, c: 1]:\n  rel(cb) @ id()\n"
    "recBaseNotOwn"
  -- ★ ATTRIBUTABLE: same file, one token -- the base becomes the program's own `q:` width.
  expect "callee based at the program's own width"
    "params n, cb\nmap id()(i) = i\n\ngadget rel[q: 3, c: cb+1](cb):\n  measure 0 -> c[cb]\n  when c[cb]:\n    X(1)\n\nprogram[q: 4, c: 1]:\n  rel(4) @ id()\n"
    "accepted"

  -- (b) A LITERAL BASE THAT IS SIMPLY THE WRONG ONE -- catches an off-by-one band, not just a
  --     free variable.  `5` is a perfectly good expression; it is not THIS unit's base.
  expect "callee based one wire above the program's width"
    "params n, cb\nmap id()(i) = i\n\ngadget rel[q: 3, c: cb+1](cb):\n  measure 0 -> c[cb]\n  when c[cb]:\n    X(1)\n\nprogram[q: 4, c: 1]:\n  rel(5) @ id()\n"
    "recBaseNotOwn"

  -- (c) MEASADDER'S OTHER DEFECT: the gadget allocates by CELL INDEX, so its own register
  --     starts at `cb+i` rather than `cb` and the first write in TIME lands mid-band.
  expect "gadget register starts at cb+i"
    "params n\nmap id()(i) = i\n\ngadget rel[q: 3, c: cb+i+1](i, cb):\n  measure 0 -> c[cb+i]\n  when c[cb+i]:\n    X(1)\n\nprogram[q: 4, c: 1]:\n  rel(0, 4) @ id()\n"
    "recBaseDoesNotStartAtBase"
  -- ★ ATTRIBUTABLE: same declared width, same call, the slot alone moves to the base.
  expect "gadget register starts at cb"
    "params n\nmap id()(i) = i\n\ngadget rel[q: 3, c: cb+i+1](i, cb):\n  measure 0 -> c[cb]\n  when c[cb]:\n    X(1)\n\nprogram[q: 4, c: 1]:\n  rel(0, 4) @ id()\n"
    "accepted"

  IO.println "═══ record base: 3 refusals + 2 accepts ═══"

/-! ## §11. ★★★★★★ THE THREE HOLES CLAUSE (1d) SHIPPED WITH — 2026-08-19

§10 anchors the FIRST record origin of a unit to that unit's own base.  Three things it did not do
were documented as deliberate incompleteness on 2026-08-18, and a fourth was found while writing
the controls for them.  All four are closed here, each with the fixture that used to be ACCEPTED.

  (i)   **A loop whose record origin does not mention the loop binder** (`recOriginLoopInvariant`).
        `for 0 <= i < n: measure i -> c[0]` passed EVERY clause and wrote one record bit `n`
        times.  `recWrites`' own docstring says a slot in a loop "is one write, not one per trip",
        so `slotWrittenTwice` structurally could not see it.  ⚠ NOT in the documented list of
        three: it was found by trying to refute the claim that the DESCENDING arm was safe.  It is
        direction-blind — `for 4 > k >= 0: measure 0 -> c[cb]` is the same defect — which is why
        "the descending arm refuses" was not the same as "the descending arm is safe".
  (ii)  **Sibling origins that collide** (`recOriginsCollide`) — documented hole (a).  Closed for
        EXACT collisions only; overlaps and gaps remain open and `Err.recOriginsCollide`'s
        docstring says why (a partition needs a per-callee slot COUNT, and `c: K` is a
        base-relative TOP OF RANGE that three gadgets did not declare at all).
  (iii) **A compile-time `if` whose ELSE arm opens the register elsewhere** — documented hole (c).
        The old traversal flattened `.ite` into `.seq`, so the head origin was always the THEN
        arm's and the else arm was seen only by the offset-blind `basedAt` sweep.
  (iv)  **A delegating unit that declares no `c:` at all** (`undeclaredRecords`).  `c:` DEFAULTS
        to `0` and `Err.undeclaredRecords` was reachable only through `measSites`, which has no
        `.call` arm — so `gidneyMeasReverse[q: 3·n](n, cb)`, responsible for all `n` slots,
        declared nothing and passed.  MeasAdder.prog and Lookup.prog now declare `c:` on the three
        gadgets that were silent.

★ Each refusal is paired with an ACCEPT that differs by one token, and every expected value names
the CONSTRUCTOR, so a refusal produced by some other clause cannot be mistaken for this one. -/

private def relSrc : String :=
  "gadget rel[q: 3, c: cb+1](cb):\n  measure 0 -> c[cb]\n  when c[cb]:\n    X(1)\n\n"
private def rel2Src : String :=
  "gadget rel2[q: 3, c: cb+1](cb):\n  measure 2 -> c[cb]\n  when c[cb]:\n    X(1)\n\n"
private def hd : String := "params n\nmap id()(i) = i\n\n"

#eval show IO Unit from do
  let expect (why src verdict : String) : IO Unit := do
    let got := verdictOf src
    if got != verdict then
      throw <| IO.userError s!"clause-(1d) control ({why}): expected {verdict}, got {got}"
    IO.println s!"  ✓ {why} → {got}"

  -- (i) A LOOP-INVARIANT ORIGIN.  Four shapes, one clause: direct/delegated × ascending/descending.
  expect "loop writes c[0] on every trip"
    (hd ++ "program[q: n + 4, c: 4]:\n  for 0 <= i < n:\n    measure i -> c[0]\n")
    "recOriginLoopInvariant"
  -- ★ ATTRIBUTABLE: the identical loop with the slot indexed by the binder.
  expect "same loop, slot indexed by the binder"
    (hd ++ "program[q: n + 4, c: n]:\n  for 0 <= i < n:\n    measure i -> c[i]\n")
    "accepted"
  expect "DESCENDING loop writes c[0] on every trip"
    (hd ++ "program[q: n + 4, c: 4]:\n  for n > i >= 0:\n    measure i -> c[0]\n")
    "recOriginLoopInvariant"
  expect "loop hands its callee the SAME base on every trip"
    (hd ++ relSrc ++ "program[q: 4, c: 4]:\n  for 0 <= i < n:\n    rel(4) @ id()\n")
    "recOriginLoopInvariant"

  -- (ii) COLLISIONS.  ⚠ The `ite` case must stay ACCEPTED: the two arms are ALTERNATIVES, and a
  --      rule that compared them would be a false refusal, not a stronger check.
  expect "the same gadget called twice at the same base"
    (hd ++ relSrc ++ "program[q: 4, c: 4]:\n  rel(4) @ id()\n  rel(4) @ id()\n")
    "recOriginsCollide"
  expect "two DIFFERENT gadgets at the same base"
    (hd ++ relSrc ++ rel2Src ++ "program[q: 4, c: 4]:\n  rel(4) @ id()\n  rel2(4) @ id()\n")
    "recOriginsCollide"
  expect "a direct measure colliding with a callee's base"
    (hd ++ relSrc ++ "program[q: 4, c: 4]:\n  measure 1 -> c[0]\n  rel(4) @ id()\n")
    "recOriginsCollide"
  -- ★ ATTRIBUTABLE ×2: one call alone, and the same two calls as `ite` ALTERNATIVES.
  expect "one call only" (hd ++ relSrc ++ "program[q: 4, c: 4]:\n  rel(4) @ id()\n") "accepted"
  expect "the same two calls in the two arms of an `if`"
    (hd ++ relSrc ++
     "program[q: 4, c: 4]:\n  if n != 0:\n    rel(4) @ id()\n  else:\n    rel(4) @ id()\n")
    "accepted"

  -- (iii) THE ELSE ARM'S OPENING SLOT.  Under the old traversal both files below were ACCEPTED.
  expect "`if`'s else arm opens the register at cb+7"
    (hd ++ relSrc ++ "gadget fork[q: 3, c: cb+8](cb, k):\n  if k != 0:\n    rel(cb) @ id()\n  \
     else:\n    rel(cb+7) @ id()\n\nprogram[q: 4, c: 8]:\n  fork(4, 0) @ id()\n")
    "recBaseDoesNotStartAtBase"
  -- ★ ATTRIBUTABLE: one token — the else arm's offset — moves back to the base.
  expect "both arms open at cb"
    (hd ++ relSrc ++ "gadget fork[q: 3, c: cb+8](cb, k):\n  if k != 0:\n    rel(cb) @ id()\n  \
     else:\n    rel(cb) @ id()\n\nprogram[q: 4, c: 8]:\n  fork(4, 0) @ id()\n")
    "accepted"

  -- (iv) A DELEGATING UNIT THAT DECLARES NOTHING.  This is `gidneyMeasReverse`'s shipped shape.
  expect "gadget delegates its whole band and declares no `c:`"
    (hd ++ relSrc ++ "gadget mid[q: 3](cb):\n  rel(cb) @ id()\n\nprogram[q: 4, c: 1]:\n  \
     mid(4) @ id()\n")
    "undeclaredRecords"
  expect "program delegates its whole band and declares no `c:`"
    (hd ++ relSrc ++ "program[q: 4]:\n  rel(4) @ id()\n")
    "undeclaredRecords"
  -- ★ ATTRIBUTABLE: the same gadget with an honest `c: cb+1`.
  expect "same gadget, honest `c: cb+1`"
    (hd ++ relSrc ++ "gadget mid[q: 3, c: cb+1](cb):\n  rel(cb) @ id()\n\nprogram[q: 4, c: 1]:\n  \
     mid(4) @ id()\n")
    "accepted"

  -- ★ AMBIGUITY had no control at all: `Err.recBaseAmbiguous` was named in §10's tag and never
  --   demanded by any fixture.
  expect "two origins at DIFFERENT base variables"
    (hd ++ relSrc ++ "gadget two[q: 3, c: cb+db+2](cb, db):\n  rel(cb) @ id()\n  rel(db) @ id()\n\n\
     program[q: 4, c: 2]:\n  two(4, 5) @ id()\n")
    "recBaseAmbiguous"

  IO.println "═══ clause (1d): 11 refusals + 5 accepts ═══"

/-! ## §12. ★★★★ THE DESCENDING-LOOP ARM — HOLE (b), AND WHAT IT IS AND IS NOT

`recOriginsB`'s `forRangeDown` arm binds the loop index to its FIRST-TRIP value `hi-1`, and no
`.prog` file uses a descending loop with a record in it.  A control asserting "a descending record
loop is refused" would be a restatement: its expected value is derivable by reading the arm and
nothing else, and it could only fail if the arm were deleted.

★ WHAT IS TESTED INSTEAD IS THE DIRECTION ITSELF, at CLOSED bounds where the descending semantics
(`GateLang.unrollDown`, `(List.range hi).reverse`) fixes the answer independently of the checker:

  * `for 1 > k >= 0:` — the one trip has `k = 0`, so the first write really lands at `cb`  ⇒ ACCEPT;
  * `for 2 > k >= 0:` — the first trip has `k = 1`, so the first write lands at `cb+1`     ⇒ REFUSE;
  * `for 0 <= k < 2:` — the same bound ASCENDING starts at `k = 0`                         ⇒ ACCEPT.

The triple discriminates the two plausible wrong arms: binding to `lo` (an ascending copy-paste)
accepts the second fixture, and binding to `hi` refuses the first.  The third makes the second's
refusal attributable to the DIRECTION rather than to the bound.

⚠⚠ **AND THE ARM IS INCOMPLETE, WHICH IS RECORDED RATHER THAN HIDDEN.**  The semantically CORRECT
descending program — `for n > k >= 0: measure … -> c[cb+n-1-k]`, which writes `cb, cb+1, …` in
TIME order — is REFUSED, because `normE` has no `a+b-b = a` rule and `cb+(n-1)-(n-1)` does not
reduce to `cb`.  So at a SYMBOLIC bound the arm has no correct accepting instance at all.  That is
an expressiveness limit, not an unsoundness, and it is why no `.prog` exercises it. -/

#eval show IO Unit from do
  let expect (why src verdict : String) : IO Unit := do
    let got := verdictOf src
    if got != verdict then
      throw <| IO.userError s!"descending-loop control ({why}): expected {verdict}, got {got}"
    IO.println s!"  ✓ {why} → {got}"
  let dn (loop : String) : String :=
    "params n, m\nmap id()(i) = i\n\ngadget rd[q: 3, c: cb+m](m, cb):\n  " ++ loop ++
    "\n    measure 0 -> c[cb+k]\n\nprogram[q: 4, c: m]:\n  rd(m, 4) @ id()\n"
  expect "descending `1 > k >= 0` — sole trip k=0, opens at cb" (dn "for 1 > k >= 0:") "accepted"
  expect "descending `2 > k >= 0` — first trip k=1, opens at cb+1" (dn "for 2 > k >= 0:")
    "recBaseDoesNotStartAtBase"
  expect "ASCENDING `0 <= k < 2` — first trip k=0, opens at cb" (dn "for 0 <= k < 2:") "accepted"
  -- ⚠ THE DOCUMENTED INCOMPLETENESS, PINNED SO IT CANNOT BE FORGOTTEN: a descending loop that
  --   compensates its index writes cb, cb+1, … in time order and is STILL refused.
  expect "descending, index compensated (`c[cb+n-1-k]`) — correct but REFUSED"
    "params n\nmap id()(i) = i\n\ngadget rd[q: 3, c: cb+n](n, cb):\n  for n > k >= 0:\n    \
     measure 0 -> c[cb+n-1-k]\n\nprogram[q: 4, c: 4]:\n  rd(n, 4) @ id()\n"
    "recBaseDoesNotStartAtBase"
  IO.println "═══ descending loop: 2 refusals + 2 accepts (1 of them a known incompleteness) ═══"

/-! ## §13. ★★★★ THE GRAMMAR'S OWN REFUSALS — THE CLAUSES WITH NO COVERAGE AT ALL

Three properties the surface is supposed to guarantee were enforced ONLY in `parseFile`, and not
one of them had a fixture anywhere in this file: every unit declares `q:`, the old
`qubits`/`records` header lines are gone, and every call carries an explicit `@map`.  All five
`.prog` files satisfy all three, so all three were seen only where they pass.

⚠ THE `@map` ONE MATTERS MOST.  Delete the throw and let a bare `g(n)` default to `MapExpr.idM`
and every other check in this module still passes green — all five files and all fifteen fixtures
write `@ id()` explicitly, so nothing observes the change.  That is a clause with no regression
floor, which is the same defect class as a clause seen only at a permissive input.

⚠ AND `c:` IS *NOT* IN THIS LIST, DELIBERATELY.  `c:` is OPTIONAL in the grammar and defaults to
`0` (`parseGadgetHead`); a unit with no records at all legitimately omits it.  What is now
enforced is narrower and is a CHECKER clause, not a grammar one: a unit that OWNS records must
declare a width (§11 (iv)).  Stating the claim "every unit declares both widths" would be false. -/

#eval show IO Unit from do
  let expect (why src verdict : String) : IO Unit := do
    let got := verdictOf src
    if got != verdict then
      throw <| IO.userError s!"grammar control ({why}): expected {verdict}, got {got}"
    IO.println s!"  ✓ {why} → {got}"
  expect "gadget with no `q:`"
    "params n\nmap id()(i) = i\n\ngadget g[c: 1](n):\n  measure 0 -> c[0]\n\n\
     program[q: n + 4, c: 1]:\n  g(n) @ id()\n" "parse error"
  expect "old `qubits <expr>` header line"
    "params n\nqubits n + 4\nmap id()(i) = i\n\nprogram[q: n + 4, c: 1]:\n  measure 0 -> c[0]\n"
    "parse error"
  expect "old `records <expr>` header line"
    "params n\nrecords 4\nmap id()(i) = i\n\nprogram[q: n + 4, c: 1]:\n  measure 0 -> c[0]\n"
    "parse error"
  expect "bare call with no `@map`"
    (hd ++ relSrc ++ "program[q: 4, c: 4]:\n  rel(4)\n") "parse error"
  expect "`uncompute` with no `@map`"
    (hd ++ "gadget safe[q: 4](n):\n  CCX(0, 1, 2)\n\nprogram[q: n + 4, c: 4]:\n  \
     uncompute safe(n)\n") "parse error"
  -- ★ ATTRIBUTABLE: the same file with `q:`, no legacy header, and the map written out.
  expect "all three present"
    (hd ++ relSrc ++ "program[q: 4, c: 4]:\n  rel(4) @ id()\n") "accepted"
  IO.println "═══ grammar: 5 refusals + 1 accept ═══"

end Exercise.ParserCheck
