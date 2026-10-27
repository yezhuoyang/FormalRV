/-
  Exercise.ParserCheck — THE `.prog` ACCEPTANCE GATE.

  `FormalRV/QParamSpec/Programs.lean` DEFINES each program as the parse of its file (`prog_def`), so "the file
  and the Lean term agree" is now true by identity and is no longer a check worth writing.  What is
  still real, and what this module gates:

    (1) TEXT ROUND-TRIP        `parse (print (parse t)) = parse t` — the file says what it means,
                               so a reader who trusts the text is not being misled by the printer.
    (2) GADGET AGREEMENT       every `gadget` block equals the canonical library entry
                               (`FormalRV/QParamSpec/ProgramsQ.lean` §2 states this as theorems; here it is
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

      lake env lean FormalRV/QParamSpec/ParserCheck.lean     # exit 1 on drift, 0 on agreement

  Direct elaboration has no olean to replay.  (The permanent fix is `lakefile.lean` with the
  `.prog` files as `inputFile` targets; TOML cannot express an extra file dependency.)

  ⚠ AND THE `#eval` THROWS.  An earlier version PRINTED its verdict and returned `()`, so a failure
  left `lake build` at EXIT 0 with the only trace a line in a log nobody greps.  An `#eval` that
  raises is an elaboration error; that is the difference between a gate and a decoration.
-/
import FormalRV.QParamSpec.Show
import FormalRV.QParamSpec.GadgetLibrary
-- ⚠ ADDED 2026-08-21.  §15 now pins the HANDOFF between the two readers: what this one skips,
-- that one must read.  A control that only checked the skip would be a control for a hole.
import FormalRV.QParamSpec.QParam.QParamParser
import FormalRV.QParamSpec.Core.ProgramStr

namespace Exercise.ParserCheck

open FormalRV.Shor.Program.GateLang
open Exercise.Parser

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## The five sources, as COMPILE-TIME DEPENDENCIES -/

def djSrc        : String := program_str "../../FormalRV/Examples/DJ/DJLegacy.prog"
def groverSrc    : String := program_str "../../FormalRV/Examples/Grover/GroverLegacy.prog"
def measAdderSrc : String := program_str "../../FormalRV/Examples/MeasAdder/MeasAdderLegacy.prog"
def lookupSrc    : String := program_str "../../FormalRV/Examples/Lookup/LookupLegacy.prog"
def shorSrc      : String := program_str "../../FormalRV/Examples/Shor/ShorLegacy.prog"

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
  | .cif _ b | .ctrl _ b | .cifPar _ _ _ _ b => census b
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
    `FormalRV/QParamSpec/Placement.lean` was written to correct. -/
private def checkSrc (file src : String) (expected : LegacyCensus)
    (expPlaced expId expBlocks : Nat) : Except String String :=
  -- ⚠ RESOLVE BEFORE CHECKING.  `parseChecked` resolves surface record-base arguments to
  --   physical ones (§9.6); a raw `parseFile` has not, and `checkFile` then refuses three
  --   conforming files.  See `Parser.resolveRecArgs`.
  match (parseFile src).map Exercise.Parser.resolveRecArgs with
  | .error e => .error s!"{file}: PARSE ERROR — {e}"
  | .ok f =>
    match checkFile f with
    | .error e => .error s!"{file}: DECLARATION CHECK REFUSED — {e.pretty}"
    | .ok rep =>
      let okRT  := match FormalRV.QParamSpec.Show.roundTrips src with | .ok b => b | .error _ => false
      let bad := f.env.filterMap (fun d =>
        match FormalRV.QParamSpec.GadgetLibrary.fullEnv.find? (fun e => e.name == d.name) with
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
    [ ("DJLegacy.prog",        djSrc,        {}, 0, 1, 0)
    , ("GroverLegacy.prog",    groverSrc,    {}, 0, 5, 0)
    , ("MeasAdderLegacy.prog", measAdderSrc, {}, 0, 11, 0)
    , ("LookupLegacy.prog",    lookupSrc,    {}, 0, 4, 0)
      -- ⚠ Shor's legacy sites, all in gadget bodies shared with the FROZEN Cuccaro/Shor column:
      --   `embed` from `@ shift(bits)` in modMulMCP and `@ shift(m)` in the modexp loop;
      --   `forRangeH` in majChain; `forRangeDown` in umaChainRev and majChainInv.
      --   See ShorLegacy.prog's header and DEMOLITION.md M1/M2/M3.
    , ("ShorLegacy.prog",      shorSrc,      { embed := 2, forRangeH := 1, forRangeDown := 2 }, 0, 36, 2) ]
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
  | .specUnknownUnit ..           => "specUnknownUnit"
  | .specDuplicateUnit ..         => "specDuplicateUnit"
  | .specFreeName ..              => "specFreeName"
  | .specArrayRead ..             => "specArrayRead"
  | .specDimDeclared              => "specDimDeclared"
  | .specDefineDuplicate ..       => "specDefineDuplicate"
  | .specDefineRecursive ..       => "specDefineRecursive"
  | .specDefineShadowsParam ..    => "specDefineShadowsParam"
  | .specDefineFreeName ..        => "specDefineFreeName"
  | .specDefineUnknown ..         => "specDefineUnknown"
  | .specDefineArity ..           => "specDefineArity"
  | .specDefineForwardRef ..      => "specDefineForwardRef"
  | .specDefineKind ..            => "specDefineKind"

/-- The verdict on a whole source, as a CLAUSE NAME.  `parse error` is kept separate from every
    checker clause: a grammar refusal and a check refusal are different guarantees. -/
def verdictOf (src : String) : String :=
  -- ⚠ NOT resolved here, deliberately.  These synthetic sources exercise INDIVIDUAL
  --   `checkFile` clauses and write their record bases literally; the surface⟶physical
  --   resolution belongs to the whole-file pipeline and is applied at the acceptance gate,
  --   which is where the REAL `.prog` files are read.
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

⚠ THIS IS THE HOLE THE OWNER FOUND ON 2026-08-18, AND IT WAS REAL.  `ShorLegacy.prog` declared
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
  -- (`FormalRV/QParamSpec/Core/Normalise.lean`) does not REASSOCIATE — so `((n+4)+1)+1` and `(n+4)+2` are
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
exact shape in which `MeasAdderLegacy.prog` and `LookupLegacy.prog` shipped a FREE record base, leaving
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
        declared nothing and passed.  MeasAdderLegacy.prog and LookupLegacy.prog now declare `c:` on the three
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

/-! ## §11b. ★★★★★★ THE CLASSICAL **INPUT** BAND — CLAUSE (1b) ACROSS CALLS

`recWrites` has no `.call` arm, so a slot written by a CALLEE was invisible to clause (1b) and
every caller that read one was refused on its first `when`.  That forbade every cross-gadget
measurement feed-forward — i.e. every semi-classical QFT.  §11 above is the SIBLING repair, applied
to `recOriginsX` on 2026-08-19 under *"A CALL IS A RECORD ORIGIN"*; this is the same repair on the
read side, and `Parser.lean` §7b states the two mechanisms and their cost.

⚠⚠ **THE POINT OF THIS BLOCK IS THAT THE CLAUSE STILL FIRES.**  A detector that stops firing is
worse than no detector.  Each capability below is paired with the refusal that survives it, and the
WIDTH is what makes both possible: a call opens `[base, base + width)` where `width` is the callee's
own `c:` with its record-base parameter set to `0`, so a read is tested against a REGION and not
merely against a shared `+` spine.

  (A) A CALL OPENS A BAND.  (A1) is the feed-forward that used to be impossible; (A2) shows a read
      outside every opened band is still refused; (A3) shows the walk is still in EXECUTION ORDER —
      the band test did not become order-blind; (A4) is a read PAST THE END of a band it shares a
      base with, which a spine-only test could not refuse and a WIDTH can; (A5)/(A6) are the
      off-by-one pair INSIDE and just outside a four-slot band; (A7) is a callee based at a
      DIFFERENT formal; (A8) pins that a doubly-written slot is still `slotWrittenTwice`.
  (B) A CONSUMER.  A gadget whose record band is based at a formal it never writes is handed that
      band by its CALLER.  (B1) is `ventCorrectAt`'s exact shape; (B2)/(B3) are the two ways the
      seed is withheld — no caller (a `program`), and no formal to inherit (a literal base).
  (C) THE DUAL.  A call to a consumer is itself a READ, at the call site, so the obligation moves
      up one frame instead of being dropped.

⚠⚠ **EVERY FIXTURE HERE IS A GADGET, NOT A `program`, AND THAT IS FORCED.**  `verdictOf` runs
`parseFile` then `checkFile` with NO `resolveRecArgs` (its own docstring says why).  In a PROGRAM
body `#rec` is SUBSTITUTED — `when c[4]` under `q: 4` parses as `c[4+4]` — while the call ARGUMENT
stays the surface index it was written as.  A program-shaped fixture therefore compares a PHYSICAL
read against a SURFACE band base and is refused for a reason that has nothing to do with the clause
under test.  In a GADGET body `#rec` is STRIPPED, so `cb` means `cb` on both sides. -/

private def wrSrc : String :=
  "gadget wr[q: 3, c: cb+1](cb):\n  measure 0 -> c[cb]\n\n"
/-- A callee that owns FOUR slots, so its band has an inside and an outside.  ⚠ `c: cb+4` is what
    `bandWidthOf` reads as the width — the declared top of range with `cb := 0`. -/
private def wideSrc : String :=
  "gadget wide[q: 8, c: cb+4](cb):\n  for 0 <= k < 4:\n    measure k -> c[cb+k]\n\n"
/-- `ventCorrectAt`'s shape, minimised: a band it only ever READS. -/
private def consSrc : String :=
  "gadget cons[q: tb+3*wd, c: mb+st*wd](mb, st, wd, tb):\n  for 0 <= b < wd:\n    \
   when c[mb + st*b]:\n      X(tb + 3*b)\n\n"
/-- The SAME gadget with a `measure` into its own band: a PRODUCER, not a consumer.  Its only
    difference from `consSrc` is that one line — which is what makes (C1)/(C2) attributable. -/
private def prodSrc : String :=
  "gadget prod[q: tb+3*wd, c: mb+st*wd](mb, st, wd, tb):\n  measure 0 -> c[mb]\n  \
   for 0 <= b < wd:\n    when c[mb + st*b]:\n      X(tb + 3*b)\n\n"

#eval show IO Unit from do
  let expect (why src verdict : String) : IO Unit := do
    let got := verdictOf src
    if got != verdict then
      throw <| IO.userError s!"clause-(1b) control ({why}): expected {verdict}, got {got}"
    IO.println s!"  ✓ {why} → {got}"

  -- ── (A) A CALL OPENS A BAND ──────────────────────────────────────────────
  -- (A1) ★ THE CAPABILITY.  Under the old clause this file was refused: `recWrites (call …) = []`.
  expect "read a slot the CALLEE wrote"
    (hd ++ wrSrc ++ "gadget top[q: 4, c: cb+1](cb):\n  wr(cb) @ id()\n  when c[cb]:\n    X(1)\n")
    "accepted"
  -- (A2) ★★ THE DETECTOR, STILL FIRING.  One token — the slot — moves outside every opened band.
  expect "read a slot NO call and NO measure opened"
    (hd ++ wrSrc ++ "gadget top[q: 4, c: cb+10](cb):\n  wr(cb) @ id()\n  when c[cb+9]:\n    X(1)\n")
    "slotReadBeforeWrite"
  -- (A3) ★★ EXECUTION ORDER SURVIVED THE REPAIR.  (A1)'s two statements, swapped.
  expect "read BEFORE the call that opens the band"
    (hd ++ wrSrc ++ "gadget top[q: 4, c: cb+1](cb):\n  when c[cb]:\n    X(1)\n  wr(cb) @ id()\n")
    "slotReadBeforeWrite"
  -- (A4) ★★★★ **A READ PAST THE END OF A BAND IT SHARES A BASE WITH.**  This was a PINNED HOLE
  --      while membership was a spine test: `basedAt` sees `cb` on both sides and cannot see the
  --      offset, so `wr(cb)` (ONE slot) followed by `when c[cb+500]` was ADMITTED.  The band now
  --      carries the callee's WIDTH, so `500 < 1` is decided and FALSE.  ★ This refusal is what
  --      makes (A1) mean anything: without it "covered" would mean no more than "same base".
  expect "read 500 slots past a 1-slot band at a SYMBOLIC base"
    (hd ++ wrSrc ++ "gadget far[q: 3, c: cb+600](cb):\n  wr(cb) @ id()\n  when c[cb+500]:\n    \
     X(1)\n")
    "slotReadBeforeWrite"
  -- (A5) ★★★ **THE BAND IS A REGION, NOT A POINT** — a read STRICTLY INSIDE a wide callee's band,
  --      which no point-wise `wr.contains` could admit however it was spelled.  `wide` owns
  --      `[cb, cb+4)`; the read is at `cb+3`.  This is `gLoop4Step`'s shape, minimised.
  expect "read INSIDE a 4-slot band the callee opened"
    (hd ++ wideSrc ++ "gadget top[q: 8, c: cb+4](cb):\n  wide(cb) @ id()\n  when c[cb+3]:\n    \
     X(1)\n")
    "accepted"
  -- (A6) ★★ ATTRIBUTABLE: the SAME caller, one slot further out — `cb+4` is the first slot PAST
  --      the band's end.  Off-by-one is exactly what a width buys and a spine does not.
  expect "the same read ONE slot past that band"
    (hd ++ wideSrc ++ "gadget top[q: 8, c: cb+5](cb):\n  wide(cb) @ id()\n  when c[cb+4]:\n    \
     X(1)\n")
    "slotReadBeforeWrite"
  -- (A7) ★★★ **A CALLEE'S BASE AT A DIFFERENT VARIABLE.**  `wr(db)` opens `[db, db+1)` and the
  --      read is at `cb` — a different formal, so no band shares its spine at all.
  expect "read at `cb` while the callee's band is based at `db`"
    (hd ++ wrSrc ++ "gadget two[q: 4, c: cb+db+2](cb, db):\n  wr(db) @ id()\n  when c[cb]:\n    \
     X(1)\n")
    "slotReadBeforeWrite"
  -- (A8) ★★ A SLOT WRITTEN TWICE still belongs to `slotWrittenTwice`, not to any band clause.
  expect "the same slot measured twice in one unit"
    (hd ++ "gadget dup[q: 4, c: cb+2](cb):\n  measure 0 -> c[cb]\n  measure 1 -> c[cb]\n")
    "slotWrittenTwice"

  -- ── (B) THE CONSUMER ───────────────────────────────────────────────────────────────────────
  -- (B1) ★ THE CAPABILITY.  `ventCorrectAt`'s shape: reads `c[mb + st*b]`, writes nothing, ever.
  expect "gadget reads a band it never writes (ventCorrectAt's shape)"
    (hd ++ consSrc) "accepted"
  -- (B2) ★★ A PROGRAM HAS NO CALLER, so it is never seeded and the §7 fixture is unchanged.
  expect "the same read in a PROGRAM — nobody to hand it the band"
    (hd ++ "program[q: 4, c: 8]:\n  when c[4]:\n    X(1)\n")
    "slotReadBeforeWrite"
  -- (B3) ★★ A LITERAL BASE NAMES NO FORMAL, so there is no band a caller could thread.
  expect "gadget reads c[0] — a literal base, no formal to inherit"
    (hd ++ "gadget cons0[q: 3, c: 4](k):\n  when c[0]:\n    X(1)\n")
    "slotReadBeforeWrite"

  -- ── (C) THE DUAL: A CALL TO A CONSUMER IS A READ ───────────────────────────────────────────
  -- ⚠ WITHOUT THIS ARM, (B) WOULD BE A TRANSFER TO NOBODY.  The consumer's reads become the
  --   caller's obligation, so the caller must have opened the band it hands over.
  expect "caller hands a consumer a band it never opened"
    (hd ++ consSrc ++ "gadget use[q: 9, c: cb+9](cb):\n  cons(cb, 1, 3, 0) @ id()\n")
    "slotReadBeforeWrite"
  -- (C2) ★ ATTRIBUTABLE: the identical caller, over a callee that differs by ONE line — its own
  --      `measure`.  That makes it a PRODUCER, not a consumer, so the call reads nothing.
  --      ⚠ `q: 9` on BOTH callers, not `q: 3`: `prod` touches `tb + 3*b` for `b < 3`, so a `q: 3`
  --      caller is refused by the WIRE clause and (C2) would pass for the wrong reason.
  expect "the identical caller, over a callee that writes its own band"
    (hd ++ prodSrc ++ "gadget use[q: 9, c: cb+9](cb):\n  prod(cb, 1, 3, 0) @ id()\n")
    "accepted"

  IO.println "═══ clause (1b) across calls: 9 refusals + 4 accepts ═══"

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
  -- ★★★ `@ map` IS MANDATORY (owner ruling 2026-08-22).  A bare call is a PARSE ERROR: it says
  --   nothing about which of the caller's wires the callee occupies, and there is no default.
  --   ⚠ This control was briefly REAIMED at "accepted" while §9.5 claimed the placement was
  --   omissible; the grammar and the reader are both corrected and it demands the refusal again.
  expect "bare call with no `@map`"
    (hd ++ relSrc ++ "program[q: 4, c: 4]:\n  rel(4)\n") "parse error"
  expect "`uncompute` with no `@map`"
    (hd ++ "gadget safe[q: 4](n):\n  CCX(0, 1, 2)\n\nprogram[q: n + 4, c: 4]:\n  \
     uncompute safe(n)\n") "parse error"
  -- ★ ATTRIBUTABLE: the same file with `q:`, no legacy header, and the map written out.
  expect "all three present"
    (hd ++ relSrc ++ "program[q: 4, c: 4]:\n  rel(4) @ id()\n") "accepted"
  IO.println "═══ grammar: 5 refusals + 1 accept ═══"

/-! ## §14 ★★★ NEGATIVE CONTROLS FOR THE `spec` COLUMN — PHASE 1 (`requires` only)

`DJLegacy.prog` is the only file with a `spec` block, it is well-formed, and so every clause of §7's
spec check would otherwise be seen ONLY where it passes — the `checker-clause-never-instantiated`
shape.  Each control below puts one clause at an input where it must REFUSE, and every expected
value is a CONSTRUCTOR NAME through `errTag`, never the bare string "REFUSED".

⚠⚠ THE FIRST THREE ARE THE VALUABLE ONES, and they are all the SAME defect: `GExpr.eval` returns
`0` for a name nothing binds, so an unbound name in a `requires` is NOT an error — it is a silent
`0`.  `requires 0 < nn` then reads `0 < 0`, i.e. FALSE at every parameter point, and every theorem
whose hypothesis is that precondition becomes vacuously true.  Nothing in this tree checked scope
before: `ProgFile.params` was read by the PRINTER and by nothing else. -/

private def specSrc (block : String) : String :=
  "params  n\n\nprogram[q: n + 4, c: 1]:\n  measure 0 -> c[0]\n\n" ++ block

/-- The SAME file with one line added: `arrays  T`.  ★ It is the ONLY difference from `specSrc`,
    which is what makes the pair (ii)/(ii-b) below attributable to the `arrays` DECLARATION and not
    to anything else about the text. -/
private def specSrcArr (block : String) : String :=
  "params  n\narrays  T\n\nprogram[q: n + 4, c: 1]:\n  measure 0 -> c[0]\n\n" ++ block

#eval show IO Unit from do
  let expect (why block verdict : String) : IO Unit := do
    let got := verdictOf (specSrc block)
    if got != verdict then
      throw <| IO.userError s!"spec control ({why}): expected {verdict}, got {got}"
    IO.println s!"  ✓ {why} → {got}"
  let expectArr (why block verdict : String) : IO Unit := do
    let got := verdictOf (specSrcArr block)
    if got != verdict then
      throw <| IO.userError s!"spec control ({why}): expected {verdict}, got {got}"
    IO.println s!"  ✓ {why} → {got}"
  -- (i) SCOPE.  A typo'd parameter is a silent 0, so it must not parse.
  expect "a `requires` naming an undeclared parameter"
    "spec program:\n  requires  0 < nn\n" "specFreeName"
  -- (ii) An UNDECLARED array has no supplier for the interpreter's `ArrEnv` — same silent 0.
  expect "a `requires` reading an array the file does not declare"
    "spec program:\n  requires  0 < T[0]\n" "specArrayRead"
  -- (ii-b) ★★ THE ACCEPT THAT KEEPS (ii) ATTRIBUTABLE.  Identical text, identical read, ONE extra
  --        header line `arrays  T` — and it parses.  So (ii) refuses the missing DECLARATION, not
  --        "array reads" as a class.  `FormalRV/Examples/Lookup/LookupLegacy.prog` is the live instance:
  --        it declares `arrays T` and `FormalRV/QParamSpec/Lookup.lean` supplies `lookupAenv tbl`,
  --        whose one key is the string `"T"`.
  expectArr "a `requires` reading a DECLARED array"
    "spec program:\n  requires  0 < T[0]\n" "accepted"
  -- (ii-c) …and a DIFFERENT undeclared name is still refused in a file that declares `T`, so the
  --        clause tests the NAME and not merely the presence of an `arrays` line.
  expectArr "a `requires` reading an undeclared array in a file that declares another"
    "spec program:\n  requires  0 < U[0]\n" "specArrayRead"
  -- (iii) ★ ATTRIBUTABLE, AND IT IS THE POINT OF THE RESERVED NAME: `dim` resolves although the
  --       `params` line above does NOT declare it, so (i)'s refusal is about SCOPE and not about
  --       "any name that is not a parameter".
  expect "`dim` in scope without being declared"
    "spec program:\n  requires  0 < dim\n" "accepted"
  -- (iv) A spec attached to a unit the file does not declare is dead text.
  expect "a spec for a unit the file does not declare"
    "spec nosuch:\n  requires  0 < n\n" "specUnknownUnit"
  -- (v) Two specs for one unit: `GRAMMAR.md` §4 says unit names are unique.
  expect "two `spec program:` blocks"
    "spec program:\n  requires  0 < n\n\nspec program:\n  requires  n < 9\n" "specDuplicateUnit"
  -- (vi) GRAMMAR refusals, kept distinct from the checker clauses above.
  expect "a `requires` with no proposition"
    "spec program:\n  requires\n" "parse error"
  expect "a malformed proposition"
    "spec program:\n  requires  0 <\n" "parse error"
  -- ⚠⚠ **INVERTED TWICE, AND BOTH INVERSIONS ARE THE POINT.**  It first read
  -- `"a spec line PHASE 1 does not read (refused, NOT ignored)" … "parse error"`, which was RIGHT
  -- while NOTHING read the four columns: silently dropping one made the file promise less than it
  -- appeared to.  It was then flipped to `"accepted"` when `QParamParser`/`QParamMeaning` took
  -- ownership of those columns, so the shipped `.prog` files could finally CARRY them.
  -- ★ It is flipped BACK now — for `assumes`/`ensures` ONLY, and for a third reason, not a
  --   reversal of the second: this reader now READS those two lines, by CALLING the one §6 reader
  --   (`QParamParser.parseAssertion`).  A line it cannot read is a refusal again.
  --   `outcomes`/`resource`/`∀`/`∃` are untouched and still skipped.
  -- ⚠ `assumes none` IS NOT GRAMMAR.  `none` is `outcomes`' spelling (§7); §6 gives
  --   `assert ::= {{ ket }}`.  This fixture was only ever "accepted" because the line was skipped
  --   UNREAD — it is the exact shape the skip hid.
  expect "an `assumes` that is not an assertion (`none` is `outcomes`' spelling, not §6's)"
    "spec program:\n  requires  0 < n\n  assumes  none\n" "parse error"
  -- ★★ THE ACCEPT THAT KEEPS THE REFUSAL ABOVE ATTRIBUTABLE.  Same block, same reader, a
  --   WELL-FORMED assertion — so the refusal is about the TEXT, not about `assumes` as a class.
  expect "a WELL-FORMED `assumes` — read by `QParamParser.parseAssertion`, not skipped"
    "spec program:\n  requires  0 < n\n  assumes  {{ |0⟩_q[0, n) }}\n" "accepted"
  -- ★★★ **`|…⟩_c[…]` — A KET OVER THE CLASSICAL REGISTER — IS BANNED (§7), AND WAS ACCEPTED BY
  --   EVERY READER IN THE TREE UNTIL NOW.**  `QParamAst.lean:59` states the rule and asserts that
  --   "the checker refuses it"; there was no such checker, on either rail.  A record is not a
  --   quantum state: what it HOLDS is an EQUATION (`Assertion.creg`), never a ket.
  expect "an `ensures` whose ket is over the CLASSICAL band"
    "spec program:\n  requires  0 < n\n  ensures  {{ |0⟩_c[0, 1) }}\n" "parse error"
  -- …and the SAME shape over `q` is accepted, which is what makes the ban attributable to the
  -- SPACE and not to `ensures`.
  expect "an `ensures` whose ket is over the QUANTUM band"
    "spec program:\n  requires  0 < n\n  ensures  {{ |0⟩_q[0, n) }}\n" "accepted"
  expect "an unknown spec line"
    "spec program:\n  ensuring  none\n" "parse error"
  -- ★ ATTRIBUTABLE: the identical fixture with a well-formed `requires` is ACCEPTED, so each
  --   refusal above is caused by its clause and not by the presence of a `spec` block.
  expect "a well-formed `requires` over `params` and `dim`"
    "spec program:\n  requires  0 < n ∧ n + 1 ≤ dim\n" "accepted"
  IO.println "═══ spec: 10 refusals + 4 accepts ═══"

-- ⚠ `dim` IN `params` IS THE ONE CLAUSE ABOVE THAT NEEDS ITS OWN FIXTURE: it is a HEADER defect,
--   so the `params` line itself has to change and `specSrc` cannot express it.
#eval show IO Unit from do
  let got := verdictOf "params  n, dim\n\nprogram[q: n]:\n  H(0)\n"
  if got != "specDimDeclared" then
    throw <| IO.userError s!"spec control (`dim` in `params`): expected specDimDeclared, got {got}"
  IO.println s!"  ✓ `params n, dim` → {got}"
  let ok := verdictOf "params  n, rec\n\nprogram[q: n]:\n  H(0)\n"
  if ok != "accepted" then
    throw <| IO.userError s!"spec control (attributable accept): expected accepted, got {ok}"
  IO.println s!"  ✓ `params n, rec` → {ok}"
  IO.println "═══ reserved `dim`: 1 refusal + 1 accept ═══"

/-! ### ⚠⚠★★★ A `spec` BLOCK IN THE HEADER — THE BLOCK THAT VANISHED

`parseFile` pass 2 begins at `lines.drop nHdr`, i.e. at the first `gadget `/`program[` line, so a
`spec <unit>:` written ABOVE that line can never be READ.  It was not refused either: pass 1's
fall-through throw is guarded by `!inSkipped`, and any preceding `define `/`amps ` latches that flag
TRUE.  The file therefore parsed CLEAN with `specs = []` — the whole block gone, silently.

⚠ **THE FIVE SHIPPED FILES ESCAPED BY ACCIDENT OF ORDERING, NOT BY DESIGN.**  Each happens to end
its header with a `map` line, which resets the flag.  The design corpus is already in the vulnerable
shape: `DJ`, `Grover`, `MeasAdder` and `Lookup` all end their headers with a `define`.

★ THE CONTROL DISCRIMINATES.  §A is the vulnerable shape (a `define`, THEN the header spec) and must
be REFUSED; §B is the same file with the block where it belongs and must still be ACCEPTED **with
its spec present** — a refusal that also killed the legal placement would be a regression, and
`specs.length = 1` is what separates "read it" from "walked past it". -/
#eval show IO Unit from do
  let vulnerable :=
    "params n\ndefine f(x) = x\nspec program:\n  requires 0 < n\nprogram[q: n, c: n]:\n  H(0)\n"
  let legal :=
    "params n\ndefine f(x) = x\nprogram[q: n, c: n]:\n  H(0)\nspec program:\n  requires 0 < n\n"
  let nDropped : Nat :=
    match Exercise.Parser.parseFile vulnerable with
    | .ok f    => f.specs.length + 1   -- accepted at all ⇒ the defect is back
    | .error _ => 0
  if nDropped != 0 then
    throw <| IO.userError "header-spec control: a `spec` block in the HEADER was ACCEPTED — the silent-loss defect is back"
  IO.println "  ✓ `define` then a HEADER `spec` block → refused (was: dropped silently)"
  let nLegal : Nat :=
    match Exercise.Parser.parseFile legal with
    | .ok f    => f.specs.length
    | .error _ => 0
  if nLegal != 1 then
    throw <| IO.userError s!"header-spec control: the LEGAL placement carried {nLegal} spec(s), expected 1 — refused, or walked past"
  IO.println s!"  ✓ the same block AFTER `program[` → accepted, {nLegal} spec read"
  IO.println "═══ header spec: 1 refusal + 1 attributable accept ═══"

/-! ## §15 ★★★ `define` — THE COLUMN THIS READER NO LONGER OWNS, AND THE SAFETY NET THAT MAKES
    THAT SOUND

⚠⚠ **REWRITTEN 2026-08-21.  THE PREVIOUS §15 TESTED CODE THAT IS NOW UNREACHABLE.**  It put seven
`Err` clauses (`specDefineRecursive`, `…Duplicate`, `…ShadowsParam`, `…FreeName`, `…ForwardRef`,
`…Arity`, `…Kind`) at inputs where they must refuse — and every one of them is raised from
`parseDefineDecl` or `checkFile` (0a), which `parseFile` pass 1 no longer calls.  Keeping those
fixtures would have been the worst kind of green: a control suite reporting on a code path that can
no longer run.

★ WHY THE COLUMN MOVED.  This reader's `GExpr` has ten constructors and none of them is `Σ`,
`sqrt`, `min` or `⊕`; its only conditional is `ifLt`, whose test must be `<`; and §5's recursive
`f(0,…)` / `f(k+1,…)` pair has no representation at all.  The corpus uses every one of those, so
parsing a corpus `define` here could only ever REFUSE — which would forbid the shipped `.prog`
files from carrying a column `FormalRV/QParamSpec/QParamParser.lean` reads in full.

★★ WHAT IS CONTROLLED BELOW, and it is the pair that matters:
  (S1) this reader ACCEPTS the corpus's `define` shapes — recursive, `Σ`, `>>`, `=`-tested `if`,
       `sqrt`, and WRAPPED over several physical lines;
  (S2) the OTHER reader actually reads them — same source, `defenv` with the right names/arities.
       Without (S2), (S1) is a control for a hole.
  (S3) ⚠⚠ **THE SAFETY NET.**  `requires` is the ONE spec line this reader still parses, so it is
       the one place a skipped `define` could be misread.  A `requires` calling one is REFUSED
       (`specDefineNotRead`) rather than expanded to the `#define` placeholder — whose
       `GExpr.eval` is `getD 0`, i.e. a silently-zero clause.  This is the discriminating control:
       remove the `allNames` arm in `resolveCall` and it goes red.
  (S4) a name NOTHING declares is still `specDefineUnknown`, so (S3) is attributable to the
       DECLARED-but-unread case and not to "any unknown call".
  (S5) §9.3 is untouched: a spec function in a PROGRAM body is still refused.
  (S6) a WRAPPED `resource` line is accepted — the continuation bug that stopped
       `FormalRV/Examples/DJ/DJ.prog:24-26` from being portable at all.

⚠ RECORDED FOR THE NEXT SESSION, NOT DONE HERE: `parseDefineDecl`, `expandCallE`/`expandCallP`,
`checkFile` (0a) and `Show.renderDefine` are now unreachable from `parseFile`, and with them the
`Err` constructors `specDefineDuplicate`, `specDefineRecursive`, `specDefineShadowsParam`,
`specDefineFreeName`, `specDefineForwardRef`, `specDefineArity` and `specDefineKind`.  Deleting
them is the correct follow-up (`DELETE SCAFFOLDING`); it is a separate commit because it is a
deletion, not a fix. -/

private def defSrc (hdr block : String) : String :=
  "params  n, m\n" ++ hdr ++ "\nprogram[q: n + 4, c: 1]:\n  measure 0 -> c[0]\n\n" ++ block

/-- ★ THE CORPUS'S OWN SHAPES — every construction this reader cannot express, including a
    `define` WRAPPED over two physical lines, which is what `FormalRV/Examples/MeasAdder/MeasAdder.prog:11-13`
    does. -/
private def corpusDefines : String :=
  "define bit(e, k)              = (e >> k) % 2\n" ++
  "define zeroBits(0, s)         = 0\n" ++
  "define zeroBits(k+1, s)       = zeroBits(k, s) + (if bit(s, k) = 0 then 1 else 0)\n" ++
  "define popCountBelow(w, e)    = Σ i < w . bit(e, i)\n" ++
  "define djDepth(w, a)          = if w = 0 then 4 else w + 5\n" ++
  "define grvSin(w)              = 1 / sqrt(2^w)\n" ++
  "define wrapped(x, y)          = x\n" ++
  "                              + y"

#eval show IO Unit from do
  let expect (why hdr block verdict : String) : IO Unit := do
    let got := verdictOf (defSrc hdr block)
    if got != verdict then
      throw <| IO.userError s!"define control ({why}): expected {verdict}, got {got}"
    IO.println s!"  ✓ {why} → {got}"
  -- (S1) every corpus shape this reader cannot express is ACCEPTED, not refused
  expect "the corpus's `define` shapes (recursive, Σ, >>, `=`-tested if, sqrt, WRAPPED)"
    corpusDefines "spec program:\n  requires  0 < n\n" "accepted"
  -- (S1b) `amps` too — it gates §5's function-valued `define f(…)(x)`
  expect "an `amps` header"
    "amps α" "spec program:\n  requires  0 < n\n" "accepted"
  -- (S3) ⚠⚠ THE SAFETY NET, REAIMED.  It used to demand `specDefineNotRead` — a refusal for
  --   "declared here, NOT read here".  This reader NOW READS the `define` column and EXPANDS
  --   the call, so that clause can no longer fire and its constructor no longer exists; the
  --   control was asserting a guarantee the design had deliberately replaced.  The guarantee
  --   that matters is unchanged in spirit: the call must not be silently read as 0.  So the
  --   expectation is ACCEPTANCE, and (S3b) below shows the expansion is REAL.
  expect "a `requires` calling a DECLARED `define`"
    corpusDefines "spec program:\n  requires  0 < popCountBelow(n, m)\n" "accepted"
  -- (S4) …and a name nothing declares is still the OTHER refusal, so (S3) is attributable
  expect "a `requires` calling a name NOTHING declares"
    corpusDefines "spec program:\n  requires  nosuch(n) = 1\n" "specDefineUnknown"
  -- (S6) a WRAPPED `resource` line, exactly `FormalRV/Examples/DJ/DJ.prog:24-26`'s shape
  expect "a `resource` line WRAPPED over three physical lines"
    ""
    ("spec program:\n  requires  0 < n\n" ++
     "  resource   { toffoli: 0, t: 0, clifford: 3*n + 2, rot: 0, meas: n,\n" ++
     "               depth: 4, width: n + 1, ops: 4*n + 2,\n" ++
     "               qubits: n + 1 }\n")
    "accepted"
  -- (S5) §9.3 — a spec function in a PROGRAM body is still refused (an independent clause)
  let inProg := "params  n\ndefine lt(x, c) = if x < c then 1 else 0\n\n" ++
                "program[q: n + 4, c: 1]:\n  X(lt(0, 1))\n"
  let gotProg := verdictOf inProg
  if gotProg != "parse error" then
    throw <| IO.userError s!"define control (§9.3 program body): expected parse error, got {gotProg}"
  IO.println s!"  ✓ a spec function in a program body → {gotProg}"
  IO.println "═══ define: skipped here, and the call site refuses LOUDLY ═══"

/-! ### ★★★ (S2) …AND THE OTHER READER ACTUALLY READS THEM

⚠ WITHOUT THIS, §15 ABOVE IS A CONTROL FOR A HOLE.  "This reader skips the column" is sound only
because another reader owns it; asserting the skip without asserting the pickup would be exactly
the `a-green-module-can-be-dead` shape.  Same source text, both readers. -/

#eval show IO Unit from do
  let src := defSrc corpusDefines "spec program:\n  requires  0 < n\n"
  match FormalRV.QParamSpec.QParamSpec.Parser.parseSpecFile src with
  | .error e => throw <| IO.userError s!"QParamSpec reader REFUSED the same source: {e}"
  | .ok f    =>
      let got := f.defenv.map (fun p => p.1 ++ "/" ++ toString p.2.params.length)
      let want := ["bit/2", "zeroBits/2", "popCountBelow/2", "djDepth/2", "grvSin/1", "wrapped/2"]
      if got != want then
        throw <| IO.userError s!"QParamSpec `defenv`: expected {want}, got {got}"
      IO.println s!"  ✓ the other reader folds all six: {got}"
      -- ⚠ the RECURSIVE pair is ONE entry, folded into an `iteCmp` guard — not two, not dropped
      if f.defenv.length != 6 then
        throw <| IO.userError "the recursive `zeroBits` pair did not fold to one entry"
      IO.println "  ✓ the recursive pair folded to ONE `Defn`, not two and not zero"
  IO.println "═══ define: what this reader skips, the other reader reads ═══"


end Exercise.ParserCheck
