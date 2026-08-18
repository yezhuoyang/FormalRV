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
    (5) MEASURE-SELF-RECORDS   every `measure q c` has `q = c` — by construction, because the
                               grammar's `measure q` has nowhere to put a second index.  Pinned so
                               the construction is not quietly widened later.  ⚠ This is NOT
                               `Circ.classicalOK`: that one is `false` on a `.call` by design and
                               so is uninformative on an un-instantiated parse.  See §5 below.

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

/-! ## §5's check — every measurement records into its OWN wire

⚠ NOT `Circ.classicalOK`.  That one returns `false` on a `.call` **by design** ("callers must run
this on the INSTANTIATED program", `GateLang.lean:991`), and a parsed `.prog` is deliberately NOT
instantiated — its gadget calls are still calls.  Running `classicalOK` on it therefore reports
`false` for every one of the five files, which says nothing about the measurements.

This is the same property, checked where it is meaningful: on the SITES, with `.call` skipped
because every callee is itself a `gadget` block in the same file and is checked in its own right.
That is a complete cover, not a hole — `Parser.checkFile` refuses a call to a gadget the file does
not define. -/
partial def measuresSelfRecord : Circ → Bool
  | .measure q c          => q == c
  | .seq a b | .ite _ a b => measuresSelfRecord a && measuresSelfRecord b
  | .cif _ b | .ctrl _ b | .embed _ b => measuresSelfRecord b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => measuresSelfRecord b
  | _                     => true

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
      let okClassical := measuresSelfRecord f.prog && f.gadgets.all (fun d => measuresSelfRecord d.body)
      let okPlace := rep.placed == expPlaced && rep.atIdentity == expId && rep.blocks == expBlocks
      if okRT && bad.isEmpty && okCensus && okClassical && okPlace then
        .ok s!"  ✓ {file}: round-trips · {f.gadgets.length} gadget(s) · {rep.decided} wire bound(s) decided, {rep.obligations.length} residual · placement {rep.placed} call-by-map / {rep.blocks} block-by-map / {rep.atIdentity} at-identity · measure-self-records · legacy {repr cen}"
      else
        .error <| file ++ ":"
          ++ (if okRT then "" else " text round-trip FAILED;")
          ++ (if bad.isEmpty then "" else s!" GADGET definitions differ: {bad};")
          ++ (if okCensus then "" else
                s!" LEGACY CENSUS MOVED — expected {repr expected}, got {repr cen};")
          ++ (if okClassical then "" else " a `measure` records into a DIFFERENT wire;")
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
  "params n\nqubits  n + 4\nrecords 4\nmap id()(i) = i\n\n" ++ extra ++
  "gadget rot[q: n + 4](n):\n  Rz(0, 2)\n\ngadget meas[q: n + 4, c: 1](n):\n  measure 0 -> c[0]\n\n" ++
  "gadget safe[q: n + 4](n):\n  CCX(0, 1, 2)\n\nprogram:\n  uncompute " ++
  callee ++ "(n) @ id()\n"

-- The three refusals, and the pass that makes them attributable: same file shape, same call,
-- only the callee differs — so a refusal is caused by the CALLEE'S BODY and nothing else.
#eval show IO Unit from do
  let expect (callee body verdict : String) : IO Unit := do
    let got :=
      match Exercise.Parser.parseFile (revSrc callee body) with
      | .error e => s!"parse error: {e}"
      | .ok f    => match Exercise.Parser.checkFile f with
                    | .error e => "REFUSED"
                    | .ok _    => "accepted"
    if got != verdict then
      throw <| IO.userError s!"uncompute control `{callee}`: expected {verdict}, got {got}"
    IO.println s!"  ✓ uncompute {callee}(n) → {got}"
  -- the callee itself carries an `Rz`
  expect "rot"  "" "REFUSED"
  -- …and a callee that merely CALLS one is refused too — the closure is transitive
  expect "wrap" "gadget wrap[q: n + 4](n):\n  rot(n) @ id()\n\n" "REFUSED"
  -- …as is an irreversible `measure`
  expect "meas" "" "REFUSED"
  -- ★ ATTRIBUTABLE: the identical file with a CCX-only callee is ACCEPTED, so the refusals above
  -- are caused by the callee's body and not by `uncompute` being rejected wholesale.
  expect "safe" "" "accepted"
  IO.println "═══ uncompute: 3 refusals + 1 accept ═══"

end Exercise.ParserCheck
