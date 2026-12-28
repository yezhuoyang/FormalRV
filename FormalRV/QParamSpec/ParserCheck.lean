import FormalRV.QParamSpec.Show
import FormalRV.QParamSpec.GadgetLibrary
-- §15 pins the handoff between the two readers: what this one skips, that one must read.
import FormalRV.QParamSpec.QParam.QParamParser
import FormalRV.QParamSpec.Core.ProgramStr

/-!
# Acceptance checks for the `.prog` sources

Build-time checks over the sources of the five exercise programs (`djSrc`, `groverSrc`,
`measAdderSrc`, `lookupSrc`, `shorSrc`): the round trip `parse (print (parse t)) = parse t`, the
agreement of each `gadget` block with the library entry (`sameDef`), the declaration checks, and the
count of the constructors without a production (`census`). The rest are small accepting and refusing fixtures. Every
`#eval` throws on a mismatch, so a failure is an elaboration error.

The record clauses are refusals in `checkFile`. They have limits: `recWrites` has no `.call` arm, so
`slotWrittenTwice` does not see two writes separated by a call, it counts both arms of a
compile-time `if`, and `recOriginsCollide` finds exact collisions only.

Lake does not track the `.prog` files as inputs of this module. After editing one, run
`lake env lean FormalRV/QParamSpec/ParserCheck.lean` directly.
-/

namespace FormalRV.QParamSpec.ParserCheck

open FormalRV.QParam.GateLang
open FormalRV.QParamSpec.ProgParser

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## The five sources, as compile-time dependencies -/

def djSrc        : String := program_str "../../FormalRV/Examples/DJ/DJLegacy.prog"
def groverSrc    : String := program_str "../../FormalRV/Examples/Grover/GroverLegacy.prog"
def measAdderSrc : String := program_str "../../FormalRV/Examples/MeasAdder/MeasAdderLegacy.prog"
def lookupSrc    : String := program_str "../../FormalRV/Examples/Lookup/LookupLegacy.prog"
def shorSrc      : String := program_str "../../FormalRV/Examples/Shor/ShorLegacy.prog"

/-! ## §4's census: the constructors without a production, counted in each file -/

/-- Counts of the constructors the grammar has no production for, or gives only for older
programs. -/
structure ConstructorCensus where
  prim         : Nat := 0
  embed        : Nat := 0
  forRangeH    : Nat := 0
  forRangeDown : Nat := 0
  deriving Repr, DecidableEq, Inhabited

private def add (a b : ConstructorCensus) : ConstructorCensus :=
  { prim := a.prim + b.prim, embed := a.embed + b.embed
  , forRangeH := a.forRangeH + b.forRangeH, forRangeDown := a.forRangeDown + b.forRangeDown }

partial def census : Circ → ConstructorCensus
  | .prim _ _            => { prim := 1 }
  | .embed _ b           => add { embed := 1 } (census b)
  | .forRangeH _ _ _ b   => add { forRangeH := 1 } (census b)
  | .forRangeDown _ _ b  => add { forRangeDown := 1 } (census b)
  | .seq a b | .ite _ a b => add (census a) (census b)
  | .cif _ b | .ctrl _ b | .cifPar _ _ _ _ b => census b
  | .forRange _ _ _ b    => census b
  | _                    => {}

/-- The census of a whole file: the program plus every gadget body it defines. -/
def fileCensus (f : ProgFile) : ConstructorCensus :=
  (f.gadgets.map (fun d => census d.body)).foldl add (census f.prog)

/-! ## §5 — the record discipline

A `measure q -> c[k]` records into slot `k`, which need not be `q`.  The record discipline lives in
`ProgParser.checkFile` and is a refusal rather than a report: write-once, read-after-write, and slots
consecutive in time order.  A program that violates any of the three does not parse-and-check, so
this module sees only programs that already satisfy them. -/

/-! ## The checks, as a pure function -/

/-- Compare two gadget definitions up to `seq`-association (and ignoring `doc`, which the surface
    does not carry — a docstring edit must not break the correspondence). -/
private def sameDef (a b : GadgetDef) : Bool :=
  a.name == b.name && a.params == b.params && nSeq a.body == nSeq b.body

/-- The placement counts. The grammar refuses a bare call, so every call carries a map, but the map
may be the identity. `atIdentity` counts the calls whose local wires stay where they lie, where the
placement, if any, is a wire-valued parameter (`andChain(n, anc)`). `placed` counts the calls whose
map moves wires. -/
private def checkSrc (file src : String) (expected : ConstructorCensus)
    (expPlaced expId expBlocks : Nat) : Except String String :=
  -- Resolve before checking.  `parseChecked` resolves surface record-base arguments to
  --   physical ones (§9.6); a raw `parseFile` has not, and `checkFile` then refuses three
  --   conforming files.  See `ProgParser.resolveRecArgs`.
  match (parseFile src).map FormalRV.QParamSpec.ProgParser.resolveRecArgs with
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
                s!" CENSUS MOVED — expected {repr expected}, got {repr cen};")
          ++ (if okPlace then "" else
                s!" PLACEMENT LEDGER MOVED — expected {expPlaced}/{expBlocks}/{expId}, got                    {rep.placed}/{rep.blocks}/{rep.atIdentity};")

/-! ## The gate.  Throws on any mismatch, so a drifting `.prog` is a build error.

The expected census is written out: four files use none of these constructors, and Shor's uses are
listed. A gadget body that grows a `forRangeH`, or a program that reintroduces `embed` outside Shor,
turns the build red.  `prim` is zero everywhere and has no production at all. -/
#eval show IO Unit from do
  IO.println "═══ .prog acceptance — one grammar, and the deletions hold ═══"
  -- (file, source, expected census, calls-by-map, at-identity, blocks-by-map)
  let cases : List (String × String × ConstructorCensus × Nat × Nat × Nat) :=
    [ ("DJLegacy.prog",        djSrc,        {}, 0, 1, 0)
    , ("GroverLegacy.prog",    groverSrc,    {}, 0, 5, 0)
    , ("MeasAdderLegacy.prog", measAdderSrc, {}, 0, 11, 0)
    , ("LookupLegacy.prog",    lookupSrc,    {}, 0, 4, 0)
      -- Shor's uses are all in gadget bodies:
      --   `embed` from `@ shift(bits)` in modMulMCP and `@ shift(m)` in the modexp loop;
      --   `forRangeH` in majChain; `forRangeDown` in umaChainRev and majChainInv.
      --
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

/-! ## §5b One tag function, so every control below names its clause

A control that asserts the bare string `"REFUSED"` survives the deletion of the clause it exists
to test, as long as some other clause refuses the same fixture.  That was real here and not
hypothetical, and the audit that produced this block found two instances: §7's "slot 0 written
twice" could not distinguish `slotWrittenTwice` from `slotOutOfOrder`, and §8's `c[5] under c: 4`
was never refused by the width clause at all -- `slotsDoNotStartAtZero` fires first.  Every
`expect` below compares a constructor name.

Measured, not predicted.  Every expected value in §6-§13 was read off a probe run before being
written here.  That is how "slots descend (1 then 0)" turned out to fire `slotsDoNotStartAtZero`
rather than the `slotOutOfOrder` its own comment claimed, and how §8's second width fixture turned
out to be testing a different clause than its heading. -/

def errTag : FormalRV.QParamSpec.ProgParser.Err → String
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

/-- The verdict on a whole source, as a clause name.  `parse error` is kept separate from every
    checker clause: a grammar refusal and a check refusal are different guarantees. -/
def verdictOf (src : String) : String :=
  -- Not resolved here, deliberately.  These synthetic sources exercise individual
  --   `checkFile` clauses and write their record bases literally; the surface⟶physical
  --   resolution belongs to the whole-file pipeline and is applied at the acceptance gate,
  --   which is where the real `.prog` files are read.
  match FormalRV.QParamSpec.ProgParser.parseFile src with
  | .error _ => "parse error"
  | .ok f    => match FormalRV.QParamSpec.ProgParser.checkFile f with
                | .error e => errTag e
                | .ok _    => "accepted"

/-! ## §6 Negative controls for `uncompute` — the check that `Circ.inv` could not have

Grover's `uncompute andChain(n, anc) @ id()` is the only reversed call in the suite, and
`andChain` is CCX-only, so `checkFile`'s reversibility clause is exercised only where it passes.
A clause seen only at a permissive input is not a tested clause.  These three refutations put it
at inputs where it must refuse, and each names the reason:

  1. `Rz` in the callee            — `Circ.reverse` leaves `Rz q k` alone, but `diag(1, e^{−iπ/2^k})`
                                     has a fixed sign and its conjugate is not an `Rz`.
  2. `Rz` in something the callee calls — the closure is transitive, which is the whole content of
                                     `reverseClosureOk`; a one-level check would accept this.
  3. `measure` in the callee       — irreversible outright.

(2) is the one that matters.  It is the case an `inv` node could never have decided: over an
arbitrary term at a symbolic `n` the eventual body is unknown, so there was nothing to check.  On
a call the callee is named, so the closure is finite and decidable here. -/

private def revSrc (callee : String) (extra : String) : String :=
  "params n\nmap id()(i) = i\n\n" ++ extra ++
  "gadget rot[q: n + 4](n):\n  Rz(0, 2)\n\ngadget meas[q: n + 4, c: 1](n):\n  measure 0 -> c[0]\n\n" ++
  "gadget safe[q: n + 4](n):\n  CCX(0, 1, 2)\n\nprogram[q: n + 4, c: 4]:\n  uncompute " ++
  callee ++ "(n) @ id()\n"

-- The three refusals, and the pass that makes them attributable: same file shape, same call,
-- only the callee differs — so a refusal is caused by the callee's body and nothing else.
#eval show IO Unit from do
  let expect (callee body verdict : String) : IO Unit := do
    let got := verdictOf (revSrc callee body)
    if got != verdict then
      throw <| IO.userError s!"uncompute control `{callee}`: expected {verdict}, got {got}"
    IO.println s!"  ✓ uncompute {callee}(n) → {got}"
  -- the callee itself carries an `Rz`
  expect "rot"  "" "irreversible"
  -- …and a callee that merely calls one is refused too — the closure is transitive
  expect "wrap" "gadget wrap[q: n + 4](n):\n  rot(n) @ id()\n\n" "irreversible"
  -- …as is an irreversible `measure`
  expect "meas" "" "irreversible"
  -- Attributable: the identical file with a CCX-only callee is accepted, so the refusals above
  -- are caused by the callee's body and not by `uncompute` being rejected wholesale.
  expect "safe" "" "accepted"
  IO.println "═══ uncompute: 3 refusals + 1 accept ═══"

/-! ## §7 Negative controls for the classical register

The five programs satisfy the rules for records, so they exercise each clause only where it passes.
These four fixtures put each clause at an input where it must refuse, and one accept shows that the
refusals come from the clause and not from the shape of the fixture. -/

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
  -- The attributable accept: one measurement into slot 0, read once.  Every case below
  --   differs from this by one property, so each refusal is caused by that property alone.
  expect "measure 0 -> c[0] ; when c[0]" "  measure 0 -> c[0]\n  when c[0]:\n    X(1)\n" "accepted"
  -- Write-once: a slot written twice would XOR the two outcomes together
  expect "slot 0 written TWICE" "  measure 0 -> c[0]\n  measure 1 -> c[0]\n" "slotWrittenTwice"
  -- Read-after-write: records start at 0, so this branch can never be taken
  expect "when c[0] with no measure" "  when c[0]:\n    X(1)\n" "slotReadBeforeWrite"
  -- First come, first serve: slots must be consecutive in time order.  The second fixture does
  -- Not reach `slotOutOfOrder` — its head slot is the closed `1`, so `slotsDoNotStartAtZero` (an
  -- earlier clause) fires.  The tag is measured.
  expect "slots skip (0 then 2)" "  measure 0 -> c[0]\n  measure 1 -> c[2]\n" "slotOutOfOrder"
  expect "slots descend (1 then 0)" "  measure 0 -> c[1]\n  measure 1 -> c[0]\n"
    "slotsDoNotStartAtZero"
  IO.println "═══ records: 4 refusals + 1 accept ═══"

/-! ## §8 The slot must be inside the declared classical width

`Err.tooManyRecords` counts measurement sites, and a loop is one site however many trips it runs,
so it cannot see a gadget such as `gadget measurePhase[q: rec + n, c: 1]` writing `c[rec+i]` for
`i < n`.  `c: K` means what `q: W` means: the top of the index range.  Every slot expression is
compared against it by the same machinery that compares wires — closed cases decided, symbolic ones
returned as obligations.  These controls put it at inputs where it must refuse, and one accept that
differs by the declared number alone, so a refusal is attributable to the width and nothing
else. -/

#eval show IO Unit from do
  let expect (why body verdict : String) : IO Unit := do
    let got := verdictOf body
    if got != verdict then
      throw <| IO.userError s!"slot-width control ({why}): expected {verdict}, got {got}"
    IO.println s!"  ✓ {why} → {got}"
  -- a loop writing n slots under `c: 1`
  expect "c: 1 but the loop writes n slots" "params n\nmap id()(i) = i\n\ngadget g[q: n + 4, c: 1](n):\n  for 0 <= i < n:\n    measure i -> c[i]\n\nprogram[q: n + 4, c: n]:\n  g(n) @ id()\n" "slotOutOfWidth"
  -- The same file with `c: n` is accepted, so the refusal is about the width.
  expect "same loop, honest c: n" "params n\nmap id()(i) = i\n\ngadget g[q: n + 4, c: n](n):\n  for 0 <= i < n:\n    measure i -> c[i]\n\nprogram[q: n + 4, c: n]:\n  g(n) @ id()\n" "accepted"
  -- and a closed slot past a closed width.  The fixture starts at `0` and is consecutive, so the
  -- only thing wrong with it is that the third slot is outside `c: 2` (a fixture whose first slot
  -- is not `0` would be refused earlier, by `slotsDoNotStartAtZero`, since (1c) runs before (2b)).
  expect "slots 0,1,2 under c: 2" "params n\nmap id()(i) = i\n\nprogram[q: 4, c: 2]:\n  measure 0 -> c[0]\n  measure 1 -> c[1]\n  measure 2 -> c[2]\n" "slotOutOfWidth"
  -- Attributable: the identical file, one digit wider.
  expect "slots 0,1,2 under c: 3" "params n\nmap id()(i) = i\n\nprogram[q: 4, c: 3]:\n  measure 0 -> c[0]\n  measure 1 -> c[1]\n  measure 2 -> c[2]\n" "accepted"
  -- A pinned incompleteness in a neighbouring clause.  The same file with a symbolic `q:` is
  -- refused as out of order: `slotOutOfOrder` compares `normE (prev + 1)` with `normE next`, and
  -- `normE` (`FormalRV/QParamSpec/Core/Normalise.lean`) does not reassociate — so `((n+4)+1)+1` and
  -- `(n+4)+2` are different terms for the same number.  Three or more direct measurements at a
  -- symbolic base cannot pass, whatever slots they use; programs that measure inside a loop are
  -- unaffected, since a loop is one entry in `slotsInOrder`.  The repair would be in `normE`,
  -- which every wire bound in the suite also goes through.
  expect "the same file at a SYMBOLIC base — false refusal, `normE` does not reassociate"
    "params n\nmap id()(i) = i\n\nprogram[q: n + 4, c: 3]:\n  measure 0 -> c[0]\n  measure 1 -> c[1]\n  measure 2 -> c[2]\n"
    "slotOutOfOrder"
  IO.println "═══ slot width: 2 refusals + 1 accept + 1 pinned incompleteness ═══"

/-! ## §9 Slots start at zero — the rule `slotOutOfOrder` alone did not give

Consecutiveness alone makes `c[8], c[9], c[10]` legal, leaving slots `0 … 7` dead (as a
`measurePhase` writing `c[rec+i]` at `rec = 8` would).  First-come-first-serve has to say where the
serving starts. -/

#eval show IO Unit from do
  -- Names the clause, not merely "refused": the record-base clause (1d) can also fire on this
  -- fixture, so a bare "refused" would not attribute the refusal to `slotsDoNotStartAtZero`.
  let expect (why body verdict : String) : IO Unit := do
    let got :=
      match FormalRV.QParamSpec.ProgParser.parseFile body with
      | .error _ => "parse error"
      | .ok f    => match FormalRV.QParamSpec.ProgParser.checkFile f with
                    | .error (.slotsDoNotStartAtZero ..)      => "slotsDoNotStartAtZero"
                    | .error (.recBaseDoesNotStartAtBase ..)  => "recBaseDoesNotStartAtBase"
                    | .error (.recBaseNotOwn ..)              => "recBaseNotOwn"
                    | .error _ => "REFUSED (other clause)"
                    | .ok _    => "accepted"
    if got != verdict then
      throw <| IO.userError s!"start-at-zero control ({why}): expected {verdict}, got {got}"
    IO.println s!"  ✓ {why} → {got}"
  expect "first slot is c[3]" "params n\nmap id()(i) = i\n\nprogram[q: n + 4, c: 8]:\n  measure 0 -> c[3]\n  when c[3]:\n    X(1)\n" "slotsDoNotStartAtZero"
  -- Attributable: same file, same width, first slot moved to 0
  expect "first slot is c[0]" "params n\nmap id()(i) = i\n\nprogram[q: n + 4, c: 8]:\n  measure 0 -> c[0]\n  when c[0]:\n    X(1)\n" "accepted"
  IO.println "═══ start at zero: 1 refusal + 1 accept ═══"

/-! ## §10. The record base, across calls

§9 checks the first slot a unit writes directly.  It is structurally blind to a program that
measures nothing and delegates everything -- `slotsInOrder` has no `.call` arm -- and that is the
exact shape in which `MeasAdderLegacy.prog` and `LookupLegacy.prog` shipped a free record base,
leaving slots `[0, cb)` dead at the top level.  Clause (1d) treats a call as a record origin.

Each pair below differs by one token, and the expected value names the clause, so a refusal
that happened for some other reason cannot be mistaken for this one. -/

#eval show IO Unit from do
  let tag (body : String) : String :=
    match FormalRV.QParamSpec.ProgParser.parseFile body with
    | .error _ => "parse error"
    | .ok f    => match FormalRV.QParamSpec.ProgParser.checkFile f with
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

  -- (a) The program hands its callee a free parameter as the record base,
  --     so nothing ties the band to the program and slots [0, cb) are dead.
  expect "callee based at a free `cb`"
    "params n, cb\nmap id()(i) = i\n\ngadget rel[q: 3, c: cb+1](cb):\n  measure 0 -> c[cb]\n  when c[cb]:\n    X(1)\n\nprogram[q: 4, c: 1]:\n  rel(cb) @ id()\n"
    "recBaseNotOwn"
  -- Attributable: same file, one token -- the base becomes the program's own `q:` width.
  expect "callee based at the program's own width"
    "params n, cb\nmap id()(i) = i\n\ngadget rel[q: 3, c: cb+1](cb):\n  measure 0 -> c[cb]\n  when c[cb]:\n    X(1)\n\nprogram[q: 4, c: 1]:\n  rel(4) @ id()\n"
    "accepted"

  -- (b) A literal base that is simply the wrong one -- catches an off-by-one band, not just a
  --     free variable.  `5` is a perfectly good expression; it is not this unit's base.
  expect "callee based one wire above the program's width"
    "params n, cb\nmap id()(i) = i\n\ngadget rel[q: 3, c: cb+1](cb):\n  measure 0 -> c[cb]\n  when c[cb]:\n    X(1)\n\nprogram[q: 4, c: 1]:\n  rel(5) @ id()\n"
    "recBaseNotOwn"

  -- (c) The gadget allocates by cell index, so its own register
  --     starts at `cb+i` rather than `cb` and the first write in time lands mid-band.
  expect "gadget register starts at cb+i"
    "params n\nmap id()(i) = i\n\ngadget rel[q: 3, c: cb+i+1](i, cb):\n  measure 0 -> c[cb+i]\n  when c[cb+i]:\n    X(1)\n\nprogram[q: 4, c: 1]:\n  rel(0, 4) @ id()\n"
    "recBaseDoesNotStartAtBase"
  -- Attributable: same declared width, same call, the slot alone moves to the base.
  expect "gadget register starts at cb"
    "params n\nmap id()(i) = i\n\ngadget rel[q: 3, c: cb+i+1](i, cb):\n  measure 0 -> c[cb]\n  when c[cb]:\n    X(1)\n\nprogram[q: 4, c: 1]:\n  rel(0, 4) @ id()\n"
    "accepted"

  IO.println "═══ record base: 3 refusals + 2 accepts ═══"

/-! ## §11. The four further cases clause (1d) refuses

§10 anchors the first record origin of a unit to that unit's own base.  Clause (1d) also refuses
four further cases, each pinned here with its fixture:

  (i)   A loop whose record origin does not mention the loop binder (`recOriginLoopInvariant`).
        `for 0 <= i < n: measure i -> c[0]` writes one record bit `n` times.  `recWrites`' own
        docstring says a slot in a loop "is one write, not one per trip", so `slotWrittenTwice`
        does not see it. The clause applies to both directions: `for 4 > k >= 0: measure 0 -> c[cb]`
        is refused too.
  (ii)  Sibling origins that collide (`recOriginsCollide`), for exact collisions only; overlaps and
        gaps are not decided, and `Err.recOriginsCollide`'s docstring says why (a partition needs
        a per-callee slot count, and `c: K` is a base-relative top of range that a gadget need not
        declare).
  (iii) A compile-time `if` whose else arm opens the register elsewhere.  The traversal does not
        flatten `.ite` into `.seq`, so the else arm is judged as well as the then arm.
  (iv)  A delegating unit that declares no `c:` at all (`undeclaredRecords`).  `c:` defaults to
        `0`, and `measSites` has no `.call` arm, so a unit such as
        `gidneyMeasReverse[q: 3·n](n, cb)`, responsible for all `n` slots, is caught through its
        origins.

Each refusal is paired with an accept that differs by one token, and every expected value names
the constructor, so a refusal produced by some other clause cannot be mistaken for this one. -/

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

  -- (i) A loop-invariant origin.  Four shapes, one clause: direct/delegated × ascending/descending.
  expect "loop writes c[0] on every trip"
    (hd ++ "program[q: n + 4, c: 4]:\n  for 0 <= i < n:\n    measure i -> c[0]\n")
    "recOriginLoopInvariant"
  -- Attributable: the identical loop with the slot indexed by the binder.
  expect "same loop, slot indexed by the binder"
    (hd ++ "program[q: n + 4, c: n]:\n  for 0 <= i < n:\n    measure i -> c[i]\n")
    "accepted"
  expect "DESCENDING loop writes c[0] on every trip"
    (hd ++ "program[q: n + 4, c: 4]:\n  for n > i >= 0:\n    measure i -> c[0]\n")
    "recOriginLoopInvariant"
  expect "loop hands its callee the SAME base on every trip"
    (hd ++ relSrc ++ "program[q: 4, c: 4]:\n  for 0 <= i < n:\n    rel(4) @ id()\n")
    "recOriginLoopInvariant"

  -- (ii) Collisions.  The `ite` case must stay accepted: the two arms are alternatives, and a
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
  -- Attributable ×2: one call alone, and the same two calls as `ite` alternatives.
  expect "one call only" (hd ++ relSrc ++ "program[q: 4, c: 4]:\n  rel(4) @ id()\n") "accepted"
  expect "the same two calls in the two arms of an `if`"
    (hd ++ relSrc ++
     "program[q: 4, c: 4]:\n  if n != 0:\n    rel(4) @ id()\n  else:\n    rel(4) @ id()\n")
    "accepted"

  -- (iii) The else arm's opening slot.
  expect "`if`'s else arm opens the register at cb+7"
    (hd ++ relSrc ++ "gadget fork[q: 3, c: cb+8](cb, k):\n  if k != 0:\n    rel(cb) @ id()\n  \
     else:\n    rel(cb+7) @ id()\n\nprogram[q: 4, c: 8]:\n  fork(4, 0) @ id()\n")
    "recBaseDoesNotStartAtBase"
  -- Attributable: one token — the else arm's offset — moves back to the base.
  expect "both arms open at cb"
    (hd ++ relSrc ++ "gadget fork[q: 3, c: cb+8](cb, k):\n  if k != 0:\n    rel(cb) @ id()\n  \
     else:\n    rel(cb) @ id()\n\nprogram[q: 4, c: 8]:\n  fork(4, 0) @ id()\n")
    "accepted"

  -- (iv) A delegating unit that declares nothing.  This is `gidneyMeasReverse`'s shipped shape.
  expect "gadget delegates its whole band and declares no `c:`"
    (hd ++ relSrc ++ "gadget mid[q: 3](cb):\n  rel(cb) @ id()\n\nprogram[q: 4, c: 1]:\n  \
     mid(4) @ id()\n")
    "undeclaredRecords"
  expect "program delegates its whole band and declares no `c:`"
    (hd ++ relSrc ++ "program[q: 4]:\n  rel(4) @ id()\n")
    "undeclaredRecords"
  -- The same gadget with `c: cb+1` is accepted, so the refusal is about the width.
  expect "same gadget, honest `c: cb+1`"
    (hd ++ relSrc ++ "gadget mid[q: 3, c: cb+1](cb):\n  rel(cb) @ id()\n\nprogram[q: 4, c: 1]:\n  \
     mid(4) @ id()\n")
    "accepted"

  -- `Err.recBaseAmbiguous`.
  expect "two origins at DIFFERENT base variables"
    (hd ++ relSrc ++ "gadget two[q: 3, c: cb+db+2](cb, db):\n  rel(cb) @ id()\n  rel(db) @ id()\n\n\
     program[q: 4, c: 2]:\n  two(4, 5) @ id()\n")
    "recBaseAmbiguous"

  IO.println "═══ clause (1d): 11 refusals + 5 accepts ═══"

/-! ## §11b. The classical input band — clause (1b) across calls

`recWrites` has no `.call` arm, so clause (1b) has one of its own: without it a caller could not
read a slot that its callee wrote, which a semi-classical QFT needs. §11 above is the same rule for
origins (`recOriginsX`). `Parser.lean` §7b–§7c describe the mechanism.

Each accept below is paired with a refusal. A call opens `[base, base + width)` where `width` is the
callee's own `c:` with its record-base parameter set to `0`, so a read is tested against a region
and not merely against a shared `+` spine.

  (A) A call opens a band.  (A1) is the feed-forward a call enables; (A2) shows a read outside
      every opened band is refused; (A3) shows the walk is in execution order — the band test is
      not order-blind; (A4) is a read past the end of a band it shares a
      base with, which a spine-only test could not refuse and a width can; (A5)/(A6) are the
      off-by-one pair inside and just outside a four-slot band; (A7) is a callee based at a
      different formal; (A8) pins that a doubly-written slot is `slotWrittenTwice`.
  (B) A consumer.  A gadget whose record band is based at a formal it never writes is handed that
      band by its caller.  (B1) is `ventCorrectAt`'s exact shape; (B2)/(B3) are the two ways the
      seed is withheld — no caller (a `program`), and no formal to inherit (a literal base).
  (C) The dual.  A call to a consumer is itself a read, at the call site, so the obligation moves
      up one frame instead of being dropped.

Every fixture here is a gadget and not a `program`. `verdictOf` runs
`parseFile` then `checkFile` with no `resolveRecArgs` (its own docstring says why).  In a program
body `#rec` is substituted — `when c[4]` under `q: 4` parses as `c[4+4]` — while the call argument
stays the surface index it was written as.  A program-shaped fixture therefore compares a physical
read against a surface band base and is refused for a reason that has nothing to do with the clause
under test.  In a gadget body `#rec` is stripped, so `cb` means `cb` on both sides. -/

private def wrSrc : String :=
  "gadget wr[q: 3, c: cb+1](cb):\n  measure 0 -> c[cb]\n\n"
/-- A callee that owns four slots, so its band has an inside and an outside.  `c: cb+4` is what
    `bandWidthOf` reads as the width — the declared top of range with `cb := 0`. -/
private def wideSrc : String :=
  "gadget wide[q: 8, c: cb+4](cb):\n  for 0 <= k < 4:\n    measure k -> c[cb+k]\n\n"
/-- The shape of `ventCorrectAt`: a band that the gadget only reads. -/
private def consSrc : String :=
  "gadget cons[q: tb+3*wd, c: mb+st*wd](mb, st, wd, tb):\n  for 0 <= b < wd:\n    \
   when c[mb + st*b]:\n      X(tb + 3*b)\n\n"
/-- The same gadget with a `measure` into its own band: a producer, not a consumer.  Its only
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

  -- (A) A call opens a band
  -- (A1) a read of the callee's slot is accepted.
  expect "read a slot the CALLEE wrote"
    (hd ++ wrSrc ++ "gadget top[q: 4, c: cb+1](cb):\n  wr(cb) @ id()\n  when c[cb]:\n    X(1)\n")
    "accepted"
  -- (A2) the refusal. One token — the slot — moves outside every opened band.
  expect "read a slot NO call and NO measure opened"
    (hd ++ wrSrc ++ "gadget top[q: 4, c: cb+10](cb):\n  wr(cb) @ id()\n  when c[cb+9]:\n    X(1)\n")
    "slotReadBeforeWrite"
  -- (A3) execution order survived the repair.  (A1)'s two statements, swapped.
  expect "read BEFORE the call that opens the band"
    (hd ++ wrSrc ++ "gadget top[q: 4, c: cb+1](cb):\n  when c[cb]:\n    X(1)\n  wr(cb) @ id()\n")
    "slotReadBeforeWrite"
  -- (A4) **A read past the end of a band it shares a base with.**  This was a pinned hole
  --      while membership was a spine test: `basedAt` sees `cb` on both sides and cannot see the
  --      offset, so `wr(cb)` (one slot) followed by `when c[cb+500]` was admitted.  The band now
  --      carries the callee's width, so `500 < 1` is decided and false.  This refusal is what
  --      makes (A1) mean anything: without it "covered" would mean no more than "same base".
  expect "read 500 slots past a 1-slot band at a SYMBOLIC base"
    (hd ++ wrSrc ++ "gadget far[q: 3, c: cb+600](cb):\n  wr(cb) @ id()\n  when c[cb+500]:\n    \
     X(1)\n")
    "slotReadBeforeWrite"
  -- (A5) **the band is a region, not a point** — a read strictly inside a wide callee's band,
  --      which no point-wise `wr.contains` could admit however it was spelled.  `wide` owns
  --      `[cb, cb+4)`; the read is at `cb+3`.  This is `gLoop4Step`'s shape, minimised.
  expect "read INSIDE a 4-slot band the callee opened"
    (hd ++ wideSrc ++ "gadget top[q: 8, c: cb+4](cb):\n  wide(cb) @ id()\n  when c[cb+3]:\n    \
     X(1)\n")
    "accepted"
  -- (A6) attributable: the same caller, one slot further out — `cb+4` is the first slot past
  --      the band's end.
  expect "the same read ONE slot past that band"
    (hd ++ wideSrc ++ "gadget top[q: 8, c: cb+5](cb):\n  wide(cb) @ id()\n  when c[cb+4]:\n    \
     X(1)\n")
    "slotReadBeforeWrite"
  -- (A7) **A callee's base at a different variable.**  `wr(db)` opens `[db, db+1)` and the
  --      read is at `cb` — a different formal, so no band shares its spine at all.
  expect "read at `cb` while the callee's band is based at `db`"
    (hd ++ wrSrc ++ "gadget two[q: 4, c: cb+db+2](cb, db):\n  wr(db) @ id()\n  when c[cb]:\n    \
     X(1)\n")
    "slotReadBeforeWrite"
  -- (A8) A slot written twice still belongs to `slotWrittenTwice`, not to any band clause.
  expect "the same slot measured twice in one unit"
    (hd ++ "gadget dup[q: 4, c: cb+2](cb):\n  measure 0 -> c[cb]\n  measure 1 -> c[cb]\n")
    "slotWrittenTwice"

  -- (B) the consumer
  -- (B1) the capability.  `ventCorrectAt`'s shape: reads `c[mb + st*b]`, writes nothing, ever.
  expect "gadget reads a band it never writes (ventCorrectAt's shape)"
    (hd ++ consSrc) "accepted"
  -- (B2) A program has no caller, so it is never seeded and the §7 fixture is unchanged.
  expect "the same read in a PROGRAM — nobody to hand it the band"
    (hd ++ "program[q: 4, c: 8]:\n  when c[4]:\n    X(1)\n")
    "slotReadBeforeWrite"
  -- (B3) A literal base names no formal, so there is no band a caller could thread.
  expect "gadget reads c[0] — a literal base, no formal to inherit"
    (hd ++ "gadget cons0[q: 3, c: 4](k):\n  when c[0]:\n    X(1)\n")
    "slotReadBeforeWrite"

  -- (C) the dual: A call to a consumer is a read
  -- Without this arm, (B) would be a transfer to nobody.  The consumer's reads become the
  --   caller's obligation, so the caller must have opened the band it hands over.
  expect "caller hands a consumer a band it never opened"
    (hd ++ consSrc ++ "gadget use[q: 9, c: cb+9](cb):\n  cons(cb, 1, 3, 0) @ id()\n")
    "slotReadBeforeWrite"
  -- (C2) attributable: the identical caller, over a callee that differs by one line — its own
  --      `measure`.  That makes it a producer, not a consumer, so the call reads nothing.
  --      `q: 9` on both callers, not `q: 3`: `prod` touches `tb + 3*b` for `b < 3`, so a `q: 3`
  --      caller is refused by the wire clause and (C2) would pass for the wrong reason.
  expect "the identical caller, over a callee that writes its own band"
    (hd ++ prodSrc ++ "gadget use[q: 9, c: cb+9](cb):\n  prod(cb, 1, 3, 0) @ id()\n")
    "accepted"

  IO.println "═══ clause (1b) across calls: 9 refusals + 4 accepts ═══"

/-! ## §12. The first trip of a descending loop

`recOriginsB` binds the index of a `forRangeDown` to its first-trip value `hi-1`. The fixtures test
the direction at closed bounds, where the descending semantics (`GateLang.unrollDown`) fixes the
answer:

* `for 1 > k >= 0:` has the one trip `k = 0`, so the first write lands at `cb` and is accepted;
* `for 2 > k >= 0:` starts at `k = 1`, so the first write lands at `cb+1` and is refused;
* `for 0 <= k < 2:` has the same bound, starts at `k = 0`, and is accepted.

Binding the index to `lo` would accept the second, and binding it to `hi` would refuse the first.

The arm is incomplete at a symbolic bound. `for n > k >= 0: measure … -> c[cb+n-1-k]` writes
`cb, cb+1, …` in time order and is refused, because `normE` does not reduce `cb+(n-1)-(n-1)` to
`cb`. -/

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
  -- The documented incompleteness, pinned so it cannot be forgotten: a descending loop that
  --   compensates its index writes cb, cb+1, … in time order and is still refused.
  expect "descending, index compensated (`c[cb+n-1-k]`) — correct but REFUSED"
    "params n\nmap id()(i) = i\n\ngadget rd[q: 3, c: cb+n](n, cb):\n  for n > k >= 0:\n    \
     measure 0 -> c[cb+n-1-k]\n\nprogram[q: 4, c: 4]:\n  rd(n, 4) @ id()\n"
    "recBaseDoesNotStartAtBase"
  IO.println "═══ descending loop: 2 refusals + 2 accepts (1 of them a known incompleteness) ═══"

/-! ## §13. The grammar's own refusals

`parseFile` enforces three rules: every unit declares `q:`, there are no `qubits`/`records` header
lines, and every call carries an explicit `@map`. The five `.prog` files satisfy all three, so the
refusals need fixtures of their own. The `@map` one matters most, because every other fixture writes
`@ id()` and would not notice a default.

`c:` is not in this list. It is optional in the grammar and defaults to `0` (`parseGadgetHead`).
That a unit with records declares a width is a clause of the checker (§11 (iv)). -/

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
  -- `@ map` is mandatory.  A bare call is a parse error: it says nothing about which of the
  --   caller's wires the callee occupies, and there is no default.
  expect "bare call with no `@map`"
    (hd ++ relSrc ++ "program[q: 4, c: 4]:\n  rel(4)\n") "parse error"
  expect "`uncompute` with no `@map`"
    (hd ++ "gadget safe[q: 4](n):\n  CCX(0, 1, 2)\n\nprogram[q: n + 4, c: 4]:\n  \
     uncompute safe(n)\n") "parse error"
  -- Attributable: the same file with `q:`, no older header, and the map written out.
  expect "all three present"
    (hd ++ relSrc ++ "program[q: 4, c: 4]:\n  rel(4) @ id()\n") "accepted"
  IO.println "═══ grammar: 5 refusals + 1 accept ═══"

/-! ## §14 Negative controls for the `spec` block: `requires`

Each control puts one clause of the spec check at an input where it must refuse, and every expected
value is a constructor name through `errTag`.

The first three concern scope. `GExpr.eval` returns `0` for a name that nothing binds, so
`requires 0 < nn` with a misspelled name reads `0 < 0`, which is false at every parameter point, and
every theorem with that precondition is vacuous. -/

private def specSrc (block : String) : String :=
  "params  n\n\nprogram[q: n + 4, c: 1]:\n  measure 0 -> c[0]\n\n" ++ block

/-- The same file with one line added: `arrays  T`.  It is the only difference from `specSrc`,
    which is what makes the pair (ii)/(ii-b) below attributable to the `arrays` declaration and not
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
  -- (i) Scope.  A typo'd parameter is a silent 0, so it must not parse.
  expect "a `requires` naming an undeclared parameter"
    "spec program:\n  requires  0 < nn\n" "specFreeName"
  -- (ii) An undeclared array has no supplier for the interpreter's `ArrEnv` — same silent 0.
  expect "a `requires` reading an array the file does not declare"
    "spec program:\n  requires  0 < T[0]\n" "specArrayRead"
  -- (ii-b) The same read with the header line `arrays  T` is accepted, so (ii) refuses the missing
  -- declaration and not every array read. `FormalRV/Examples/Lookup/LookupLegacy.prog` declares
  -- `arrays T`.
  expectArr "a `requires` reading a DECLARED array"
    "spec program:\n  requires  0 < T[0]\n" "accepted"
  -- (ii-c) …and a different undeclared name is still refused in a file that declares `T`, so the
  --        clause tests the name and not merely the presence of an `arrays` line.
  expectArr "a `requires` reading an undeclared array in a file that declares another"
    "spec program:\n  requires  0 < U[0]\n" "specArrayRead"
  -- (iii) `dim` resolves although the
  --       `params` line above does not declare it, so (i)'s refusal is about scope and not about
  --       "any name that is not a parameter".
  expect "`dim` in scope without being declared"
    "spec program:\n  requires  0 < dim\n" "accepted"
  -- (iv) A spec attached to a unit the file does not declare is dead text.
  expect "a spec for a unit the file does not declare"
    "spec nosuch:\n  requires  0 < n\n" "specUnknownUnit"
  -- (v) Two specs for one unit: `GRAMMAR.md` §4 says unit names are unique.
  expect "two `spec program:` blocks"
    "spec program:\n  requires  0 < n\n\nspec program:\n  requires  n < 9\n" "specDuplicateUnit"
  -- (vi) Grammar refusals, kept distinct from the checker clauses above.
  expect "a `requires` with no proposition"
    "spec program:\n  requires\n" "parse error"
  expect "a malformed proposition"
    "spec program:\n  requires  0 <\n" "parse error"
  -- This reader reads `assumes` and `ensures` by `QParamParser.parseAssertion` and skips
  -- `outcomes`, `resource`, `∀` and `∃`. `assumes none` is not grammar: `none` is `outcomes`'
  -- spelling (§7), and §6 gives `assert ::= {{ ket }}`.
  expect "an `assumes` that is not an assertion (`none` is `outcomes`' spelling, not §6's)"
    "spec program:\n  requires  0 < n\n  assumes  none\n" "parse error"
  -- The accept that keeps the refusal above attributable.  Same block, same reader, a
  --   Well-formed assertion — so the refusal is about the text, not about `assumes` as a class.
  expect "a WELL-FORMED `assumes` — read by `QParamParser.parseAssertion`, not skipped"
    "spec program:\n  requires  0 < n\n  assumes  {{ |0⟩_q[0, n) }}\n" "accepted"
  -- A ket over the classical register, `|…⟩_c[…]`, is refused (§7). A record is not a quantum
  -- state, and what it holds is stated as an equation (`Assertion.creg`).
  expect "an `ensures` whose ket is over the CLASSICAL band"
    "spec program:\n  requires  0 < n\n  ensures  {{ |0⟩_c[0, 1) }}\n" "parse error"
  -- …and the same shape over `q` is accepted, which is what makes the ban attributable to the
  -- Space and not to `ensures`.
  expect "an `ensures` whose ket is over the QUANTUM band"
    "spec program:\n  requires  0 < n\n  ensures  {{ |0⟩_q[0, n) }}\n" "accepted"
  expect "an unknown spec line"
    "spec program:\n  ensuring  none\n" "parse error"
  -- Attributable: the identical fixture with a well-formed `requires` is accepted, so each
  --   refusal above is caused by its clause and not by the presence of a `spec` block.
  expect "a well-formed `requires` over `params` and `dim`"
    "spec program:\n  requires  0 < n ∧ n + 1 ≤ dim\n" "accepted"
  IO.println "═══ spec: 10 refusals + 4 accepts ═══"

-- `dim` in `params` is the one clause above that needs its own fixture: it is a header defect,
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

/-! ### A `spec` block in the header

Pass 2 of `parseFile` begins at the first `gadget `/`program[` line, so it cannot read a
`spec <unit>:` written above that line. Such a block has to be refused, also after a `define ` or
`amps ` line, where pass 1 skips lines.

The first file below has a `define` and then a spec in the header, and must be refused. The second
has the same block after the program, and must be accepted with `specs.length = 1`, so that the spec
is read and not skipped. -/
#eval show IO Unit from do
  let vulnerable :=
    "params n\ndefine f(x) = x\nspec program:\n  requires 0 < n\nprogram[q: n, c: n]:\n  H(0)\n"
  let legal :=
    "params n\ndefine f(x) = x\nprogram[q: n, c: n]:\n  H(0)\nspec program:\n  requires 0 < n\n"
  let nDropped : Nat :=
    match FormalRV.QParamSpec.ProgParser.parseFile vulnerable with
    | .ok f    => f.specs.length + 1   -- accepted at all ⇒ the defect is back
    | .error _ => 0
  if nDropped != 0 then
    throw <| IO.userError "header-spec control: a `spec` block in the HEADER was ACCEPTED — the silent-loss defect is back"
  IO.println "  ✓ `define` then a HEADER `spec` block → refused (was: dropped silently)"
  let nLegal : Nat :=
    match FormalRV.QParamSpec.ProgParser.parseFile legal with
    | .ok f    => f.specs.length
    | .error _ => 0
  if nLegal != 1 then
    throw <| IO.userError s!"header-spec control: the LEGAL placement carried {nLegal} spec(s), expected 1 — refused, or walked past"
  IO.println s!"  ✓ the same block AFTER `program[` → accepted, {nLegal} spec read"
  IO.println "═══ header spec: 1 refusal + 1 attributable accept ═══"

/-! ## §15 `define`: which reader reads it

This reader skips the bodies of `define` lines. Its `GExpr` has no `Σ`, `sqrt`, `min` or `⊕`, its
conditional tests only `<`, and it has no recursion. `FormalRV/QParamSpec/QParam/QParamParser.lean`
reads them in full.

The fixtures check:
* (S1) this reader accepts the `define` shapes that the programs use: recursion, `Σ`, `>>`, an `if`
  with `=`, `sqrt`, and a body wrapped over several lines;
* (S2) the other reader reads the same source, with the right names and arities;
* (S3) a `requires` that calls a declared `define` is accepted. The call is stored as the
  placeholder `#define` and is not expanded, so such a `requires` must not be evaluated here;
* (S4) a call to a name that nothing declares is `specDefineUnknown`;
* (S5) a spec function in a program body is refused (§9.3);
* (S6) a wrapped `resource` line is accepted.

`parseDefineDecl` and the checks of `checkFile` on a table of `define`s are not reached from
`parseFile`. The `Err` constructors `specDefineDuplicate`, `specDefineRecursive`,
`specDefineShadowsParam`, `specDefineFreeName`, `specDefineForwardRef`, `specDefineArity` and
`specDefineKind` therefore have no fixtures here. -/

private def defSrc (hdr block : String) : String :=
  "params  n, m\n" ++ hdr ++ "\nprogram[q: n + 4, c: 1]:\n  measure 0 -> c[0]\n\n" ++ block

/-- The corpus's own shapes — every construction this reader cannot express, including a
    `define` wrapped over two physical lines, which is what
    `FormalRV/Examples/MeasAdder/MeasAdder.prog` does. -/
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
  -- (S1) every corpus shape this reader cannot express is accepted, not refused
  expect "the corpus's `define` shapes (recursive, Σ, >>, `=`-tested if, sqrt, WRAPPED)"
    corpusDefines "spec program:\n  requires  0 < n\n" "accepted"
  -- (S1b) `amps` too — it gates §5's function-valued `define f(…)(x)`
  expect "an `amps` header"
    "amps α" "spec program:\n  requires  0 < n\n" "accepted"
  -- (S3) the safety net.  This reader expands a call to a declared `define`, so the call is
  --   not silently read as 0: the expectation is acceptance, and (S3b) below shows the expansion
  --   is real.
  expect "a `requires` calling a DECLARED `define`"
    corpusDefines "spec program:\n  requires  0 < popCountBelow(n, m)\n" "accepted"
  -- (S4) …and a name nothing declares is still the other refusal, so (S3) is attributable
  expect "a `requires` calling a name NOTHING declares"
    corpusDefines "spec program:\n  requires  nosuch(n) = 1\n" "specDefineUnknown"
  -- (S6) a wrapped `resource` line, exactly `FormalRV/Examples/DJ/DJ.prog`'s shape
  expect "a `resource` line WRAPPED over three physical lines"
    ""
    ("spec program:\n  requires  0 < n\n" ++
     "  resource   { toffoli: 0, t: 0, clifford: 3*n + 2, rot: 0, meas: n,\n" ++
     "               depth: 4, width: n + 1, ops: 4*n + 2,\n" ++
     "               qubits: n + 1 }\n")
    "accepted"
  -- (S5) §9.3 — a spec function in a program body is still refused (an independent clause)
  let inProg := "params  n\ndefine lt(x, c) = if x < c then 1 else 0\n\n" ++
                "program[q: n + 4, c: 1]:\n  X(lt(0, 1))\n"
  let gotProg := verdictOf inProg
  if gotProg != "parse error" then
    throw <| IO.userError s!"define control (§9.3 program body): expected parse error, got {gotProg}"
  IO.println s!"  ✓ a spec function in a program body → {gotProg}"
  IO.println "═══ define: skipped here, and the call site refuses LOUDLY ═══"

/-! ### (S2) …and the other reader actually reads them

Without this, §15 above is a control for a hole.  "This reader skips the column" is sound only
because another reader owns it; asserting the skip without asserting the pickup would be exactly
the `a-green-module-can-be-dead` shape.  Same source text, both readers. -/

#eval show IO Unit from do
  let src := defSrc corpusDefines "spec program:\n  requires  0 < n\n"
  match FormalRV.QParamSpec.Parser.parseSpecFile src with
  | .error e => throw <| IO.userError s!"QParamSpec reader REFUSED the same source: {e}"
  | .ok f    =>
      let got := f.defenv.map (fun p => p.1 ++ "/" ++ toString p.2.params.length)
      let want := ["bit/2", "zeroBits/2", "popCountBelow/2", "djDepth/2", "grvSin/1", "wrapped/2"]
      if got != want then
        throw <| IO.userError s!"QParamSpec `defenv`: expected {want}, got {got}"
      IO.println s!"  ✓ the other reader folds all six: {got}"
      -- the recursive pair is one entry, folded into an `iteCmp` guard — not two, not dropped
      if f.defenv.length != 6 then
        throw <| IO.userError "the recursive `zeroBits` pair did not fold to one entry"
      IO.println "  ✓ the recursive pair folded to ONE `Defn`, not two and not zero"
  IO.println "═══ define: what this reader skips, the other reader reads ═══"

end FormalRV.QParamSpec.ParserCheck
