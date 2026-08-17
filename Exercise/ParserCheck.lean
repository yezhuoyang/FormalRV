/-
  Exercise.ParserCheck — the `.qprog` acceptance test, run at build time.

  THREE properties per file:
    (1) TEXT ROUND-TRIP     `pretty (parse t) = t` on the program body — the file says what it means.
    (2) PROGRAM AGREEMENT   `parse t ≡ Exercise.Programs.<name>` (modulo `seq`-associativity, which
                            `Circ.render` flattens and no parser can recover).
    (3) GADGET AGREEMENT    every `gadget` block in the file equals the canonical `GadgetEnv` entry.
  (2)+(3) are what make the `.qprog` file THE SAME PROGRAM as the Lean term rather than a second,
  drifting source of truth — and (3) is what makes "self-contained" mean something: the file's own
  definitions are checked, not just its call names.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  ⚠⚠ 2026-08-16 — TWO DEFECTS IN THIS HARNESS, BOTH REPAIRED HERE, AND THE LIMIT THAT REMAINS
  ══════════════════════════════════════════════════════════════════════════════════════════════

  **DEFECT 1 — THE VERDICT WAS PRINTED, NOT ENFORCED.**  The old `#eval` computed `all` and then
  `IO.println`-ed either "ALL FIVE OK" or "⚠ FAILURES ABOVE".  A FAILURE WAS NOT A BUILD ERROR.
  `lake build Exercise` stayed EXIT=0 with a mismatched `.qprog`, and the only trace was a line in
  a log nobody greps.  ⇒ the correspondence was decorative.  It now THROWS: an `#eval` that raises
  is an elaboration error, so a `.qprog` that disagrees with its Lean term turns the build RED.

  **DEFECT 2 — THE STALENESS TRAP.  ⚠ STILL PRESENT UNDER `lake build`.  MEASURED, NOT ARGUED.**
  The old harness read the files with `IO.FS.readFile` at `#eval` time, invisible to the build
  graph.  Reading them through `include_str` instead was expected to register a real file
  dependency.  **IT DOES NOT — I TESTED IT:**

      1. lake build Exercise.ParserCheck        → green, "ALL FIVE OK"
      2. edit DJ.qprog so its gadget genuinely differs (CX(i,n) ↦ CX(i,rec))
      3. lake build Exercise.ParserCheck        → ⚠ STILL GREEN, 11 jobs, verdict REPLAYED
      4. change ONE character of THIS file      → RED: "GADGET definitions differ: [djOracle]"

  So `include_str` is kept (it is strictly better than `IO.FS.readFile`, and it is what makes the
  sources compile-time values rather than runtime reads) but it MUST NOT be described as fixing
  the staleness.  ⚠ Do not "restore" a claim that it does — step 3 above is the refutation.

  ★★ **THE GATE THAT CANNOT REPLAY** — use this, and it is what CI runs:

      lake env lean Exercise/ParserCheck.lean     # exit 1 on drift, 0 on agreement

  Direct elaboration has no olean to replay.  Verified both ways: drifted → exit 1 with
  `GADGET definitions differ: [djOracle]`; restored → exit 0 with `ALL FIVE OK`.

  ⚠⚠ **THE LIMIT, MEASURED AND NOT ARGUED — WHY THIS IS STILL NOT A THEOREM.**
  It would be better for `Exercise.Programs.dj` to BE the parse of `DJ.qprog`, with a `rfl`
  theorem tying them.  That is NOT achievable in this toolchain, and the reason is not the one the
  tree records.  It is NOT that `parseFile`/`normSeq` are `partial` (they are, and that alone would
  be fixable with fuel — the elaborator does exactly that).  It is that **Lean's `String` API does
  not reduce in the kernel at all**:

      example : "a,b".splitOn "," = ["a", "b"] := by rfl     -- FAILS, measured 2026-08-16

  So no parser written over `String` can be connected to a `Circ` term by `rfl`, however it is
  recursive.  `native_decide` would bridge it and is FORBIDDEN in this suite.
  ⇒ The `.qprog` files are the AUTHORITATIVE TEXT and this is a BUILD GATE, not a proof.  What the
  gate now buys, which is the whole point: **you cannot change a `.qprog` and keep a green build,
  and you cannot change the Lean term and keep a green build.**  They are locked together.

  ⚠ `#eval` is the UNTRUSTED evaluator.  This is a regression GATE, not a proof — say so when
  quoting it.
-/
import Exercise.Parser
import Exercise.Emit

namespace Exercise.ParserCheck

open FormalRV.Shor.Program.GateLang
open Exercise.Parser

/-! ## The five sources, as COMPILE-TIME DEPENDENCIES

★ `include_str` is what makes editing a `.qprog` re-elaborate this module.  Do not replace these
with `IO.FS.readFile`: that is invisible to the build graph and is exactly DEFECT 2 above. -/

def djSrc        : String := include_str "programs/DJ.qprog"
def groverSrc    : String := include_str "programs/Grover.qprog"
def measAdderSrc : String := include_str "programs/MeasAdder.qprog"
def lookupSrc    : String := include_str "programs/Lookup.qprog"
def shorSrc      : String := include_str "programs/Shor.qprog"

/-- Compare two gadget definitions up to `seq`-association (and ignoring `doc`, which the surface
    syntax does not carry — a docstring edit must not break the correspondence). -/
private def sameDef (a b : GadgetDef) : Bool :=
  a.name == b.name && a.params == b.params && normSeq a.body == normSeq b.body

/-- The three checks, as a PURE function: `.ok` carries the success line, `.error` the reason.
    Pure on purpose — the IO in this module is now only the reporting and the throw. -/
private def checkSrc (file src : String) (canonical : Circ) : Except String String :=
  match parseFile src with
  | .error e => .error s!"{file}: PARSE ERROR — {e}"
  | .ok (_, env, c) =>
      let okRT  := match roundTrips src with | .ok b => b | .error _ => false
      let okAST := normSeq c == normSeq canonical
      let bad := env.filterMap (fun d =>
        match Exercise.Emit.fullEnv.find? (fun e => e.name == d.name) with
        | none   => some (d.name ++ " (not in the canonical env)")
        | some e => if sameDef d e then none else some d.name)
      if okRT && okAST && bad.isEmpty then
        .ok s!"  ✓ {file}: round-trips; program AND {env.length} gadget definition(s) match"
      else
        .error <| file ++ ":"
          ++ (if okAST then "" else " PROGRAM differs from the canonical Lean term;")
          ++ (if okRT then "" else " text round-trip FAILED;")
          ++ (if bad.isEmpty then "" else s!" GADGET definitions differ: {bad};")

-- ★ THE GATE.  Throws on any mismatch, so a drifting `.qprog` is a BUILD ERROR.
#eval show IO Unit from do
  IO.println "═══ .qprog acceptance (self-contained files, include_str-tracked) ═══"
  let cases : List (String × String × Circ) :=
    [ ("DJ.qprog",        djSrc,        Exercise.Programs.dj)
    , ("Grover.qprog",    groverSrc,    Exercise.Programs.grover)
    , ("MeasAdder.qprog", measAdderSrc, Exercise.Programs.measAdder)
    , ("Lookup.qprog",    lookupSrc,    Exercise.Programs.lookup)
    , ("Shor.qprog",      shorSrc,      Exercise.Programs.shor) ]
  let mut errs : List String := []
  for (f, s, c) in cases do
    match checkSrc f s c with
    | .ok msg  => IO.println msg
    | .error e => errs := errs ++ [e]
  if !errs.isEmpty then
    throw <| IO.userError <|
      "\n⚠⚠ .qprog ACCEPTANCE FAILED — the file and its Lean term have DRIFTED:\n  "
        ++ String.intercalate "\n  " errs
        ++ "\nThe `.qprog` files are authoritative text; fix one side or the other."
  IO.println "═══ ALL FIVE OK ═══"

end Exercise.ParserCheck

