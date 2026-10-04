/-
  FormalRV.QParamSpec.Show — THE PRINTER FOR THE ONE SURFACE SYNTAX.  `Circ` ⟶ `.prog` text.

  The partner of `FormalRV/QParamSpec/Parser.lean`.  Together they define the grammar exactly once: the
  contract `parse (print c) = c` (up to `seq` association, which no flat text can carry) is what
  makes the `.prog` file "say what the AST means", and `FormalRV/QParamSpec/ParserCheck.lean` runs it on all
  five files at build time.

  ⚠ THIS IS NOT `Circ.render`.  `FormalRV/Shor/Program/GateLang.lean`'s `Circ.render` is the frozen
  DEBUG printer, and its output is the LEGACY dialect (`for i in 0 ..< n do`, `at offset m:`,
  `measure(q) → c[k]`).  The old `.qprog` grammar was defined as "whatever `Circ.render` prints",
  which is precisely why the surface never modernised.  `Circ.render` stays where it is, for the
  `FormalRV/` column; `.prog` files are printed HERE and nowhere else.

  ★ TWO CONSTRUCTORS ARE PRINTED WITH A LOUD MARKER RATHER THAN A SPELLING, because the grammar
  has deliberately no production for them: `Circ.prim` (deleted — the canonical lowering refuses
  it) and a non-shift placement that the surface cannot express.  The marker does
  NOT parse, so a term that needs one turns the round-trip red instead of printing something a
  reader would mistake for legal syntax.
-/
import FormalRV.QParamSpec.Parser

namespace FormalRV.QParamSpec.Show

open FormalRV.Shor.Program.GateLang
open Exercise.Parser (MapDef GadgetDecl ProgFile)
open FormalRV.QParamSpec.Core (CmpOp SProp SpecDecl DefBody DefineDecl)

set_option autoImplicit false
set_option relaxedAutoImplicit false

private def ind (n : Nat) : String := String.mk (List.replicate (2 * n) ' ')

/-- Strip the record base the parser folded in, so a slot prints as the author wrote it. -/
private def unbase (base : GExpr) : GExpr → GExpr
  | .add b e => if b == base then e else .add b e
  | e => e

/-- The reserved local index of a map body. -/
private def idxV : GExpr := .var idxVar

/-- Print the placement of a CALL.  ★ THERE IS NO EMPTY CASE: the grammar refuses a call without
    a placement, so the identity must PRINT as `@ id()` or the round-trip fails on its own output.
    That asymmetry — a mandatory field that prints as nothing — is how the old surface let 178
    call sites be silently placed at the identity. -/
private def placeSuffix (m : MapExpr) : String :=
  if m.isId then " @ id()"
  else match m with
    -- `shift(off)` is `#i ↦ off + #i`; the parser writes it that way round, so that is the one
    -- shape with a spelling.  Anything else gets the loud marker rather than a plausible lie.
    | .gen (.add off i) => if i == idxV then " @ shift(" ++ GExpr.pretty off ++ ")" else " @ <<UNPRINTABLE>>"
    | .table es         => " @ table[" ++ String.intercalate ", " (es.map GExpr.pretty) ++ "]"
    | _                 => " @ <<UNPRINTABLE>>"

/-- Print a predicate. -/
private def predStr : GPred → String
  -- ★ the bit test prints as the ARITHMETIC it is: `>>` right-shifts, `% 2` takes the low bit,
  --   so `k = 0` is the least significant.  `bit k of e` said none of that.
  | .testBit c n => "(" ++ c.pretty ++ " >> " ++ n.pretty ++ ") % 2 = 1"
  | .isZero e    => e.pretty ++ " = 0"
  | .nonzero e   => e.pretty ++ " != 0"

/-- Render a circuit as `.prog` lines at indent `k`.

    ★ `base` is the PROGRAM's qubit width — the record base the parser folded into every slot.
    Printing subtracts it again so the file reads 0-based, which is how it was written. -/
partial def render (base : GExpr) (k : Nat) : Circ → List String
  | .skip              => []
  | .X q               => [ind k ++ "X(" ++ q.pretty ++ ")"]
  | .H q               => [ind k ++ "H(" ++ q.pretty ++ ")"]
  | .Rz q e            =>
      if e == .lit 0 then [ind k ++ "Z(" ++ q.pretty ++ ")"]
      else [ind k ++ "Rz(" ++ q.pretty ++ ", " ++ e.pretty ++ ")"]
  | .CX a b            => [ind k ++ "CX(" ++ a.pretty ++ ", " ++ b.pretty ++ ")"]
  | .CCX a b c         =>
      [ind k ++ "CCX(" ++ a.pretty ++ ", " ++ b.pretty ++ ", " ++ c.pretty ++ ")"]
  -- ★★★ BOTH INDICES PRINT.  There is no longer a shape the surface cannot express here: the
  -- qubit and the classical slot are separate fields of `Circ.measure` and the grammar has a
  -- position for each.  (This case used to emit `<<UNPRINTABLE>>` whenever `q ≠ c`, which is
  -- exactly the disjoint record the language supports on `runAt` and the surface could not write.)
  | .measure q c       =>
      [ind k ++ "measure " ++ q.pretty ++ " -> c[" ++ (unbase base c).pretty ++ "]"]
  -- ★ the READ names the same register slot the write named.
  | .cif c b           => (ind k ++ "when c[" ++ (unbase base c).pretty ++ "]:") :: render base (k + 1) b
  -- the record parity prints the form it parses from: `when ⊕ v < n . (c[k] ∧ P):`
  | .cifPar v n c q b  =>
      (ind k ++ "when ⊕ " ++ v ++ " < " ++ n.pretty ++ " . (c[" ++ (unbase base c).pretty ++ "] ∧ "
        ++ predStr q ++ "):") :: render base (k + 1) b
  -- `CZ(a,b)` is `ctrl a (Rz b 0)`; catching it here is what keeps the two-line
  -- `ctrl a:` / `Z(b)` spelling out of the files.
  | .ctrl a (.Rz b e)  =>
      if e == .lit 0 then [ind k ++ "CZ(" ++ a.pretty ++ ", " ++ b.pretty ++ ")"]
      else (ind k ++ "ctrl " ++ a.pretty ++ ":") :: render base (k + 1) (.Rz b e)
  | .ctrl c b          => (ind k ++ "ctrl " ++ c.pretty ++ ":") :: render base (k + 1) b
  -- A placed call `g(args) @ shift(o)` is parsed to `embed o (g(args) @ id())`, so that is the
  -- one `embed` with a spelling.  The placed BLOCK `@ shift(o):` is not syntax (owner ruling
  -- 2026-08-31, `Parser.lean`); any other `embed` gets the loud marker.
  | .embed o (.call n args m) =>
      if m.isId && !isRev n then
        [ind k ++ n ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ") @ shift("
          ++ o.pretty ++ ")"]
      else [ind k ++ "<<UNPRINTABLE embed over a call with a map>>"]
  | .embed o b         => (ind k ++ "<<UNPRINTABLE placed block @ shift(" ++ o.pretty ++ ")>>") :: render base (k + 1) b
  -- `ite p a skip` ⟹ `if p:`;  `ite p skip b` ⟹ `if not p:`;  otherwise `if p:` / `else:`.
  | .ite p a b         =>
      if b == .skip then (ind k ++ "if " ++ predStr p ++ ":") :: render base (k + 1) a
      else if a == .skip then (ind k ++ "if not " ++ predStr p ++ ":") :: render base (k + 1) b
      else (ind k ++ "if " ++ predStr p ++ ":") :: render base (k + 1) a
             ++ [ind k ++ "else:"] ++ render base (k + 1) b
  | .seq a b           => render base k a ++ render base k b
  | .forRange v lo hi b =>
      (ind k ++ "for " ++ lo.pretty ++ " <= " ++ v ++ " < " ++ hi.pretty ++ ":")
        :: render base (k + 1) b
  | .forRangeH v lo hi b =>
      (ind k ++ "for " ++ lo.pretty ++ " <= " ++ v ++ " < " ++ hi.pretty ++ " headfirst:")
        :: render base (k + 1) b
  | .forRangeDown v hi b =>
      (ind k ++ "for " ++ hi.pretty ++ " > " ++ v ++ " >= 0:") :: render base (k + 1) b
  -- ★ A REVERSED call prints as `uncompute g(…)`.  The `!rev!` marker is an INTERNAL spelling of
  -- the direction and must never reach the surface — printing it verbatim would emit a name no
  -- `gadget` block declares, so the round-trip would fail at the checker rather than the parser.
  | .call n args m     =>
      [ind k ++ (if isRev n then "uncompute " ++ dropRev n else n)
        ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")"
        ++ placeSuffix m]
  -- ⚠ NO PRODUCTION.  `Circ.prim` is deleted from the grammar; the canonical lowering refuses it.
  | .prim n args       =>
      [ind k ++ "<<UNPRINTABLE prim " ++ n ++ "("
        ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")>>"]

/-- A whole gadget block. -/
def renderGadget (base : GExpr) (d : GadgetDecl) : List String :=
  let fields := "q: " ++ d.width.pretty
    ++ (if d.cwidth == .lit 0 then "" else ", c: " ++ (unbase base d.cwidth).pretty)
  ("gadget " ++ d.name ++ "[" ++ fields ++ "]("
    ++ String.intercalate ", " d.params ++ "):") :: render base 1 d.body

/-- A named map definition.

    ⚠ THE LOCAL INDEX IS SUBSTITUTED BACK TO A WRITABLE NAME.  `MapExpr.gen`'s body is a function
    of `GateLang.idxVar = "#i"`, and `#` opens a COMMENT in this grammar — printing the body raw
    gives `map shift(b)(i) = b+` on the reparse, which is an empty index expression.  Caught by
    the Shor round-trip, which is what that check is for. -/
def renderMap (m : MapDef) : String :=
  match m.body with
  | .gen e    =>
      "map " ++ m.name ++ "(" ++ String.intercalate ", " m.params ++ ")(i) = "
        ++ GExpr.pretty (e.subst [(idxVar, .var "i")])
  | .table es =>
      "map " ++ m.name ++ "(" ++ String.intercalate ", " m.params ++ ") = ["
        ++ String.intercalate ", " (es.map GExpr.pretty) ++ "]"

/-! ### `spec` blocks

⚠ THE ROUND-TRIP IS WHY THIS EXISTS.  `roundTrips` below re-parses this printer's own output, so a
`spec` block with no production here would VANISH on render and the comparison would still pass —
the gate would go green on a file whose spec had been silently dropped.  Printing it, and comparing
`specs` below, is what makes the gate cover the new column. -/

/-- Precedence level of a proposition — the mirror of `FormalRV/QParamSpec/Parser.lean` §2b.  Higher binds
    looser, so a sub-proposition is parenthesised exactly when its level exceeds its context. -/
private def spLevel : SProp → Nat
  | .tt | .ff | .cmp .. => 0
  | .not _              => 1
  | .and ..             => 2
  | .or ..              => 3
  | .imp ..             => 4
  | .iff ..             => 5
  | .allLt .. | .exLt .. => 6

/-- Print a proposition in the CANONICAL Unicode spelling of `FormalRV/QParamSpec/QParam/GRAMMAR.md`.
    ★ `∧`/`∨`/`→` are printed RIGHT-associated (left operand at the tighter context), matching what
    the parser reads and what Lean's connectives denote. -/
partial def renderSProp (ctx : Nat) (p : SProp) : String :=
  let s :=
    match p with
    | .tt          => "true"
    | .ff          => "false"
    | .cmp op l r  => l.pretty ++ " " ++ op.spelling ++ " " ++ r.pretty
    | .not q       => "¬ " ++ renderSProp 1 q
    | .and l r     => renderSProp 1 l ++ " ∧ " ++ renderSProp 2 r
    | .or  l r     => renderSProp 2 l ++ " ∨ " ++ renderSProp 3 r
    | .imp l r     => renderSProp 3 l ++ " → " ++ renderSProp 4 r
    | .iff l r     => renderSProp 4 l ++ " ↔ " ++ renderSProp 4 r
    | .allLt v b q => "∀ " ++ v ++ " < " ++ b.pretty ++ " . " ++ renderSProp 6 q
    | .exLt  v b q => "∃ " ++ v ++ " < " ++ b.pretty ++ " . " ++ renderSProp 6 q
  if spLevel p > ctx then "(" ++ s ++ ")" else s

/-- A whole `spec <unit>:` block.  PHASE 1: one line. -/
def renderSpec (s : SpecDecl) : List String :=
  ["spec " ++ s.unit ++ ":", "  requires  " ++ renderSProp 6 s.requires]

/-! ### `define` declarations — and ⚠⚠ WHAT THE ROUND-TRIP CAN AND CANNOT MEAN HERE

★★★ **THE HONEST STATEMENT, BECAUSE THE EASY ONE WOULD BE FALSE.**  `define` is implemented by
PARSE-TIME EXPANSION (`FormalRV/QParamSpec/Parser.lean` §1c): by the time a `requires` reaches `SpecDecl`, the
call `Order(a, r, N)` has been substituted away and **the call site no longer exists in the data**.
No printer can recover it.  So `roundTrips` CANNOT compare pre-expansion text, and printing an
expanded `requires` beside the `define` that produced it is not a fiction — it is the whole truth
about what the file now means.

WHAT `roundTrips` THEREFORE COMPARES, and why it still means something:

  ⚠⚠ **THE `defines` TABLE IS NO LONGER COMPARED, AND ITS CLAUSE WAS DELETED AS VACUOUS.**  This
  note used to claim the round-trip compared `f.defines == f2.defines` and that the clause made the
  `define` column visible to the gate.  It did not.  `parseFile` pass 1 SKIPS every `define ` line
  (`Parser.lean`, the `inSkipped` branch), so `ProgFile.defines` is never populated on this rail and
  the conjunct read `[] == []` — permanently true, of every file, including one whose printer arm
  was missing.  It was the `checker-clause-never-instantiated` shape inside the round-trip gate.
  Deleted together with `renderDefine`, which nothing else called.  The `define` column now lives on
  the QParamSpec rail (`QParamParser.lean`), and what actually pins its correctness is
  `FormalRV/QParamSpec/ParserCheck.lean` §15's accept-controls, cited below.
  * the `specs`, POST-EXPANSION on both sides.  The second parse re-reads an already-expanded
    proposition and expands nothing, so equality here says the expansion is STABLE — printing it
    and reading it back is the identity.  It does NOT say the expansion was correct; nothing a
    printer does could say that.  ⚠ What DOES pin correctness is `FormalRV/QParamSpec/ParserCheck.lean` §15's
    accept-controls, which compare a `define`d `requires` against the same clause WRITTEN OUT.

⚠ CONSEQUENCE, STATED PLAINLY: `renderFile` is NOT a source-recovering pretty-printer for a file
that uses `define`.  It prints a file with the SAME MEANING and fewer abbreviations.  A `define`
that is declared and never called survives verbatim; one that is called is printed AND its call
sites are printed expanded. -/

/-- A whole file, header first.  `header` is the free-form comment block at the top. -/
def renderFile (hdr : List String) (f : ProgFile) : String :=
  let hdrLines := hdr.map (fun l => "# " ++ l)
  let decls :=
    ["params  " ++ String.intercalate ", " f.params]
    ++ (if f.arrays.isEmpty then [] else ["arrays  " ++ String.intercalate ", " f.arrays])

  let mapLines := if f.maps.isEmpty then [] else "" :: f.maps.map renderMap
  let gadgetLines := f.gadgets.flatMap (fun d => "" :: renderGadget (.var Exercise.Parser.recBaseVar) d)
  let specLines := f.specs.flatMap (fun s => "" :: renderSpec s)
  String.intercalate "\n"
    (hdrLines ++ decls ++ mapLines ++ gadgetLines ++ ["", "program[q: " ++ f.qubits.pretty
        ++ (if f.records == .lit 0 then "" else ", c: " ++ f.records.pretty) ++ "]:"]
        ++ render f.qubits 1 f.prog ++ specLines) ++ "\n"

/-- The round-trip predicate, on TEXT: the file says what the AST means.  Compared under `nSeq`
    because a flat text cannot carry `seq` association. -/
def roundTrips (src : String) : Except String Bool := do
  let f ← Exercise.Parser.parseFile src
  let f2 ← Exercise.Parser.parseFile (renderFile [] f)
  return Exercise.Parser.nSeq f.prog == Exercise.Parser.nSeq f2.prog
    && f.gadgets.length == f2.gadgets.length
    && (f.gadgets.zip f2.gadgets).all (fun (a, b) =>
          a.name == b.name && a.params == b.params && a.width == b.width
          && a.cwidth == b.cwidth && Exercise.Parser.nSeq a.body == Exercise.Parser.nSeq b.body)
    -- ★ THE SPEC COLUMN IS IN THE ROUND-TRIP.  Compared with `==` (no `nSeq`-style normalisation
    --   is needed: an `SProp` has no association a flat text cannot carry, because the parser is
    --   right-associative and so is the printer).  Without this line a missing spec production
    --   would be invisible to the gate.
    && f.specs == f2.specs

end FormalRV.QParamSpec.Show
