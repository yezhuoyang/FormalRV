/-
  Exercise.Show — THE PRINTER FOR THE ONE SURFACE SYNTAX.  `Circ` ⟶ `.prog` text.

  The partner of `Exercise/Parser.lean`.  Together they define the grammar exactly once: the
  contract `parse (print c) = c` (up to `seq` association, which no flat text can carry) is what
  makes the `.prog` file "say what the AST means", and `Exercise/ParserCheck.lean` runs it on all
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
import Exercise.Parser

namespace Exercise.Show

open FormalRV.Shor.Program.GateLang
open Exercise.Parser (MapDef GadgetDecl ProgFile)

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
    | .gen (.add off i) => if i == idxV then " @ shift(" ++ off.pretty ++ ")" else " @ <<UNPRINTABLE>>"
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
  -- `CZ(a,b)` is `ctrl a (Rz b 0)`; catching it here is what keeps the two-line
  -- `ctrl a:` / `Z(b)` spelling out of the files.
  | .ctrl a (.Rz b e)  =>
      if e == .lit 0 then [ind k ++ "CZ(" ++ a.pretty ++ ", " ++ b.pretty ++ ")"]
      else (ind k ++ "ctrl " ++ a.pretty ++ ":") :: render base (k + 1) (.Rz b e)
  | .ctrl c b          => (ind k ++ "ctrl " ++ c.pretty ++ ":") :: render base (k + 1) b
  | .embed o b         => (ind k ++ "@ shift(" ++ o.pretty ++ "):") :: render base (k + 1) b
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
        ++ (e.subst [(idxVar, .var "i")]).pretty
  | .table es =>
      "map " ++ m.name ++ "(" ++ String.intercalate ", " m.params ++ ") = ["
        ++ String.intercalate ", " (es.map GExpr.pretty) ++ "]"

/-- A whole file, header first.  `header` is the free-form comment block at the top. -/
def renderFile (hdr : List String) (f : ProgFile) : String :=
  let hdrLines := hdr.map (fun l => "# " ++ l)
  let decls :=
    ["params  " ++ String.intercalate ", " f.params]
    ++ (if f.arrays.isEmpty then [] else ["arrays  " ++ String.intercalate ", " f.arrays])

  let mapLines := if f.maps.isEmpty then [] else "" :: f.maps.map renderMap
  let gadgetLines := f.gadgets.flatMap (fun d => "" :: renderGadget (.var Exercise.Parser.recBaseVar) d)
  String.intercalate "\n"
    (hdrLines ++ decls ++ mapLines ++ gadgetLines ++ ["", "program[q: " ++ f.qubits.pretty
        ++ (if f.records == .lit 0 then "" else ", c: " ++ f.records.pretty) ++ "]:"] ++ render f.qubits 1 f.prog) ++ "\n"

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

end Exercise.Show
