import FormalRV.QParamSpec.Parser

/-!
# Printer for the `.prog` surface syntax

This module prints `Circ` back to `.prog` text, the partner of `FormalRV/QParamSpec/Parser.lean`;
the contract `parse (print c) = c`, up to `seq` association, is checked on the exercise files by
`FormalRV/QParamSpec/ParserCheck.lean`. It renders circuits (`render`), gadgets (`renderGadget`),
wire maps (`renderMap`), spec propositions and blocks (`renderSProp`, `renderSpec`) and whole files
(`renderFile`), and `roundTrips` tests the contract. It is distinct from the debug printer
`Circ.render`.
-/

namespace FormalRV.QParamSpec.Show

open FormalRV.QParam.GateLang
open FormalRV.QParamSpec.ProgParser (MapDef GadgetDecl ProgFile)
open FormalRV.QParamSpec.Core (CmpOp SProp SpecDecl DefBody DefineDecl)

set_option autoImplicit false
set_option relaxedAutoImplicit false

private def ind (n : Nat) : String := String.ofList (List.replicate (2 * n) ' ')

/-- Strip the record base the parser folded in, so a slot prints as the author wrote it. -/
private def unbase (base : GExpr) : GExpr → GExpr
  | .add b e => if b == base then e else .add b e
  | e => e

/-- The reserved local index of a map body. -/
private def idxV : GExpr := .var idxVar

/-- Print the placement of a call.  There is no empty case: the grammar refuses a call without
    a placement, so the identity must print as `@ id()` or the round-trip fails on its own
    output. -/
private def placeSuffix (m : MapExpr) : String :=
  if m.isId then " @ id()"
  else match m with
    -- `shift(off)` is `#i ↦ off + #i`; the parser writes it that way round, so that is the one
    -- shape with a spelling.  Anything else prints a marker that does not parse.
    | .gen (.add off i) => if i == idxV then " @ shift(" ++ GExpr.pretty off ++
      ")" else " @ <<UNPRINTABLE>>"
    | .table es         => " @ table[" ++ String.intercalate ", " (es.map GExpr.pretty) ++ "]"
    | _                 => " @ <<UNPRINTABLE>>"

/-- Print a predicate. -/
private def predStr : GPred → String
  -- the bit test prints as the arithmetic it is: `>>` right-shifts, `% 2` takes the low bit,
  --   so `k = 0` is the least significant.
  | .testBit c n => "(" ++ c.pretty ++ " >> " ++ n.pretty ++ ") % 2 = 1"
  | .isZero e    => e.pretty ++ " = 0"
  | .nonzero e   => e.pretty ++ " != 0"

/-- Render a circuit as `.prog` lines at indent `k`.

    `base` is the PROGRAM's qubit width — the record base the parser folded into every slot.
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
  -- Both indices print.  There is no shape the surface cannot express here: the qubit and the
  -- classical slot are separate fields of `Circ.measure` and the grammar has a position for each,
  -- so `q ≠ c` — the disjoint record the language supports on `runAt` — prints as written.
  | .measure q c       =>
      [ind k ++ "measure " ++ q.pretty ++ " -> c[" ++ (unbase base c).pretty ++ "]"]
  -- the read names the same register slot the write named.
  | .cif c b           => (ind k ++ "when c[" ++ (unbase base c).pretty ++ "]:") ::
    render base (k + 1) b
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
  -- one `embed` with a spelling.  The placed block `@ shift(o):` is not syntax (`Parser.lean`);
  -- any other `embed` gets the loud marker.
  | .embed o (.call n args m) =>
      if m.isId && !isRev n then
        [ind k ++ n ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ") @ shift("
          ++ o.pretty ++ ")"]
      else [ind k ++ "<<UNPRINTABLE embed over a call with a map>>"]
  | .embed o b         => (ind k ++ "<<UNPRINTABLE placed block @ shift(" ++ o.pretty ++ ")>>") ::
    render base (k + 1) b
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
  -- A reversed call prints as `uncompute g(…)`.  The `!rev!` marker is an internal spelling of
  -- the direction and must never reach the surface — printing it verbatim would emit a name no
  -- `gadget` block declares, so the round-trip would fail at the checker rather than the parser.
  | .call n args m     =>
      [ind k ++ (if isRev n then "uncompute " ++ dropRev n else n)
        ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")"
        ++ placeSuffix m]
  -- A program has no syntax for `Circ.prim`, and the lowering refuses it.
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

    The local index is substituted back to a writable name.  `MapExpr.gen`'s body is a function
    of `GateLang.idxVar = "#i"`, and `#` opens a comment in this grammar — printing the body raw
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

The round-trip is why this exists.  `roundTrips` below re-parses this printer's own output, so a
`spec` block with no production here would vanish on render and the comparison would still pass —
the gate would go green on a file whose spec had been silently dropped.  Printing it, and comparing
`specs` below, is what makes the gate cover the new column. -/

/-- Precedence level of a proposition — the mirror of `FormalRV/QParamSpec/Parser.lean` §2b.  Higher
    binds looser, so a sub-proposition is parenthesised exactly when its level exceeds its
    context. -/
private def spLevel : SProp → Nat
  | .tt | .ff | .cmp .. => 0
  | .not _              => 1
  | .and ..             => 2
  | .or ..              => 3
  | .imp ..             => 4
  | .iff ..             => 5
  | .allLt .. | .exLt .. => 6

/-- Print a proposition in the canonical Unicode spelling of
    `FormalRV/QParamSpec/QParam/GRAMMAR.md`. `∧`/`∨`/`→` are printed right-associated (left operand
    at the tighter context), matching what the parser reads and what Lean's connectives denote. -/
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

/-- A whole `spec <unit>:` block, printed as its one `requires` line. -/
def renderSpec (s : SpecDecl) : List String :=
  ["spec " ++ s.unit ++ ":", "  requires  " ++ renderSProp 6 s.requires]

/-! ### `define` declarations and the round trip

`parseFile` skips every `define` line, so `ProgFile.defines` is empty and `renderFile` prints none.
A call to a `define` in a `requires` is stored as a placeholder. `roundTrips` therefore compares the
program, the gadgets and the `specs`, and says nothing about `define`s.
`FormalRV/QParamSpec/QParam/QParamParser.lean` reads them, and
`FormalRV/QParamSpec/ParserCheck.lean` §15 tests both readers. -/

/-- A whole file, header first.  `header` is the free-form comment block at the top. -/
def renderFile (hdr : List String) (f : ProgFile) : String :=
  let hdrLines := hdr.map (fun l => "# " ++ l)
  let decls :=
    ["params  " ++ String.intercalate ", " f.params]
    ++ (if f.arrays.isEmpty then [] else ["arrays  " ++ String.intercalate ", " f.arrays])

  let mapLines := if f.maps.isEmpty then [] else "" :: f.maps.map renderMap
  let gadgetLines := f.gadgets.flatMap
    (fun d => "" :: renderGadget (.var FormalRV.QParamSpec.ProgParser.recBaseVar) d)
  let specLines := f.specs.flatMap (fun s => "" :: renderSpec s)
  String.intercalate "\n"
    (hdrLines ++ decls ++ mapLines ++ gadgetLines ++ ["", "program[q: " ++ f.qubits.pretty
        ++ (if f.records == .lit 0 then "" else ", c: " ++ f.records.pretty) ++ "]:"]
        ++ render f.qubits 1 f.prog ++ specLines) ++ "\n"

/-- The round-trip predicate, on text: the file says what the AST means.  Compared under `nSeq`
    because a flat text cannot carry `seq` association. -/
def roundTrips (src : String) : Except String Bool := do
  let f ← FormalRV.QParamSpec.ProgParser.parseFile src
  let f2 ← FormalRV.QParamSpec.ProgParser.parseFile (renderFile [] f)
  return FormalRV.QParamSpec.ProgParser.nSeq f.prog == FormalRV.QParamSpec.ProgParser.nSeq f2.prog
    && f.gadgets.length == f2.gadgets.length
    && (f.gadgets.zip f2.gadgets).all (fun (a, b) =>
          a.name == b.name && a.params == b.params && a.width == b.width
          && a.cwidth == b.cwidth && ProgParser.nSeq a.body == ProgParser.nSeq b.body)
    -- The spec column is in the round-trip.  Compared with `==` (no `nSeq`-style normalisation
    --   is needed: an `SProp` has no association a flat text cannot carry, because the parser is
    --   right-associative and so is the printer).  Without this line a missing spec production
    --   would be invisible to the gate.
    && f.specs == f2.specs

end FormalRV.QParamSpec.Show
