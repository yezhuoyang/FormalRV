/-
  FormalRV.QParamPPM.Render
  ─────────────────────────
  **THE `.qppm` PRINTER — one language at the PPM layer, and now it can be WRITTEN as well as read.**

  `Body = QParamPPMAST`: the `.qppm` surface and the descent AST are the SAME object, which is why adding
  this layer did not grow the one-syntax-per-layer ratchet.  What was missing was a way OUT.
  `Parser.lean`/`File.lean` read `.qppm`; nothing wrote it.  So the corpus emitters could not produce
  a structure-preserving artifact even though `Circ.toQParamPPMAST` produces a structure-preserving TERM,
  and they went through `QParamPPMAST.eventsIn` — the INLINER — instead.

  ⚠⚠ WHAT THAT COST, MEASURED.  `Grover.prog` declares SEVEN gadgets and ELEVEN loops.  In the
  emitted `.ppm`, `.qec` and `.sysprog` there were ZERO of each: `groverIterate`, `groverDiffusion`,
  `groverOracle`, `mcz`, `andChain`, `andChainRev`, `groverStep` did not survive the arrow.  Every
  `gadget`/`for` string a grep found in those files was inside a COMMENT.

  ★ THE CORRECT ARROW WAS ALREADY THERE.  `Circ.toQParamPPMAST` maps `.call → .call`, `forRange →
  forRange`, and lowers ONLY the leaves — `H q` to three `rot` (the Z–X–Z Euler decomposition),
  `Rz q k` to one, `X`/`CX`/`CCX` to `gate`, `measure` to `meas`, `cif` to `cond`.  That is exactly
  "locally compile the gates to PPM, do not inline".  Its own comment says the alternative "is
  fuel-bounded and loses the loop and gadget structure this layer exists to keep".

  ## ⚠ THE PRINTER IS TOTAL, AND THAT IS THE POINT

  Every `QParamPPMAST` constructor has a case here and a production in `File.lean`.  A printer with a
  hole would put the corpus back where it was: unable to write down what the arrow builds, and
  routed through an inliner to compensate.  `renderBody` therefore takes no `Option` and has no
  fallback case — a new constructor is a COMPILE ERROR at the place that must decide how it reads.
-/
import FormalRV.QParamPPM.Ast

namespace FormalRV.QParamPPM.Render

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.PPM.Prog
open FormalRV.Descent

/-! ## §1. Leaves. -/

def kindLetter : PKind → String
  | .x => "X" | .y => "Y" | .z => "Z"

/-- `Z q[0] Z anc[1]` — each factor NAMES ITS REGISTER.  ⚠ `Z[0]` said nothing about what `0` is.

★ ONE PRINTER, NOT TWO.  `measP`/`frameP` used to carry `List (PKind × GExpr)` while `RotSym.axis`
carried `List PFactorS` — the same object, spelled two ways, needing two printers whose field order
was reversed.  Both are `List PFactorS` now, which is what lets a joint measurement mix registers. -/
def axisOf (P : List PFactorS) : String :=
  String.intercalate " "
    (P.map (fun f => kindLetter f.kind ++ " " ++ f.reg.pretty ++ "[" ++ f.qubit.pretty ++ "]"))

/-- ⚠ EVERY OPERAND NAMES ITS REGISTER, exactly as a Pauli factor does.  `gate CX[a, b]` did not
say that `a` and `b` were qubits; `gate CX q[a], q[b]` does. -/
def gateOf : GateS → String
  -- ⚠ `GateS.I` HAS NO SURFACE FORM and `toQParamPPMAST` never produces one; printed as the identity
  --   `X` twice would be a lie, so it prints a comment-free no-op the reader rejects loudly.
  | .I         => "gate I q[0]"
  | .X q       => "gate X q[" ++ q.pretty ++ "]"
  | .CX a b    => "gate CX q[" ++ a.pretty ++ "], q[" ++ b.pretty ++ "]"
  | .CCX a b c => "gate CCX q[" ++ a.pretty ++ "], q[" ++ b.pretty ++ "], q[" ++ c.pretty ++ "]"

/-- ⚠ THE EXPONENT IS PARENTHESISED WHEN IT IS COMPOUND.  `rzRotSym` builds `exp = k+1`, which
printed as `pi/2^0+1` — and that reads as `(pi/2^0)+1`, a different number.  It happened to
round-trip only because the whole remainder of the field is the exponent; a reader had no such
luck. -/
def expOf (e : GExpr) : String :=
  match e with
  | .lit _ => e.pretty
  | .var _ => e.pretty
  | _      => "(" ++ e.pretty ++ ")"

def rotOf (r : RotSym) : String :=
  "rot " ++ axisOf r.axis ++ " by " ++ (if r.neg then "-" else "") ++ "pi/2^" ++ expOf r.exp

/-- **THE PLACEMENT MAP, PRINTED AS THE READER SPELLS IT.**

⚠ `MapExpr.idM` IS `.gen (.var idxVar)` and `shift(a)` IS `.gen (.add a (.var idxVar))` — the
binder `#i` is part of the STORED term, not of the surface.  Printing the stored expression whole
emitted `shift(a + #i)`, which the reader then read as `shift(a + #i)(i) = a + #i + i`: a map that
means something else, and one whose `#i` the expression reader rejects outright.  The round-trip
check caught it on the first run. -/
def mapOf : MapExpr → String
  | .gen (.var v)          => if v == idxVar then "@ id()" else "@ shift(" ++ v ++ ")"
  | .gen (.add a (.var v)) => if v == idxVar then "@ shift(" ++ GExpr.pretty a ++ ")"
                              else "@ shift(" ++ GExpr.pretty (GExpr.add a (.var v)) ++ ")"
  | .gen e                 => "@ shift(" ++ e.pretty ++ ")"
  | .table _               => "@ id()"

/-- **THE PREDICATE, IN THE SPELLING THE READER ACCEPTS.**

⚠⚠ NOT `GPred.pretty`.  That prints `bit k of e`, which `QParamSpec/Parser.lean` RETIRED and now
refuses in as many words -- *"`bit k of e` is gone -- it did not say which end `k` counts from"* --
and it prints `≠` where the reader wants `!=`.  A shared printer emitting text its own reader
rejects is a printer nobody can round-trip; caught here by the emitter parsing its own output. -/
def predOf : GPred → String
  | .testBit c n => "(" ++ c.pretty ++ " >> " ++ n.pretty ++ ") % 2 = 1"
  | .isZero e    => e.pretty ++ " = 0"
  | .nonzero e   => e.pretty ++ " != 0"

def ind (n : Nat) : String := String.ofList (List.replicate n ' ')

/-! ## §2. ★★ THE BODY.

⚠ A WORKLIST WOULD NOT HELP HERE and structural recursion is right: a `.qppm` body is the PROGRAM's
shape, so its depth is the program's nesting depth — not one node per instruction.  That is the
whole difference between this artifact and the flattened one. -/

def renderBody : Nat → QParamPPMAST → List String
  | _, .nop            => []
  | i, .gate g         => [ind i ++ gateOf g]
  | i, .rot r          => [ind i ++ rotOf r]
  -- ⚠ `.meas`'s destination is a bare `GExpr`, NOT a `CSite`: a single-wire Z measurement is
  --   always a source-program RECORD.  Printing it with `CSite.pretty` emitted a bare `0` and the
  --   round-trip refused it -- the register has to be written here.
  | i, .meas q c       => [ind i ++ "measure Z q[" ++ q.pretty ++ "] -> c[" ++ c.pretty ++ "]"]
  | i, .measP P dst    => [ind i ++ "measure " ++ axisOf P ++ " -> " ++ dst.pretty]
  -- ★ A RECORD PARITY, in the reader's spelling (`docs/design/RECORD_PARITY_GUARD.md` §4).
  | i, .parityC v n s q d =>
      [ind i ++ "parity " ++ d.pretty ++ " <- ⊕ " ++ v ++ " < " ++ n.pretty ++ " . ("
        ++ s.pretty ++ " ∧ " ++ predOf q ++ ")"]
  | i, .frameP P       => [ind i ++ "frame " ++ axisOf P]
  -- ★ THE CLIFFORD FRAME NAMES ITS ANGLE.  `frame Z q[0]` is a PAULI update; an S-type one is a
  --   different group element and must not print the same.
  | i, .frameC r       => [ind i ++ "frame(" ++ (if r.neg then "-" else "") ++ "pi/2^"
                             ++ expOf r.exp ++ ") " ++ axisOf r.axis]
  -- ★ A MAGIC STATE ARRIVES IN THE RESOURCE REGISTER, ALWAYS.  It is handed over by a factory,
  --   it is not one of the program's qubits, and an `anc` site is the one a call's `@ shift` does
  --   not move.  There is no `prepare ... -> q[..]` form.
  | i, .prepMagic sp d => [ind i ++ "prepare " ++ sp.pretty ++ " -> anc[" ++ d.pretty ++ "]"]
  -- ★ THE NINE-SITE `|AutoCCZ⟩`, named by its base site (the OCaml printer's spelling).
  | i, .prepAutoCcz d  => [ind i ++ "prepare |AutoCCZ> -> anc[" ++ d.pretty ++ "]"]
  -- ★ THE PARAMETRIC ROTATION CARRIES ITS COST ON ITS OWN LINE.  A reader can price it without
  --   knowing a synthesis algorithm, and a checker can hold the program to what it wrote.
  -- ★ THE SITES ARE NAMED, NOT COUNTED: `anc[lo,hi)` and `c[lo,hi)`, the same half-open form
  --   `.qec` uses for `alloc anc[0,5)`.  A count cannot say whether two rotations collide.
  -- ⚠ THE SIGN GOES INSIDE `ppmrot(`, immediately before `pi`.  The reader dispatches on the
  --   literal `"ppmrot("` and then does `l.drop 7`; a sign spelled anywhere outside those
  --   parentheses falls through to the gadget-call catch-all and is reported against the wrong
  --   production.  ★ It is the rotation's DIRECTION, never part of its cost.
  | i, .ppmRot ng ax e m al ah cl ch =>
      [ind i ++ "ppmrot(" ++ (if ng then "-" else "") ++ "pi/2^" ++ expOf e ++ ") " ++ axisOf ax
        ++ " with " ++ m.pretty ++ " magic states"
        ++ " anc[" ++ al.pretty ++ "," ++ ah.pretty ++ ")"
        ++ " c[" ++ cl.pretty ++ "," ++ ch.pretty ++ ")"]
  | i, .call nm as m   =>
      let name := if isRev nm then "uncompute " ++ dropRev nm else nm
      [ind i ++ name ++ "(" ++ String.intercalate ", " (as.map GExpr.pretty) ++ ") " ++ mapOf m]
  | i, .app a b        => renderBody i a ++ renderBody i b
  | i, .cond c b       =>
      (ind i ++ "when " ++ c.pretty ++ ":") :: renderBody (i + 2) b
  -- ★ THE NEGATED GUARD, `when !m[k]:` (the OCaml printer's spelling).
  | i, .condNot c b    =>
      (ind i ++ "when !" ++ c.pretty ++ ":") :: renderBody (i + 2) b
  | i, .embed off b    =>
      (ind i ++ "@ shift(" ++ off.pretty ++ "):") :: renderBody (i + 2) b
  | i, .forRange v lo hi b =>
      (ind i ++ "for " ++ lo.pretty ++ " <= " ++ v ++ " < " ++ hi.pretty ++ ":")
        :: renderBody (i + 2) b
  | i, .forRangeH v lo hi b =>
      (ind i ++ "for " ++ lo.pretty ++ " <= " ++ v ++ " < " ++ hi.pretty ++ " headfirst:")
        :: renderBody (i + 2) b
  | i, .forRangeDown v hi b =>
      (ind i ++ "for " ++ hi.pretty ++ " > " ++ v ++ " >= 0:") :: renderBody (i + 2) b
  | i, .ite p x y      =>
      -- ⚠ `predOf`, not `repr` (which prints the Lean CONSTRUCTOR PATH) and not `GPred.pretty`
      --   (which prints a RETIRED spelling the reader refuses).
      -- ⚠⚠ AN EMPTY BRANCH MUST NOT BE PRINTED AS AN EMPTY BLOCK: a bare `else:` under a one-armed
      --   `if` produced "`else` has an empty body", refused by the reader.  A `.nop` THEN-branch is
      --   printed by NEGATING the predicate, which is how `parsePred` stores `not p`.
      let xs := renderBody (i + 2) x
      let ys := renderBody (i + 2) y
      if xs.isEmpty && ys.isEmpty then []
      else if ys.isEmpty then (ind i ++ "if " ++ predOf p ++ ":") :: xs
      else if xs.isEmpty then (ind i ++ "if not " ++ predOf p ++ ":") :: ys
      else (ind i ++ "if " ++ predOf p ++ ":") :: xs ++ [ind i ++ "else:"] ++ ys

/-! ## §3. The file. -/

/-- One `gadget name(params):` block. -/
def renderGadget (g : PPMGadget) : List String :=
  (("gadget " ++ g.name ++ "(" ++ String.intercalate ", " g.params ++ "):")
    :: renderBody 2 g.body) ++ [""]

/-- **THE ARTIFACT.**  ⚠ No comments: the owner's directive is that these are read as PROGRAMS.

★★ A FILE WITH NO TOP-LEVEL PROGRAM IS A **LIBRARY**, AND IT MUST NOT GROW AN EMPTY ONE.
`cuccaro.prog`, `gidney.prog`, `modmult.prog` and `primer.prog` define gadgets and nothing else —
they have no `program` line at all.  Emitting `program[q: …, c: …]:` with nothing under it produced
a file the reader refused in as many words (*"`program` has an empty body"*), so four of the
sixteen programs in the tree could not be written down.  The reader has always tolerated a missing
`program` block; only the printer insisted on one.

⚠ The widths go with the block, and that is correct: a library has no width.  Its gadgets are
parametric and take their placement from whoever calls them. -/
def renderFile (f : QppmFile) : String :=
  -- ★★★★ THE HEADER CARRIES `amps` AND THE `define` TABLE.  ⚠⚠ A PRINTER THAT DROPS THEM MAKES
  --   THE ARTIFACT UNABLE TO RESOLVE ITS OWN SPECS — and the round-trip gate catches it only
  --   because the READER keeps them, so the two must be restored together.
  -- ★ Layout is the corpus's: `params`, then `amps` on the next line, then a blank, then the
  --   `define` block, then a blank.  `Lookup.qppm` has both; `PauliLoop.qppm` has defines
  --   and no amps; `Pauli.qppm` has neither.
  let hdrParams := if f.params.isEmpty then [] else
    ["params  " ++ String.intercalate ", " f.params]
  let hdrAmps := if f.amps.isEmpty then [] else
    ["amps    " ++ String.intercalate ", " f.amps]
  let hdrDefs := if f.defines.isEmpty then [] else f.defines ++ [""]
  let hdr := if hdrParams.isEmpty && hdrAmps.isEmpty then hdrDefs
             else hdrParams ++ hdrAmps ++ [""] ++ hdrDefs
  let gs := f.gadgets.flatMap renderGadget
  let body := renderBody 2 f.prog
  let prog := if body.isEmpty then [] else
    ("program[q: " ++ f.qubits.pretty ++ ", c: " ++ f.cwidth.pretty ++ "]:") :: body
  -- ★★ THE QParamSpecPPM BLOCK.  ⚠ The printer emitted NO spec at all, so every `.qppm` written
  --   so far claimed nothing — and `specPPMCostOK` passes VACUOUSLY on a file with no `resource`
  --   line.  All fourteen artifacts were silently unspecified while appearing to be checked.
  -- ★★ ONE SPEC PER UNIT — the gadgets AND the program, exactly as `.prog` has.  `f.specs` carries
  --   each block's lines verbatim; the program reader does not interpret them and neither does the
  --   printer.  ⚠ The `requires?`/`resource?` fallback is kept for a file that was built with only
  --   those fields set, so nothing that used to print stops printing.
  let spec :=
    if !f.specs.isEmpty then
      f.specs.flatMap (fun (unit, lines) => ("" :: ("spec " ++ unit ++ ":") :: lines))
    else
      match f.requires?, f.resource? with
      | none, none => []
      | rq, rs =>
          ["", "spec program:"]
          ++ (match rq with | some r => ["  requires  " ++ r] | none => [])
          ++ (match rs with
              | some kvs =>
                  ["  resource  { " ++ String.intercalate ", "
                     (kvs.map (fun kv => kv.1 ++ ": " ++ kv.2)) ++ " }"]
              | none => [])
  String.intercalate "\n" (hdr ++ gs ++ prog ++ spec) ++ "\n"

end FormalRV.QParamPPM.Render
