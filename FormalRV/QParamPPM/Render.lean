/-
  FormalRV.QParamPPM.Render
  ─────────────────────────
  **THE `.qppm` PRINTER — one language at the PPM layer, and now it can be WRITTEN as well as read.**

  `Body = PPMSymN`: the `.qppm` surface and the descent AST are the SAME object, which is why adding
  this layer did not grow the one-syntax-per-layer ratchet.  What was missing was a way OUT.
  `Parser.lean`/`File.lean` read `.qppm`; nothing wrote it.  So the corpus emitters could not produce
  a structure-preserving artifact even though `Circ.toPPMSymN` produces a structure-preserving TERM,
  and they went through `PPMSymN.eventsIn` — the INLINER — instead.

  ⚠⚠ WHAT THAT COST, MEASURED.  `20_Grover.prog` declares SEVEN gadgets and ELEVEN loops.  In the
  emitted `.ppm`, `.qec` and `.sysprog` there were ZERO of each: `groverIterate`, `groverDiffusion`,
  `groverOracle`, `mcz`, `andChain`, `andChainRev`, `groverStep` did not survive the arrow.  Every
  `gadget`/`for` string a grep found in those files was inside a COMMENT.

  ★ THE CORRECT ARROW WAS ALREADY THERE.  `Circ.toPPMSymN` maps `.call → .call`, `forRange →
  forRange`, and lowers ONLY the leaves — `H q` to three `rot` (the Z–X–Z Euler decomposition),
  `Rz q k` to one, `X`/`CX`/`CCX` to `gate`, `measure` to `meas`, `cif` to `cond`.  That is exactly
  "locally compile the gates to PPM, do not inline".  Its own comment says the alternative "is
  fuel-bounded and loses the loop and gadget structure this layer exists to keep".

  ## ⚠ THE PRINTER IS TOTAL, AND THAT IS THE POINT

  Every `PPMSymN` constructor has a case here and a production in `File.lean`.  A printer with a
  hole would put the corpus back where it was: unable to write down what the arrow builds, and
  routed through an inliner to compensate.  `renderBody` therefore takes no `Option` and has no
  fallback case — a new constructor is a COMPILE ERROR at the place that must decide how it reads.
-/
import FormalRV.QParamPPM.Ast

namespace FormalRV.QParamPPM.Render

open FormalRV.Shor.Program.GateLang FormalRV.Descent.CoherentPPM FormalRV.PPM.Prog
open FormalRV.Descent

/-! ## §1. Leaves. -/

def kindLetter : PKind → String
  | .x => "X" | .y => "Y" | .z => "Z"

/-- `Z q[0] Z q[1]` — each factor NAMES ITS REGISTER.  ⚠ `Z[0]` said nothing about what `0` is. -/
def pauliOf (P : List (PKind × GExpr)) : String :=
  String.intercalate " " (P.map (fun f => kindLetter f.1 ++ " q[" ++ f.2.pretty ++ "]"))

/-- The same, for a rotation axis (`PFactorS` carries its fields the other way round). -/
def axisOf (P : List PFactorS) : String :=
  String.intercalate " " (P.map (fun f => kindLetter f.kind ++ " q[" ++ f.qubit.pretty ++ "]"))

/-- ⚠ EVERY OPERAND NAMES ITS REGISTER, exactly as a Pauli factor does.  `gate CX[a, b]` did not
say that `a` and `b` were qubits; `gate CX q[a], q[b]` does. -/
def gateOf : GateS → String
  -- ⚠ `GateS.I` HAS NO SURFACE FORM and `toPPMSymN` never produces one; printed as the identity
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
  | .gen (.add a (.var v)) => if v == idxVar then "@ shift(" ++ a.pretty ++ ")"
                              else "@ shift(" ++ (GExpr.add a (.var v)).pretty ++ ")"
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

def renderBody : Nat → PPMSymN → List String
  | _, .nop            => []
  | i, .gate g         => [ind i ++ gateOf g]
  | i, .rot r          => [ind i ++ rotOf r]
  | i, .meas q c       => [ind i ++ "measure Z q[" ++ q.pretty ++ "] -> c[" ++ c.pretty ++ "]"]
  | i, .measP P dst    => [ind i ++ "measure " ++ pauliOf P ++ " -> c[" ++ dst.pretty ++ "]"]
  | i, .frameP P       => [ind i ++ "frame " ++ pauliOf P]
  | i, .prepMagic sp d => [ind i ++ "prepare " ++ sp.pretty ++ " -> q[" ++ d.pretty ++ "]"]
  -- ★ THE PARAMETRIC ROTATION CARRIES ITS COST ON ITS OWN LINE.  A reader can price it without
  --   knowing a synthesis algorithm, and a checker can hold the program to what it wrote.
  -- ★ THE SITES ARE NAMED, NOT COUNTED: `anc[lo,hi)` and `c[lo,hi)`, the same half-open form
  --   `.qec` uses for `alloc anc[0,5)`.  A count cannot say whether two rotations collide.
  | i, .ppmRot ax e m al ah cl ch =>
      [ind i ++ "ppmrot(pi/2^" ++ expOf e ++ ") " ++ axisOf ax
        ++ " with " ++ m.pretty ++ " magic states"
        ++ " anc[" ++ al.pretty ++ "," ++ ah.pretty ++ ")"
        ++ " c[" ++ cl.pretty ++ "," ++ ch.pretty ++ ")"]
  | i, .call nm as m   =>
      [ind i ++ nm ++ "(" ++ String.intercalate ", " (as.map GExpr.pretty) ++ ") " ++ mapOf m]
  | i, .app a b        => renderBody i a ++ renderBody i b
  | i, .cond c b       =>
      (ind i ++ "when c[" ++ c.pretty ++ "]:") :: renderBody (i + 2) b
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

/-- **THE ARTIFACT.**  ⚠ No comments: the owner's directive is that these are read as PROGRAMS. -/
def renderFile (f : QppmFile) : String :=
  let hdr := if f.params.isEmpty then [] else
    ["params  " ++ String.intercalate ", " f.params, ""]
  let gs := f.gadgets.flatMap renderGadget
  let prog := ("program[q: " ++ f.qubits.pretty ++ ", c: " ++ f.cwidth.pretty ++ "]:")
                :: renderBody 2 f.prog
  String.intercalate "\n" (hdr ++ gs ++ prog) ++ "\n"

end FormalRV.QParamPPM.Render
