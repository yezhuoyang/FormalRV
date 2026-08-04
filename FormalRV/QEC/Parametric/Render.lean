/-
  FormalRV.QEC.Parametric.Render
  ──────────────────────────────
  **THE HUMAN-READABLE SURFACE-CODE PROGRAM.**  Definitions only (house rule: spec ⟂ proof);
  the guards and theorems are in `RenderCheck.lean`.

  Owner's requirement, verbatim: *"design a clear pretty printed Syntax, so Human being can
  actually read the compiled parametric program"*, and *"the d round syndrome extraction / Logical
  measurement must exist (For fixed d)"*.

  So every quantum statement prints THREE lines that a human can check independently:

      LOGICAL   what logical operator is measured, on which patches
      SURGERY   the lattice-surgery merge that realises it, and its d rounds of syndrome
                extraction — the fault-tolerance content, printed as a number, not implied
      FRAME     what classical Pauli-frame update follows

  and loops print as loops, so the listing is a few hundred lines regardless of N.

  ## The printout is the cheapest detector for the blindness defect

  `compilePPM` (StimDriver.lean:60) maps `useT q` and `measure c P` to the same circuit.  If a
  lowering is still blind, its two statements PRINT IDENTICALLY.  `RenderCheck.lean` turns that
  into an actual check rather than an invitation to eyeball it.
-/
import FormalRV.QEC.Parametric.Syntax

namespace FormalRV.QEC.Parametric

open FormalRV.PPM.Prog

/-! ## §1. Board naming.

Patches are named, not numbered, so a human reads `sd27[j+1]` rather than a global wire index. -/

/-- How the printed program names its patches: a family name plus the code distance. -/
structure BoardStyle where
  patch : String
  d     : Nat
  deriving Inhabited

/-- `sd27[j+1]` — a patch address at a symbolic wire. -/
def renderPatch (b : BoardStyle) (e : IdxExpr) : String :=
  b.patch ++ "[" ++ e.pretty ++ "]"

/-- The axis letter with its logical bar: `X̄`, `Ȳ`, `Z̄`. -/
def renderAxis : PKind → String
  | .x => "X̄"
  | .y => "Ȳ"
  | .z => "Z̄"

/-- `Z̄[sd27[j]]·Z̄[sd27[j+1]]` — the addressed logical operator. -/
def renderLogicalOp (b : BoardStyle) (op : LogicalOp) : String :=
  match op.wires with
  | [] => "I"
  | ws => String.intercalate "·"
            (ws.map (fun w => renderAxis op.axis ++ "[" ++ renderPatch b w ++ "]"))

/-- `{sd27[j], sd27[j+1]}` — the patch set a merge spans. -/
def renderPatchSet (b : BoardStyle) (ws : List IdxExpr) : String :=
  "{" ++ String.intercalate ", " (ws.map (renderPatch b)) ++ "}"

/-- `c[j] ^^ c[0]` — an outcome parity. -/
def renderParityS (sel : List IdxExpr) : String :=
  match sel with
  | [] => "0"
  | ss => String.intercalate " ^^ " (ss.map (fun s => "c[" ++ s.pretty ++ "]"))

/-! ## §2. The three lines of a statement.

`surgeryLine` is where the owner's hard requirement becomes visible: it always prints the merge
AND its round count, so a reader can see that the `d` rounds exist for every logical operation. -/

/-- The merge and its `d` rounds of syndrome extraction. -/
def surgeryLine (b : BoardStyle) (ws : List IdxExpr) : String :=
  "merge " ++ renderPatchSet b ws ++ " ; " ++ toString b.d
    ++ " rounds syndrome extraction ; split"

/-- Statements print as an aligned block.  A frame update prints `no physical operations` — it is
classical bookkeeping, and saying so is what keeps it distinguishable from a measurement that
happens to be cheap. -/
def renderStmtS (b : BoardStyle) : QecStmtS → List String
  | .meas dst op =>
      [ "LOGICAL  measure " ++ renderLogicalOp b op ++ "  → c[" ++ dst.pretty ++ "]"
      , "SURGERY  " ++ surgeryLine b op.wires ]
  | .measSel dst sel opT opE =>
      [ "LOGICAL  measure  if " ++ renderParityS sel ++ " then "
          ++ renderLogicalOp b opT ++ "  else " ++ renderLogicalOp b opE
          ++ "  → c[" ++ dst.pretty ++ "]"
      , "SURGERY  " ++ surgeryLine b ((opT.wires ++ opE.wires).dedup)
          ++ "   (axis selected by " ++ renderParityS sel ++ ")" ]
  | .magicT q m =>
      [ "LOGICAL  useT " ++ renderPatch b q ++ "   (teleport through magic patch "
          ++ renderPatch b m ++ ")"
      , "SURGERY  " ++ surgeryLine b [q, m]
      , "FRAME    S-correction on " ++ renderPatch b q ++ " if outcome = 1" ]
  | .magicCCZ a bq c mA mB mC =>
      [ "LOGICAL  useCCZ " ++ renderPatchSet b [a, bq, c]
          ++ "   (three magic patches " ++ renderPatchSet b [mA, mB, mC] ++ ")"
      , "SURGERY  " ++ surgeryLine b [a, mA]
      , "SURGERY  " ++ surgeryLine b [bq, mB]
      , "SURGERY  " ++ surgeryLine b [c, mC]
      , "FRAME    CZ-corrections from the three outcomes" ]
  | .frameUpd op =>
      [ "FRAME    " ++ renderLogicalOp b op ++ "   (no physical operations)" ]
  | .condFrame par op =>
      [ "FRAME    if " ++ renderParityS par ++ " == 1 then " ++ renderLogicalOp b op
          ++ "   (no physical operations)" ]

/-! ## §3. The program.

`forRange` prints its body ONCE, indented under a `for` header.  That is the whole reason the
listing stays finite. -/

/-- Indent by `n` levels. -/
def indent (n : Nat) : String := String.mk (List.replicate (2 * n) ' ')

/-- Render a parametric program as lines.  The loop body is emitted once, so the output size is
the SYNTAX size — independent of every parameter and of `N`. -/
def renderProgS (b : BoardStyle) : Nat → QecProgS → List String
  | _, .skip => []
  | i, .stmt s => (renderStmtS b s).map (fun l => indent i ++ l)
  | i, .seq p q => renderProgS b i p ++ renderProgS b i q
  | i, .forRange v lo hi body =>
      (indent i ++ "for " ++ v ++ " in " ++ lo.pretty ++ " .. " ++ hi.pretty ++ ":")
        :: renderProgS b (i + 1) body

/-- The header: what code, what distance, how many rounds per logical operation. -/
def renderHeader (b : BoardStyle) (params : List String) : List String :=
  [ "QEC PROGRAM — rotated surface code, d = " ++ toString b.d
  , "  patches      : " ++ b.patch ++ "[·], distance " ++ toString b.d
  , "  per logical op: 1 lattice-surgery merge + " ++ toString b.d
      ++ " rounds of syndrome extraction"
  , "  parameters   : " ++ String.intercalate ", " params
  , "" ]

/-- The whole listing: header, then the program. -/
def renderProgram (b : BoardStyle) (params : List String) (p : QecProgS) : List String :=
  renderHeader b params ++ renderProgS b 0 p

/-- The listing as one string. -/
def render (b : BoardStyle) (params : List String) (p : QecProgS) : String :=
  String.intercalate "\n" (renderProgram b params p)

end FormalRV.QEC.Parametric
