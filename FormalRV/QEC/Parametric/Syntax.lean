/-
  FormalRV.QEC.Parametric.Syntax
  ──────────────────────────────
  **THE PARAMETRIC, PRINTABLE QEC PROGRAM.**  Definitions only (house rule: spec ⟂ proof).

  The owner's requirement: the compiled program must stay parametric at the QEC layer — loops stay
  loops, parameters stay parameters — and it must be PRETTY-PRINTABLE, so a human can read and
  check the surface-code program the way they can read the PPM program.  Printability is the TEST
  of parametricity: a form you cannot print in a few hundred lines is not parametric, it is merely
  compressed.

  This is why a flat form cannot serve.  Measured directly: the ground Shor program
  `exactShorPPMFrame` cannot be evaluated at ANY parameters — it is marked `noncomputable`
  (FixedBridgeProof.lean:266) and, independently, its flat lowering `lowerFlatN`
  (ExactShorPPM.lean:158) is non-tail-recursive and overflows the Lean interpreter stack even at
  the smallest parameters (k=1, bits=2, N=3, famWidth = 149).  A flat QEC image of it would be
  strictly larger.  Loops must survive compilation, or there is nothing to print.

  ## Why a local index expression

  `GExpr` (Shor/Program/GateLang.lean:40) is the repo's symbolic index type, and this module does
  NOT reuse it — because it cannot.  `scripts/check_layering.py:90` makes R2 a HARD rule: no file
  under `FormalRV/QEC/` may import `FormalRV.Shor.*`.  `IdxExpr` is therefore the QEC layer's own,
  deliberately minimal, and the duplication is recorded here rather than hidden.

  ⚠ `GExpr.prettyP` (GateLang.lean:71) additionally has a real precedence bug — its `.add`/`.sub`
  arms pass `false` to BOTH children, so `sub A (add t 1)` prints as `A - t + 1`, which denotes a
  different number.  `IdxExpr.fmt` below does not repeat it (see `Render.lean`'s controls).
-/
import FormalRV.QEC.Parametric.Lower

namespace FormalRV.QEC.Parametric

open FormalRV.PPM.Prog

/-! ## §1. Symbolic index expressions.

Named loop variables and symbolic offsets — NOT de Bruijn indices.  This is forced by the
printability requirement: `sd3[j+1]` is checkable by a human, `sd3[#0+1]` is not. -/

/-- A symbolic index: literals, named parameters/loop variables, and arithmetic. -/
inductive IdxExpr where
  | lit (n : Nat)
  | var (name : String)
  | add (a b : IdxExpr)
  | sub (a b : IdxExpr)
  | mul (a b : IdxExpr)
  | pow (a b : IdxExpr)
  deriving DecidableEq, Repr, Inhabited

namespace IdxExpr

/-- Instantiate the parameters.  Truncated subtraction, matching `Nat`. -/
def eval (env : String → Nat) : IdxExpr → Nat
  | .lit n => n
  | .var s => env s
  | .add a b => eval env a + eval env b
  | .sub a b => eval env a - eval env b
  | .mul a b => eval env a * eval env b
  | .pow a b => eval env a ^ eval env b

/-- Parenthesise when the context binds tighter than the operator. -/
def wrapP (b : Bool) (s : String) : String := if b then "(" ++ s ++ ")" else s

/-- **PRECEDENCE-AWARE INFIX PRINTER.**  `prec` is the binding power of the CONTEXT.  Left
operands print at the operator's own level (left associativity), right operands one level tighter,
so `A - (t+1)` keeps its parentheses and `A - t + 1` does not gain any. -/
def fmt (prec : Nat) : IdxExpr → String
  | .lit n => toString n
  | .var s => s
  | .add a b => wrapP (prec > 10) (fmt 10 a ++ " + " ++ fmt 11 b)
  | .sub a b => wrapP (prec > 10) (fmt 10 a ++ " - " ++ fmt 11 b)
  | .mul a b => wrapP (prec > 20) (fmt 20 a ++ "*" ++ fmt 21 b)
  | .pow a b => wrapP (prec > 30) (fmt 31 a ++ "^" ++ fmt 30 b)

/-- Top-level rendering. -/
def pretty (e : IdxExpr) : String := fmt 0 e

end IdxExpr

/-! ## §2. The parametric QEC statement.

Each PPM statement becomes ONE logical operation plus its syndrome extraction — a BOUNDED block.
The wires are `IdxExpr`, so a statement inside a loop mentions the loop variable instead of being
duplicated once per trip. -/

/-- A symbolic logical operator: an axis and the wires it acts on. -/
structure LogicalOp where
  axis  : PKind
  wires : List IdxExpr
  deriving DecidableEq, Repr

instance : Inhabited LogicalOp := ⟨⟨PKind.z, []⟩⟩

/-- One parametric QEC statement.  Mirrors `QecStmt` (`Lower.lean`) but over symbolic wires.

Every quantum arm names the logical operation that is measured; the `d`-round syndrome extraction
is implied by the arm and made explicit by the renderer, so `useT` and `measure` cannot print
alike. -/
inductive QecStmtS where
  /-- Joint logical measurement into outcome slot `dst`: one lattice-surgery merge, `d` rounds. -/
  | meas (dst : IdxExpr) (op : LogicalOp)
  /-- Selective destruction: axis chosen by the XOR-parity of earlier outcomes. -/
  | measSel (dst : IdxExpr) (sel : List IdxExpr) (opThen opElse : LogicalOp)
  /-- `useT` — teleport through a magic patch: joint `Z̄⊗Z̄` merge, `d` rounds. -/
  | magicT (q magic : IdxExpr)
  /-- `useCCZ` — three joint merges against three magic patches. -/
  | magicCCZ (a b c : IdxExpr) (mA mB mC : IdxExpr)
  /-- Pauli-frame update: classical, ZERO physical operations. -/
  | frameUpd (op : LogicalOp)
  /-- Conditional Pauli-frame update: classical, ZERO physical operations. -/
  | condFrame (parity : List IdxExpr) (thn : LogicalOp)
  deriving DecidableEq, Repr, Inhabited

/-! ## §3. The parametric QEC program.

`forRange` carries a NAMED loop variable and SYMBOLIC bounds.  This is the constructor that makes
the printed program finite: its body is printed once. -/

/-- A parametric QEC program. -/
inductive QecProgS where
  | skip
  | stmt (s : QecStmtS)
  | seq (a b : QecProgS)
  /-- `for v in lo .. hi: body` — the body is ONE block regardless of the trip count. -/
  | forRange (v : String) (lo hi : IdxExpr) (body : QecProgS)
  deriving Inhabited

namespace QecProgS

/-- Number of syntax nodes — the size of the PRINTED program, independent of every parameter. -/
def nodes : QecProgS → Nat
  | .skip => 1
  | .stmt _ => 1
  | .seq a b => 1 + nodes a + nodes b
  | .forRange _ _ _ b => 1 + nodes b

/-- How many logical operations one trip of the body performs (frame updates are free). -/
def stmtQuantumOps : QecStmtS → Nat
  | .meas _ _ => 1
  | .measSel _ _ _ _ => 1
  | .magicT _ _ => 1
  | .magicCCZ _ _ _ _ _ _ => 3
  | .frameUpd _ => 0
  | .condFrame _ _ => 0

/-- **O(body) SURGERY COUNT.**  The number of lattice-surgery merges the program performs, with
the loop contributing `(hi − lo) ×` its body — computed WITHOUT expanding the loop, so the cost of
this function is the size of the syntax, not of the run. -/
def surgeries (env : String → Nat) : QecProgS → Nat
  | .skip => 0
  | .stmt s => stmtQuantumOps s
  | .seq a b => surgeries env a + surgeries env b
  | .forRange v lo hi b =>
      (hi.eval env - lo.eval env) * surgeries (fun s => if s = v then 0 else env s) b

/-- **O(body) ROUND COUNT.**  Every merge runs `d` rounds of syndrome extraction
(`mergeGadget_rounds`, MagicMerge.lean:80), so the program's total syndrome-extraction rounds are
`d ×` its surgeries — again without expanding anything. -/
def rounds (env : String → Nat) (d : Nat) (p : QecProgS) : Nat := d * surgeries env p

end QecProgS

end FormalRV.QEC.Parametric
