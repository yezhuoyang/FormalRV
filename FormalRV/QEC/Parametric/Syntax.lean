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

  ## ⚠ `IdxExpr` NO LONGER LIVES HERE

  It moved to `FormalRV/QParamQEC/IdxExpr.lean`.  The owner's rule is that the `.qec` language is
  defined in `QParamQEC/` and `QParamSpecQEC/`, and the index algebra is part of that language.

  This file still USES it, unqualified, via the `open` below — `QecStmtS`, `LogicalOp` and
  `QecProgS` are all indexed by it.  That import points at a LEAF module with ZERO imports, so no
  cycle is created; the argument is written out in that file's header.
-/
import FormalRV.QEC.Parametric.Lower
import FormalRV.QParamQEC.IdxExpr

namespace FormalRV.QEC.Parametric

open FormalRV.PPM.Prog

/-! ## §1. Symbolic index expressions — MOVED to `FormalRV/QParamQEC/IdxExpr.lean`.

★ The `.qec` language owns its index algebra (owner's rule: everything for that language lives in
`QParamQEC/`).  `IdxExpr` is a LEAF module with zero imports, so this file importing it creates no
cycle — see that file's header.  `IdxExpr`, `IdxArrEnv`, `eval`, `fmt` and `pretty` arrive via the
namespace `FormalRV.QEC.Parametric`, which that file still declares — only its FILE moved. -/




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
