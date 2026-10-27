import FormalRV.QEC.Parametric.Lower
import FormalRV.QParamQEC.IdxExpr

/-!
# Parametric, printable QEC program syntax

This module defines the QEC program form in which loops stay loops and parameters stay parameters,
so that the compiled surface-code program can be printed and read. A `LogicalOp` is an axis with a
list of symbolic wires, `QecStmtS` has one constructor per logical operation (joint measurement,
selective measurement, `useT`, `useCCZ`, and plain and conditional frame updates) over `IdxExpr`
wires, and `QecProgS` adds `skip`, sequencing and `forRange` loops with a named variable and
symbolic bounds. `QecProgS.nodes`, `stmtQuantumOps`, `surgeries` and `rounds` count the printed
size, the merges and the syndrome-extraction rounds without expanding loops. The index algebra
`IdxExpr` is defined in `FormalRV/QParamQEC/IdxExpr.lean` in the namespace `FormalRV.QEC.Parametric`
and used here unqualified; the module holds definitions only.
-/

namespace FormalRV.QEC.Parametric

open FormalRV.PPM.Prog

/-! ## §1. Symbolic index expressions — MOVED to `FormalRV/QParamQEC/IdxExpr.lean`.

The `.qec` language owns its index algebra (owner's rule: everything for that language lives in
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
