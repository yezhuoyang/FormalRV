/-
  FormalRV.QEC.Surface.Statements
  ───────────────────────────────
  **THE `.qec` STATEMENT SURFACE — `merge` / `extract` / `frameUpd` OVER LOGICAL ADDRESSES.**

  Definitions only (house rule: spec ⟂ proof); pins in `StatementsPins.lean`.

  ## ★ NO NEW PROGRAM IR, AND NONE WAS NEEDED

  I had this down as blocked on "extend `QecProgS` or add a sixteenth QEC IR".  Both were wrong.
  `BlockAddressing.BlockLayout` already carries *"the USER-SUPPLIED map from virtual logical index
  `i` to `map[i] : LogicalAddr`"* — so a structured address `family[block][logical]` is a VIEW of
  the flat virtual index `QecStmtS` already uses.

  ⇒ This module is **smart builders**: they take `Addr`s, resolve them against the `codes:`
  declaration, and emit ordinary `QecStmtS` values.  `check_one_syntax_per_layer` stays at
  QEC = 15.  Nothing downstream of `QecStmtS` — `compileK`, `schedStmt`, the CainXu headline
  theorems and their published magic-state figures — is touched.

  ## The flat index convention

  Families are laid out consecutively; each block of a family contributes its `k` logical qubits:

      flatIdx (fam, b, l) = famOffset(fam) + b * k_fam + l

  ⚠ It is TOTAL only on legal addresses.  Every builder is `Option`-valued and returns `none` on an
  illegal one, because the alternative — a silent flat index — is the `.getD 0` vacuity
  `LayoutPins.xWtAt_out_of_range_is_none` exists to block.  A refused address must not become
  wire 0.
-/
import FormalRV.QEC.Surface.Layout
import FormalRV.QEC.Parametric.Syntax

namespace FormalRV.QEC.Surface

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.PPM.Prog QecDecl

/-! ## §1. Resolving an address to the flat virtual logical index. -/

/-- Logical qubits contributed by one family. -/
def famLogical (f : BlockFamily) : Nat := f.count * f.k

/-- Offset of a family in the flat index space — the sum of all families declared before it. -/
def famOffset (D : QecDecl) (nm : String) : Nat :=
  go D.families 0
where
  go : List BlockFamily → Nat → Nat
    | [], acc => acc
    | f :: rest, acc => if f.name == nm then acc else go rest (acc + famLogical f)

/-- **THE RESOLUTION.**  `none` on an illegal address — never a silent `0`. -/
def flatIdx (D : QecDecl) (a : Addr) : Option Nat :=
  if addrOK D a then
    (D.find? a.family).map (fun f => famOffset D a.family + a.block * f.k + a.logical)
  else none

/-! ## §2. The builders — they emit ordinary `QecStmtS`. -/

/-- A logical operator over addresses: one axis, a list of addressed logical qubits. -/
def opAt (D : QecDecl) (axis : PKind) (as : List Addr) : Option LogicalOp :=
  (as.mapM (flatIdx D)).map (fun ws => ⟨axis, ws.map IdxExpr.lit⟩)

/-- **`merge P[..] -> c[dst]`** — a joint logical measurement, i.e. one lattice-surgery merge. -/
def mergeAt (D : QecDecl) (axis : PKind) (as : List Addr) (dst : Nat) : Option QecStmtS :=
  (opAt D axis as).map (fun op => QecStmtS.meas (.lit dst) op)

/-- **`frameUpd P[..]`** — classical Pauli-frame update, zero physical operations. -/
def frameUpdAt (D : QecDecl) (axis : PKind) (as : List Addr) : Option QecStmtS :=
  (opAt D axis as).map QecStmtS.frameUpd

/-- **`when c[..]: frameUpd P[..]`** — conditional frame update. -/
def condFrameAt (D : QecDecl) (par : List Nat) (axis : PKind) (as : List Addr) :
    Option QecStmtS :=
  (opAt D axis as).map (QecStmtS.condFrame (par.map IdxExpr.lit))

/-! ## §3. The surgery cost of a built statement, from the declaration.

⚠ These are the quantities the `resource` line reads.  They are `Option`-valued for the same
reason the builders are: an unresolvable address has no cost, it is an ERROR. -/

/-- Weight of the operator a `merge` measures = Σ of its addressed logical weights.
★ This is the quantity surgery ancillas scale with, and
`ResourceModelPins.lp39_surgery_cost_is_logical_index_dependent` is why it must be summed over the
ADDRESSES rather than read off the code. -/
def mergeWt (D : QecDecl) (as : List Addr) : Option Nat :=
  (as.mapM (xWtAt D)).map (fun ws => ws.foldl (· + ·) 0)

/-- Ancilla DATA qubits the chain construction needs for that merge (`w − 1`).
⚠ A BOUND FOR ONE CONSTRUCTION — see `ResourceModel.chainAncData`. -/
def mergeAncData (D : QecDecl) (as : List Addr) : Option Nat :=
  (mergeWt D as).map chainAncData

/-- Ancilla CHECK qubits for that merge (`w`).  An ancilla system has both kinds. -/
def mergeAncCheck (D : QecDecl) (as : List Addr) : Option Nat :=
  (mergeWt D as).map chainAncCheck

end FormalRV.QEC.Surface
