/-
  FormalRV.QEC.Surface.Layout
  ───────────────────────────
  **THE `codes:` DECLARATION OF A `.qec` FILE, AND THE ADDRESSING IT LICENSES.**

  Definitions only (house rule: spec ⟂ proof); pins in `LayoutPins.lean`.
  Design: `QEC_SURFACE_DESIGN.md` §2.

  ## What this is, and what it deliberately is NOT

  A `.qec` file opens by declaring **every code block the program uses**, statically:

      codes:
        Luck : 10000 x rotatedSurface(27)     -- k = 1  each
        M    :     1 x lp39                   -- k = 7  logical qubits in ONE block

  and thereafter addresses logical qubits as `Luck[3][0]` — **family, block, logical index**, with
  the logical index written even at `k = 1`.

  ⚠ **NO PROGRAM IR IS DECLARED HERE.**  One syntax per layer: `scripts/check_one_syntax_per_layer.py`
  already records 15 program IRs under `QEC/`, and this module adds none.  It is the *context* a
  program is read against — the statement language is a separate question, still open.

  ## Why the family/block/logical split, and not a flat wire index

  `BlockAddressing.lean:63` already has `LogicalAddr {block, idx}` — *"a block-local logical
  address"* — and `CodeBlock` carries `k` with *"USER-DECLARED logical operators giving each
  in-block logical qubit a unique index 0 .. k−1"*.  This module adds only the **family** layer
  (`N x code`), which is what makes 10 000 identical patches declarable in one line.

  ★ **The logical index is load-bearing, not decoration.**  `ResourceModelPins`'
  `lp39_surgery_cost_is_logical_index_dependent` proves that inside ONE `lp39` block at ONE
  distance, logical qubits 1 and 6 have X-weights 4 and 10 — a 3× spread in surgery ancillas.
  A surface that let you write `M[0]` and omit the logical index could not express the difference,
  and `LPSurgeryCostModel.T5e_lp39_identical_footprints` proves the shipped cost model does exactly
  that and reports one number for both.

  ## The resource this declaration alone determines

  ⚠ Everything here is **idle** cost — what the declared blocks cost while doing nothing but
  holding state.  It is not a lower bound to be ignored: with 10 000 blocks and two in surgery,
  idle syndrome extraction outweighs the active work by ~5 000×, which is why **program duration
  is a QEC-layer quantity** (`idleCxOver`).
-/
import FormalRV.QEC.Surface.ResourceModel
import FormalRV.QEC.BlockAddressing

namespace FormalRV.QEC.Surface

open FormalRV.QEC

/-! ## §1. The declaration. -/

/-- One `name : count x code` line of a `codes:` block. -/
structure BlockFamily where
  name  : String
  count : Nat
  code  : CSSCode
  /-- Logical qubits per block — `k`.  Kept explicit rather than derived: computing `k` needs the
  code's rank, and a declaration a human wrote should be CHECKED against the code, not silently
  replaced by it.  `LayoutPins` is where that check lives. -/
  k     : Nat

/-- A `.qec` file's whole `codes:` block. -/
structure QecDecl where
  families : List BlockFamily

namespace QecDecl

/-- Look a family up by name. -/
def find? (D : QecDecl) (nm : String) : Option BlockFamily :=
  D.families.find? (fun f => f.name == nm)

/-! ## §2. Addressing — `family[block][logical]`, and when it is legal. -/

/-- A resolved address.  `family` is the declared name; `block < count`; `logical < k`. -/
structure Addr where
  family  : String
  block   : Nat
  logical : Nat
  deriving DecidableEq, Repr

/-- **THE ADDRESS IS IN RANGE.**  Mirrors `BlockLayout.wfAddr` (`idx < b.k`) and adds the family
and block-count clauses the family layer introduces.  ⚠ An out-of-range address must be a PARSE
error: `ResourceModel.xLogicalWt` returns `0` past the end of the basis, and a silent `0` weight
would make a surgery look free. -/
def addrOK (D : QecDecl) (a : Addr) : Bool :=
  match D.find? a.family with
  | some f => a.block < f.count && a.logical < f.k
  | none   => false

/-- The code a legal address lives in. -/
def codeOf (D : QecDecl) (a : Addr) : Option CSSCode :=
  (D.find? a.family).map BlockFamily.code

/-- **Weight of the X-logical this address names** — the quantity a surgery's ancilla count is a
function of (`QEC_SURFACE_DESIGN.md` §4.3).  `none` when the address is illegal, so a bad address
cannot silently price as `0`. -/
def xWtAt (D : QecDecl) (a : Addr) : Option Nat :=
  if addrOK D a then (codeOf D a).map (fun c => xLogicalWt c a.logical) else none

/-! ## §3. The idle resource the declaration alone determines. -/

/-- Physical qubits held by one family = `count × (data + syndrome ancillas)`. -/
def familyPhys (f : BlockFamily) : Nat := f.count * patchPhys f.code

/-- **Total physical qubits the declaration commits to**, before any program runs. -/
def totalPhys (D : QecDecl) : Nat :=
  (D.families.map familyPhys).sum

/-- Total logical qubits available — `Σ count × k`.  (`BlockLayout.totalLogical`'s family-level
analogue: *"e.g. 2 × LP[144,12,12] ⇒ 24"*.) -/
def totalLogical (D : QecDecl) : Nat :=
  (D.families.map (fun f => f.count * f.k)).sum

/-- CNOTs one family spends per extraction round, idle. -/
def familyCxPerRound (f : BlockFamily) : Nat := f.count * stabCx f.code

/-- **⚠ IDLE SYNDROME EXTRACTION OVER `T` ROUNDS.**  Every declared block extracts every round
whether or not it is in surgery.  This term is `blocks × rounds × Σweights`, and at scale it
dominates: it is the reason duration belongs to this layer. -/
def idleCxOver (D : QecDecl) (T : Nat) : Nat :=
  T * (D.families.map familyCxPerRound).sum

end QecDecl

end FormalRV.QEC.Surface
