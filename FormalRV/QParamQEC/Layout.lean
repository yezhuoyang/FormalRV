import FormalRV.QParamQEC.ResourceModel
import FormalRV.QEC.BlockAddressing

/-!
# The `codes:` declaration of a `.qec` file and its addressing

This module defines the `codes:` declaration that opens a `.qec` file, listing every code block
family the program uses (`BlockFamily`, `QecDecl`), and the addresses `family[block][logical]` it
licenses (`Addr`, `addrOK`). It also defines the idle resources the declaration alone determines:
physical and logical qubit totals (`totalPhys`, `totalLogical`) and the CNOTs per round
(`familyCxPerRound`, `idleCxOver`), with `xWtAt` returning `none` for an address outside the
declaration. The checks are in `LayoutPins.lean`.

The design is `docs/design/QEC_SURFACE_DESIGN.md` §2.

## Syntax and addressing

    codes:
      Luck : 10000 x rotatedSurface(27)     -- k = 1 each
      M    :     1 x lp39                   -- k = 7 logical qubits in one block

Logical qubits are then addressed as `Luck[3][0]`: family, block, logical index, with the logical
index written even at `k = 1`. `QEC/BlockAddressing.lean` already has the block-local
`LogicalAddr {block, idx}`; this module adds only the family layer (`N x code`), which makes many
identical patches declarable in one line. The logical index matters for cost: inside one `lp39`
block at one distance, logical qubits 1 and 6 have X-weights 4 and 10
(`lp39_surgery_cost_is_logical_index_dependent`), a difference a block-only address could not
express (`LPSurgeryCostModel.T5e_lp39_identical_footprints` shows the code-level surgery cost model
reports one footprint for all of them).

## Scope

No program IR is declared here; the declaration is the context a program is read against. All costs
here are idle costs, what the declared blocks cost while only holding state. They are not
negligible: with thousands of blocks and two in surgery, idle syndrome extraction outweighs the
active work by orders of magnitude, which is why program duration is a QEC-layer quantity
(`idleCxOver`).
-/

namespace FormalRV.QParamQEC

open FormalRV.QEC

/-! ## §1. The declaration. -/

/-- One `name : count x code` line of a `codes:` block. -/
structure BlockFamily where
  name  : String
  count : Nat
  code  : CSSCode
  /-- Logical qubits per block — `k`.  Kept explicit rather than derived: computing `k` needs the
  code's rank, and a declaration a human wrote should be checked against the code, not silently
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

/-- **The address is in range.**  Mirrors `BlockLayout.wfAddr` (`idx < b.k`) and adds the family
and block-count clauses the family layer introduces.  An out-of-range address must be a parse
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

/-- **Idle syndrome extraction over `T` rounds.**  Every declared block extracts every round
whether or not it is in surgery.  This term is `blocks × rounds × Σweights`, and at scale it
dominates: it is the reason duration belongs to this layer. -/
def idleCxOver (D : QecDecl) (T : Nat) : Nat :=
  T * (D.families.map familyCxPerRound).sum

end QecDecl

end FormalRV.QParamQEC
