import FormalRV.QParamQEC.Layout
import FormalRV.QEC.Parametric.Syntax
import FormalRV.QEC.Kernel.Syntax

/-!
# Builders for `.qec` statements over logical addresses

This module defines smart builders for the `.qec` statement surface: they resolve
`family[block][logical]` addresses against the `codes:` declaration to the flat virtual logical
index (`flatIdx`, `flatPatch`) and emit ordinary statements, adding no new program IR. The builders
are `mergeAt`, `mergeBatchAt`, `extractStmt`, `splitStmt`, `decodeStmt`, `magicStmt`, `frameStmt`
and `condFrameStmt`, each `Option`-valued so that an unresolvable address is an error. The surgery
cost of a built merge comes from the declaration (`mergeWt`, `mergeAncData`, `mergeAncCheck`). The
checks are in `StatementsPins.lean`.

A structured address is a view of the flat virtual logical index, which is why no new IR is
needed. Index convention: families are laid out consecutively in declaration order and each block of
a family contributes its `k` logical qubits, so

    flatIdx D (fam, b, l) = famOffset D fam + b * k_fam + l

and the flat patch index is `famPatchOffset D fam + b`. A built `LFactor` keeps the patch and the
in-block logical index apart. Both resolutions are defined only on legal addresses (`addrOK`): a
builder returns `none` on an illegal one rather than a default index, so a refused address can never
become wire 0 (the same rule as `xWtAt`, pinned by `xWtAt_out_of_range_is_none` in `LayoutPins`).
-/

namespace FormalRV.QParamQEC

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.PPM.Prog QecDecl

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

/-- **The resolution.**  `none` on an illegal address — never a silent `0`. -/
def flatIdx (D : QecDecl) (a : Addr) : Option Nat :=
  if addrOK D a then
    (D.find? a.family).map (fun f => famOffset D a.family + a.block * f.k + a.logical)
  else none

/-! ## §2. The builders target `QECStmt`.

A `.qec` program states its merges, syndrome extractions, splits and decodes explicitly, so the
builders target `QECStmt`, where each of these is a node of its own (`mergeOp`, `extract`, `split`,
`decode`). In `QecStmtS`, a measurement is one node (`meas`) that implies the extraction, the split
and the decoding.

Because `decode` is a node, decoding is counted, and `Decode.ffSafe` can state that a conditional
operation does not run on an undecoded syndrome.

A Pauli-frame update is classical bookkeeping. It has nodes in `QECStmt` (`frameUpd`, `condFrame`)
and emits no surgery: `Kernel/Compile.compileStmt` sends the two frame statements of `QecStmtS` to
`.skip`.

`LFactor` carries `patch` and `logical` separately, so the address of a logical qubit inside its
block is kept. -/

/-- Patches contributed by all families declared before `nm`. -/
def famPatchOffset (D : QecDecl) (nm : String) : Nat :=
  go D.families 0
where
  go : List BlockFamily → Nat → Nat
    | [], acc => acc
    | f :: rest, acc => if f.name == nm then acc else go rest (acc + f.count)

/-- **Flat patch index of an address** — `none` when illegal, never a silent `0`. -/
def flatPatch (D : QecDecl) (a : Addr) : Option Nat :=
  if addrOK D a then some (famPatchOffset D a.family + a.block) else none

/-- One addressed logical qubit as an `LFactor` — patch and in-block logical index kept apart. -/
def factorAt (D : QecDecl) (axis : PKind) (a : Addr) : Option LFactor :=
  (flatPatch D a).map (fun p => ⟨.lit p, .lit a.logical, axis⟩)

/-- The joint target of a merge: one axis over several addressed logical qubits. -/
def targetAt (D : QecDecl) (axis : PKind) (as : List Addr) : Option LTarget :=
  as.mapM (factorAt D axis)

/-- **`merge P[..]`** — open a seam measuring the joint logical Pauli product. -/
def mergeAt (D : QecDecl) (axis : PKind) (as : List Addr) : Option QECStmt :=
  (targetAt D axis as).map QECStmt.mergeOp

/-- One target of a batch, with per-factor axes.

The axis is read per factor, as `targetAt` of `FormalRV/QParamQEC/File/Addresses.lean` does, so that
the two readers agree on the same text. -/
def targetOfFactors (D : QecDecl) (fs : List (PKind × Addr)) : Option LTarget :=
  fs.mapM (fun p => factorAt D p.1 p.2)

/-- **`mergeBatch <F> & <F>`** — one seam measuring several logical Pauli products at once
(Cain–Xu 2026 App. C.1, `QECStmt` in `FormalRV/QEC/Kernel/Syntax.lean`).

It builds the node and nothing more.  Pairwise disjointness of the targets' physical support is
a well-formedness obligation — `QParamQEC.File`'s `obBatchDisjoint`/`obBatchIndep` (§9a) own it, and
they need the §0c declared basis, which this reader has no `StabDecl` to hold.  **So a batch that
parses here is not thereby a batch that is physical**, and nothing in this module makes a width-`t`
seam a verified operation.

Elaboration note: writing this as one nested `mapM` fails with *"Invalid field notation: Type of t
is not known; cannot resolve field mapM"* — hence the split into two definitions. -/
def mergeBatchAt (D : QecDecl) (tgts : List (List (PKind × Addr))) : Option QECStmt :=
  (tgts.mapM (targetOfFactors D)).map QECStmt.mergeBatch

/-- **`extract rounds=r`** — syndrome extraction, as a node. -/
def extractStmt (r : Nat) : QECStmt := QECStmt.extract (.lit r)

/-- **`split`** — close the seam. -/
def splitStmt : QECStmt := QECStmt.split

/-- **`decode rounds=r`** — submit syndrome to the decoder, as a node. -/
def decodeStmt (r : Nat) : QECStmt := QECStmt.decode (.lit r)

/-- **`syscall magic |T> xn`** — draw `n` magic states from the factory bank.

The statement is a `QECStmt.magic` node, which the `magic` column of the cost counts. -/
def magicStmt (k : MagicKind) (n : Nat) : QECStmt := QECStmt.magic k (.lit n)

/-- **`frame <P>`** — A Pauli-frame update, as a node.

`none` if the factors do not form a target. -/
def frameStmt (D : QecDecl) (fs : List (PKind × Addr)) : Option QECStmt :=
  (targetOfFactors D fs).map QECStmt.frameUpd

/-- **`frame on parity[e, …] <P>`** — the outcome-conditioned frame update.
803 of the corpus's 880 `when` bodies are frame-only, so this is the arm that carries most of the
adaptive structure — and every one of them erased to `.skip` before the constructor existed. -/
def condFrameStmt (D : QecDecl) (sel : List Nat) (fs : List (PKind × Addr)) : Option QECStmt :=
  (targetOfFactors D fs).map (QECStmt.condFrame (sel.map (fun n => IdxExpr.lit n)))

/-! ## §3. The surgery cost of a built statement, from the declaration.

These are the quantities the `resource` line reads.  They are `Option`-valued for the same
reason the builders are: an unresolvable address has no cost, it is an error. -/

/-- Weight of the operator a `merge` measures = Σ of its addressed logical weights.
This is the quantity surgery ancillas scale with, and
`ResourceModelPins.lp39_surgery_cost_is_logical_index_dependent` is why it must be summed over the
addresses rather than read off the code. -/
def mergeWt (D : QecDecl) (as : List Addr) : Option Nat :=
  (as.mapM (xWtAt D)).map (fun ws => ws.foldl (· + ·) 0)

/-- Ancilla data qubits the chain construction needs for that merge (`w − 1`).
A bound for one construction — see `ResourceModel.chainAncData`. -/
def mergeAncData (D : QecDecl) (as : List Addr) : Option Nat :=
  (mergeWt D as).map chainAncData

/-- Ancilla check qubits for that merge (`w`).  An ancilla system has both kinds. -/
def mergeAncCheck (D : QecDecl) (as : List Addr) : Option Nat :=
  (mergeWt D as).map chainAncCheck

end FormalRV.QParamQEC
