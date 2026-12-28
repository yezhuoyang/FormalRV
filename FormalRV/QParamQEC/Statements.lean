import FormalRV.QParamQEC.Layout
import FormalRV.QEC.Parametric.Syntax
import FormalRV.QEC.Kernel.Syntax

/-!
# Builders for `.qec` statements over logical addresses

This module defines smart builders for the `.qec` statement surface: they resolve
`family[block][logical]` addresses against the `codes:` declaration to the flat virtual logical index
(`flatIdx`, `flatPatch`) and emit ordinary statements, adding no new program IR. The builders are
`mergeAt`, `mergeBatchAt`, `extractStmt`, `splitStmt`, `decodeStmt`, `magicStmt`, `frameStmt` and
`condFrameStmt`, each `Option`-valued so that an unresolvable address is an error. The surgery cost of a
built merge comes from the declaration (`mergeWt`, `mergeAncData`, `mergeAncCheck`). The checks are in
`StatementsPins.lean`.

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

/-! ## §2. The builders target `QECStmt`, and the reason is the owner's requirement.

*"Lattice Surgery / Physical qubits / Syndrome Extractions / Ancilla qubits must be explicit."*

Measured: **neither QEC IR alone can express that.**

| | `QecStmtS` (6) | `QECStmt` (11) |
|---|---|---|
| merge | `meas` | `mergeOp` |
| **syndrome extraction** | ❌ *implied by the arm* | ✅ `extract (rounds)` |
| **seam close** | ❌ | ✅ `split` |
| **decoding** | ❌ | ✅ `decode (rounds)` |
| magic draw | `magicT`/`magicCCZ` | ✅ `magic (kind) (count)` |
| Pauli frame | ✅ `frameUpd`/`condFrame` | ❌ none |

⇒ `QECStmt` is the target: it is the only one where extraction and decoding are nodes rather than
implications.  Its own `decode` docstring gives the argument — *"Making it a node rather than an
implicit background service is what lets both be counted, and lets `decodeBeforeFeedforward` state
the discipline that a conditional operation may not run on undecoded syndrome."*

**And that costs the Pauli-frame arm — deliberately, with the citation.**  `QECStmt` has no frame
node because a Pauli-frame update is classical bookkeeping costing zero physical operations, and
this is a resource-only layer.  The tree already rules the same way: `Kernel/Compile.compileStmt`
sends both `frameUpd` and `condFrame` to `.skip`, under a docstring saying *"the two classical ones
emit no surgery, which is correct rather than a gap"*.  Frame corrections therefore belong to the
PPM layer above, where they are not free.  If that reading is wrong the fix is a `QECStmt` frame
arm, not a silent re-encoding here.

`LFactor` carries `patch` and `logical` separately, so the block/logical split survives into the
IR — better than the flat index `QecStmtS.LogicalOp` would have forced. -/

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

Deliberately not `commonAxis`-based: `File.lean`'s `targetAt` (`FormalRV/QParamQEC/File/Addresses.lean`) maps `factorAt`
per factor, so forcing a uniform axis here would make the two readers disagree about the same text
— which is a defect in itself. -/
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

`QECStmt.magic` and `QECCost.magic` both existed and the `.qec` grammar had no production for
them, so every generated `.qec` declared `magic: 0` while its own header recorded the injections
its source needed — `GE2021.qec` said 378 and wrote none.  A cost model that counts a node no
surface syntax can produce charges nothing, which is exactly what `QECStmt.magic`'s own docstring
says this node exists to prevent. -/
def magicStmt (k : MagicKind) (n : Nat) : QECStmt := QECStmt.magic k (.lit n)

/-- **`frame <P>`** — A Pauli-frame update, as a node.

The same defect `magicStmt` above records, one constructor over.  `QECStmt.frameUpd` exists and
the `.qec` grammar had no production for it, so a frame was a node no `.qec` file could contain —
which is why the corpus carried 2978 frame statements at `.qppm`, zero at `.qec`, and 2291 at
`.sysprog`, the bottom layer's frames being manufactured from data its own source did not hold.
A grammar that cannot express its own IR's constructor is not a smaller language; it is a language
with a hole that something else routes around. -/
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
