/-
  FormalRV.QParamQEC.Statements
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
import FormalRV.QParamQEC.Layout
import FormalRV.QEC.Parametric.Syntax
import FormalRV.QEC.Kernel.Syntax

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

/-- **THE RESOLUTION.**  `none` on an illegal address — never a silent `0`. -/
def flatIdx (D : QecDecl) (a : Addr) : Option Nat :=
  if addrOK D a then
    (D.find? a.family).map (fun f => famOffset D a.family + a.block * f.k + a.logical)
  else none

/-! ## §2. ★★ THE BUILDERS TARGET `QECStmt`, AND THE REASON IS THE OWNER'S REQUIREMENT.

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

⇒ `QECStmt` is the target: it is the only one where extraction and decoding are NODES rather than
implications.  Its own `decode` docstring gives the argument — *"Making it a node rather than an
implicit background service is what lets both be counted, and lets `decodeBeforeFeedforward` state
the discipline that a conditional operation may not run on undecoded syndrome."*

⚠ **AND THAT COSTS THE PAULI-FRAME ARM — deliberately, with the citation.**  `QECStmt` has no frame
node because a Pauli-frame update is classical bookkeeping costing ZERO physical operations, and
this is a RESOURCE-ONLY layer.  The tree already rules the same way: `Kernel/Compile.compileStmt`
sends both `frameUpd` and `condFrame` to `.skip`, under a docstring saying *"the two classical ones
emit no surgery, which is correct rather than a gap"*.  Frame corrections therefore belong to the
PPM layer above, where they are not free.  ★ If that reading is wrong the fix is a `QECStmt` frame
arm, not a silent re-encoding here.

★ `LFactor` carries `patch` AND `logical` separately, so the block/logical split survives into the
IR — better than the flat index `QecStmtS.LogicalOp` would have forced. -/

/-- Patches contributed by all families declared before `nm`. -/
def famPatchOffset (D : QecDecl) (nm : String) : Nat :=
  go D.families 0
where
  go : List BlockFamily → Nat → Nat
    | [], acc => acc
    | f :: rest, acc => if f.name == nm then acc else go rest (acc + f.count)

/-- **Flat PATCH index of an address** — `none` when illegal, never a silent `0`. -/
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

/-- One target of a batch, WITH PER-FACTOR AXES.

⚠ Deliberately NOT `commonAxis`-based: `File.lean`'s `targetAt` (`File.lean:934`) maps `factorAt`
per factor, so forcing a uniform axis here would make the two readers disagree about the same text
— which is the one defect this module's header forbids. -/
def targetOfFactors (D : QecDecl) (fs : List (PKind × Addr)) : Option LTarget :=
  fs.mapM (fun p => factorAt D p.1 p.2)

/-- **`mergeBatch <F> & <F>`** — ONE seam measuring SEVERAL logical Pauli products at once
(Cain–Xu 2026 App. C.1, `QEC/Kernel/Syntax.lean:255-266`).

⚠⚠ IT BUILDS THE NODE AND NOTHING MORE.  Pairwise disjointness of the targets' PHYSICAL support is
a well-formedness obligation — `QParamQEC.File`'s `obBatchDisjoint`/`obBatchIndep` (§9a) own it, and
they need the §0c declared basis, which this reader has no `StabDecl` to hold.  **So a batch that
parses HERE is not thereby a batch that is physical**, and nothing in this module makes a width-`t`
seam a verified operation.

⚠ ELABORATION NOTE: writing this as one nested `mapM` fails with *"Invalid field notation: Type of t
is not known; cannot resolve field mapM"* — hence the split into two definitions. -/
def mergeBatchAt (D : QecDecl) (tgts : List (List (PKind × Addr))) : Option QECStmt :=
  (tgts.mapM (targetOfFactors D)).map QECStmt.mergeBatch

/-- **`extract rounds=r`** — ★ SYNDROME EXTRACTION, as a node. -/
def extractStmt (r : Nat) : QECStmt := QECStmt.extract (.lit r)

/-- **`split`** — close the seam. -/
def splitStmt : QECStmt := QECStmt.split

/-- **`decode rounds=r`** — ★ submit syndrome to the decoder, as a node. -/
def decodeStmt (r : Nat) : QECStmt := QECStmt.decode (.lit r)

/-- **`syscall magic |T> xn`** — ★ DRAW `n` MAGIC STATES FROM THE FACTORY BANK.

⚠ `QECStmt.magic` and `QECCost.magic` both existed and the `.qec` GRAMMAR had no production for
them, so every generated `.qec` declared `magic: 0` while its own header recorded the injections
its source needed — `60_GE2021.qec` said 378 and wrote none.  A cost model that counts a node no
surface syntax can produce charges nothing, which is exactly what `QECStmt.magic`'s own docstring
says this node exists to prevent. -/
def magicStmt (k : MagicKind) (n : Nat) : QECStmt := QECStmt.magic k (.lit n)

/-- **`frame <P>`** — ★ A PAULI-FRAME UPDATE, as a node.

⚠⚠ THE SAME DEFECT `magicStmt` ABOVE RECORDS, ONE CONSTRUCTOR OVER.  `QECStmt.frameUpd` exists and
the `.qec` GRAMMAR had no production for it, so a frame was a node no `.qec` file could contain —
which is why the corpus carried 2978 frame statements at `.qppm`, ZERO at `.qec`, and 2291 at
`.sysprog`, the bottom layer's frames being manufactured from data its own source did not hold.
A grammar that cannot express its own IR's constructor is not a smaller language; it is a language
with a hole that something else routes around. -/
def frameStmt (D : QecDecl) (fs : List (PKind × Addr)) : Option QECStmt :=
  (targetOfFactors D fs).map QECStmt.frameUpd

/-- **`frame on parity[e, …] <P>`** — the OUTCOME-CONDITIONED frame update.
★ 803 of the corpus's 880 `when` bodies are frame-only, so this is the arm that carries most of the
adaptive structure — and every one of them erased to `.skip` before the constructor existed. -/
def condFrameStmt (D : QecDecl) (sel : List Nat) (fs : List (PKind × Addr)) : Option QECStmt :=
  (targetOfFactors D fs).map (QECStmt.condFrame (sel.map (fun n => IdxExpr.lit n)))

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

end FormalRV.QParamQEC
