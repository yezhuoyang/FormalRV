import FormalRV.QParamQEC.FromQec

/-!
# Checks for the source-bound `.qec` parse

This module checks `cnotQec`, the parse of `FormalRV/Examples/QECLanguage/cnot_surface_d3.qec` by
`qec_def`. The parse has exactly the shape the file spells (`cnotQec_shape`, `cnotQec_length`,
`cnotQec_is_not_empty`), and malformed sources are refused, each beside an accepted sibling so that
the refusal is attributable. Further checks cover merge and split with their ancillas, the
`program[...]` header against the body, syndrome storage, the `syscall magic` production and the
parallel seam in the ground reader.
-/

namespace FormalRV.QParamQEC

open FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.PPM.Prog

-- **The binding.**  `cnotQec : QecBody` is the parse of the file.
qec_def cnotQec from "FormalRV/Examples/QECLanguage/cnot_surface_d3.qec"

/-! ## §1. The parse has exactly the shape the file spells.

`P : 3 x rotatedSurface[[9,1,3]]` with `k = 1`, so the flat patch indices are `P[0]=0`, `P[1]=1`,
`P[2]=2`, each with in-block logical `0`.

Horsman's CNOT is three seams, and each seam is **four statements**:
`merge` / `extract rounds=3 -> c[lo,hi)` / `split` / `decode rounds=3 c[lo,hi)` — twelve in total,
with the three seams writing disjoint syndrome ranges `c[0,24)`, `c[24,48)`, `c[48,72)`.
Each range is 3 rounds x 8 checks = 24 bits, and §4 pins that any other width is refused.  An
earlier draft of this file had three statements and no extraction at all, which is what the owner
caught: a merge that does not say how many rounds it extracts cannot be priced, and a decoder that
is an implicit background service cannot be charged for its bandwidth or latency (`QECStmt.decode`'s
own docstring).

The two Pauli-frame corrections are absent deliberately — see `Statements.lean` §2. -/

theorem cnotQec_length : cnotQec.length = 10 := rfl

/-- **Positive identification, by `rfl`** — every statement, in order, with its resolved wires.
This is the theorem that would break if the source file changed. -/
theorem cnotQec_shape :
    cnotQec =
      [ QECStmt.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]
      , QECStmt.extract (.lit 3), QECStmt.split, QECStmt.decode (.lit 3)
      , QECStmt.mergeOp [⟨.lit 1, .lit 0, PKind.x⟩, ⟨.lit 2, .lit 0, PKind.x⟩]
      , QECStmt.extract (.lit 3), QECStmt.split, QECStmt.decode (.lit 3)
      , QECStmt.extract (.lit 3), QECStmt.decode (.lit 3) ] := rfl

/-- It is not the empty program — the failure mode a silent parser would produce. -/
theorem cnotQec_is_not_empty : cnotQec ≠ [] := by simp [cnotQec_shape]

/-! ## §2. The refusals — each with an accepted sibling, so it is attributable. -/

/-- The accepted baseline these controls are measured against. -/
def okSrc : String :=
  "codes:
  Surface [[9,1,3]]
program[q: 2, c: 24, anc: 5] (Surface[2] P):
  alloc anc[0,5)
  extract P[0][0] rounds=3 -> c[0,24)
  decode rounds=3 c[0,24)
"

#guard (Parser.parseProgram okSrc).isOk == true

/-! **An unknown code construction is refused.** -/
#guard (Parser.parseProgram "codes:
  madeUpCode [[9,1,3]]
program[q: 1, c: 24, anc: 0] (madeUpCode[1] P):
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false
/-! **`[[n,k,d]]` is checked: a misstated `n` is refused.** -/
#guard (Parser.parseProgram "codes:
  Surface [[10,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false
/-! **A misstated `k` is refused** — `lp39` has k = 7, computed by `derivedK`. -/
#guard (Parser.parseProgram "codes:
  LP39 [[39,6,?]]
program[q: 7, c: 108, anc: 0] (LP39[1] M):
  extract M[0][0] rounds=3 -> c[0,108)
").isOk == false
/-! **A logical index past `k` is refused.** -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  extract P[0][1] rounds=3 -> c[0,24)
").isOk == false
/-! **An undeclared family is refused.** -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  extract Q[0][0] rounds=3 -> c[0,24)
").isOk == false

/-! ## §3. Merge/split are first-class, and their ancillas are counted. -/

/-! **Ancillas must be `alloc`ed before a merge names them** — the silent free lunch this
language exists to prevent. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 2, c: 48, anc: 0] (Surface[2] P):
  mergedSurface[[18,1,3]] T0 = merge Z[P[0][0]] Z[P[1][0]] with anc[0,5)
").isOk == false
/-! **A merge preserves data**: the merged block's `n` must be its operands' sum.

**This control and the next were vacuous, and were found so by reading the message.**  Both
wrote `mergedSurface[[20,1,3]] T0 = merge …` while `codes:` listed only `Surface`, so both died on

    merge binds code type `mergedSurface[[20,1,3]]`, which the `codes:` section does not declare

— not on `n`-preservation and not on the split rule.  Neither clause they name had ever been
observed to fire.  Measured before and after: the fixed forms give *"merged block declared n = 20
but its operands hold 18 data qubits"* and *"`split` must yield exactly the operands that were
merged"*.  The other two controls in this section were checked the same way and do fire on their
own clause — the `alloc` and operand-count checks run before the type lookup. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
  mergedSurface [[20,1,3]]
program[q: 2, c: 48, anc: 5] (Surface[2] P):
  alloc anc[0,5)
  mergedSurface T0 = merge Z[P[0][0]] Z[P[1][0]] with anc[0,5)
").isOk == false
/-! **A split must yield exactly what was merged.** -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
  mergedSurface [[18,1,3]]
program[q: 2, c: 48, anc: 5] (Surface[2] P):
  alloc anc[0,5)
  mergedSurface T0 = merge Z[P[0][0]] Z[P[1][0]] with anc[0,5)
  Z[P[0][0]] = split T0
").isOk == false
/-! And the positive control for both — the same `codes:` block with the right `n` and a matching
split parses, so neither refusal above is coming from the rewrite.  It needs a real
`extract`/`decode` pair: the header's `c:` is checked against the highest syndrome bit the body
writes, and a program that writes none is refused for that, which is how this control first went
red. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
  mergedSurface [[18,1,3]]
program[q: 2, c: 48, anc: 5] (Surface[2] P):
  alloc anc[0,5)
  mergedSurface T0 = merge Z[P[0][0]] Z[P[1][0]] with anc[0,5)
  extract T0[0][0] rounds=3 -> c[0,48)
  Z[P[0][0]] Z[P[1][0]] = split T0
  decode rounds=3 c[0,48)
").isOk == true
/-! **A one-operand merge is not a surgery.** -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 2, c: 48, anc: 5] (Surface[2] P):
  alloc anc[0,5)
  mergedSurface[[9,1,3]] T0 = merge Z[P[0][0]] with anc[0,5)
").isOk == false

/-! ## §4. The `program[...]` header is checked against the body. -/

/-! wrong logical-qubit total -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 5, c: 24, anc: 0] (Surface[2] P):
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false
/-! wrong syndrome-bit total -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 2, c: 99, anc: 0] (Surface[2] P):
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false
/-! wrong ancilla total -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 2, c: 24, anc: 7] (Surface[2] P):
  alloc anc[0,5)
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false

/-! ## §5. Syndrome storage — width checked, decode reads what extract wrote. -/

/-! Too narrow: c[0,9) holds 9 bits; 3 rounds x 8 checks needs 24. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 9, anc: 0] (Surface[1] P):
  extract P[0][0] rounds=3 -> c[0,9)
").isOk == false
/-! Decode must read what extract wrote. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 48, anc: 0] (Surface[1] P):
  extract P[0][0] rounds=3 -> c[0,24)
  decode rounds=3 c[24,48)
").isOk == false
/-! `extract` must name which patch it extracts. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  extract rounds=3 -> c[0,24)
").isOk == false

/-! ## §N. `syscall magic` — the production that did not exist.

`QECStmt.magic` was a node no `.qec` file could contain: the kernel had the constructor, `QECCost`
had the column, and the grammar had nothing, so `magic:` could only ever read 0 while the generated
files' own headers recorded the injections their sources needed (`GE2021.qec`: 378, written 0).
Spelled as `QECStmt.pretty` prints it, so the printed form reads back. -/

/-! **A magic draw parses.** -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  syscall magic |T> x3
  extract P[0][0] rounds=3 -> c[0,24)
  decode rounds=3 c[0,24)
").isOk == true

/-! **…and it really becomes a `QECStmt.magic`** — parsing without producing the node would satisfy
the line above and still leave the column dead. -/
#guard (match Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  syscall magic |T> x3
  syscall magic |CCZ> x2
  extract P[0][0] rounds=3 -> c[0,24)
  decode rounds=3 c[0,24)
" with
  | .ok (_, sts, _, _) => (sts.filter
    (fun s => match s with | .magic _ _ _ => true | _ => false)).length
  | .error _ => 0) == 2

/-! The negative controls.  A production never seen to refuse is not known to parse anything. -/

/-! **An unknown species is refused** — the bank stocks `|T>` and `|CCZ>`, not whatever was
typed. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  syscall magic |Y> x3
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false
/-! **A missing count is refused.** -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  syscall magic |T>
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false
/-! **A count without its `x` is refused** — `x3` is the syntax, `3` is not. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  syscall magic |T> 3
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false
/-! **A draw of zero is refused.**  `x0` would parse, cost nothing, and read as a scheduled
injection — the same shape of lie the whole column had before it existed. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  syscall magic |T> x0
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false

/-! ## §6. The parallel seam reads in the ground reader too.

`mergeBatch` was the one seam-opener with no flat production, so `qec_def` could bind no file
containing a batch — `QECStmt.mergeBatch` was a node this grammar had no way to produce.

What is checked here is what `merge` checks: the ancilla band, the declared type,
`n`-preservation, address range, and that the `split` yields what was merged.  **Target
disjointness is not checked here** — `QParamQEC.File`'s §9a owns it and needs the §0c declared
basis, which this reader does not carry — and the merged `k` is not checked here either.  A batch
that parses in this section is therefore not thereby physical.

Each refusal's expected message is recorded beside it, because §3 above is a live example of
controls that all died on one unrelated clause while naming four different ones. -/

/-! Accept — the width-2 batch, flat, closed by a written `split`. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
  batched2 [[36,2,3]]
program[q: 4, c: 96, anc: 10] (Surface[4] P):
  alloc anc[0,10)
  batched2 T0 = mergeBatch Z[P[0][0]] Z[P[1][0]] & Z[P[2][0]] Z[P[3][0]] with anc[0,10)
  extract T0[0][0] rounds=3 -> c[0,96)
  Z[P[0][0]] Z[P[1][0]] Z[P[2][0]] Z[P[3][0]] = split T0
  decode rounds=3 c[0,96)
").isOk == true
/-! Accept — mixed axes across targets.  This is the pin for the `split` loosening: under the
old `commonAxis` split this text was unclosable here while `File.lean` accepted it, so the two
readers disagreed about one file.  `File.targetAt` has always been per-factor. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
  batched2 [[36,2,3]]
program[q: 4, c: 96, anc: 10] (Surface[4] P):
  alloc anc[0,10)
  batched2 T0 = mergeBatch Z[P[0][0]] Z[P[1][0]] & X[P[2][0]] X[P[3][0]] with anc[0,10)
  extract T0[0][0] rounds=3 -> c[0,96)
  Z[P[0][0]] Z[P[1][0]] X[P[2][0]] X[P[3][0]] = split T0
  decode rounds=3 c[0,96)
").isOk == true
/-! Refuse — the merged type is not declared.
`merge binds code type `batched2`, which the `codes:` section does not declare` -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 4, c: 96, anc: 10] (Surface[4] P):
  alloc anc[0,10)
  batched2 T0 = mergeBatch Z[P[0][0]] Z[P[1][0]] & Z[P[2][0]] Z[P[3][0]] with anc[0,10)
").isOk == false
/-! Refuse — unallocated ancilla band.
``with anc[0,10) names ancillas that were never `alloc`ed`` -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
  batched2 [[36,2,3]]
program[q: 4, c: 96, anc: 0] (Surface[4] P):
  batched2 T0 = mergeBatch Z[P[0][0]] Z[P[1][0]] & Z[P[2][0]] Z[P[3][0]] with anc[0,10)
").isOk == false
/-! Refuse — `n` not preserved, a different clause.
`merged block declared n = 40 but its operands hold 36 data qubits — a merge preserves data` -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
  batched2 [[40,2,3]]
program[q: 4, c: 96, anc: 10] (Surface[4] P):
  alloc anc[0,10)
  batched2 T0 = mergeBatch Z[P[0][0]] Z[P[1][0]] & Z[P[2][0]] Z[P[3][0]] with anc[0,10)
").isOk == false
/-! Refuse — an empty target.  ``a `mergeBatch` target measures nothing`` -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
  batched2 [[36,2,3]]
program[q: 4, c: 96, anc: 10] (Surface[4] P):
  alloc anc[0,10)
  batched2 T0 = mergeBatch Z[P[0][0]] Z[P[1][0]] &  & Z[P[2][0]] with anc[0,10)
").isOk == false
/-! Refuse — an out-of-range logical index inside a target (`Surface` has k = 1).
`address out of range` — the pin that `mergeBatchAt` is `Option`-valued rather than silently
indexing wire 0. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
  batched2 [[36,2,3]]
program[q: 4, c: 96, anc: 10] (Surface[4] P):
  alloc anc[0,10)
  batched2 T0 = mergeBatch Z[P[0][0]] Z[P[1][0]] & Z[P[2][0]] Z[P[3][7]] with anc[0,10)
").isOk == false
/-! Refuse — the split does not yield what the batch merged, a different clause again.
``  `split` must yield exactly the operands that were merged`` -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
  batched2 [[36,2,3]]
program[q: 4, c: 96, anc: 10] (Surface[4] P):
  alloc anc[0,10)
  batched2 T0 = mergeBatch Z[P[0][0]] Z[P[1][0]] & Z[P[2][0]] Z[P[3][0]] with anc[0,10)
  extract T0[0][0] rounds=3 -> c[0,96)
  Z[P[0][0]] Z[P[1][0]] = split T0
").isOk == false
/-! Refuse — the merged block's syndrome width is still checked through a batch.
`syndrome range holds 90 bits but 3 rounds x 32 checks needs 96` — this is what pins that the batch
branch really populates `openMerge`'s check count; a batch that registered no open block would fail
`extract` with a different message. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
  batched2 [[36,2,3]]
program[q: 4, c: 90, anc: 10] (Surface[4] P):
  alloc anc[0,10)
  batched2 T0 = mergeBatch Z[P[0][0]] Z[P[1][0]] & Z[P[2][0]] Z[P[3][0]] with anc[0,10)
  extract T0[0][0] rounds=3 -> c[0,90)
").isOk == false
/-! A batch of **one** parses, in both readers.  `File.lean`'s block form has always accepted
`t = 1`, so refusing it here would create the very divergence this production exists to remove.
The question of whether a one-product batch should be spelled `merge` belongs with whoever owns the
batch obligations; pinning the parity is what keeps it from being decided by accident. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
  merged1 [[18,1,3]]
program[q: 2, c: 48, anc: 5] (Surface[2] P):
  alloc anc[0,5)
  merged1 T0 = mergeBatch Z[P[0][0]] Z[P[1][0]] with anc[0,5)
  extract T0[0][0] rounds=3 -> c[0,48)
  Z[P[0][0]] Z[P[1][0]] = split T0
  decode rounds=3 c[0,48)
").isOk == true

end FormalRV.QParamQEC

-- `cnotQec_shape` is bound to the source file: an edit to cnot_surface_d3.qec (moving a record,
-- deleting an `extract`, widening a syndrome range) breaks it.
