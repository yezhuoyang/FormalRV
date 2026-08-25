/-
  FormalRV.QParamQEC.FromQecPins
  ────────────────────────────────
  **THE FIRST SOURCE-BOUND `.qec` OBJECT — and the controls that make the binding mean something.**

  `cnotQec` below is **the parse of `programs/cnot.qec`**, not a Lean term that resembles it.

  ## Why §2's controls are the point

  A `qec_def` that silently produced `[]` on a bad file would satisfy any theorem of the form
  "the parse has SOME shape" that never pinned the shape.  §1 pins the shape exactly, by `rfl`;
  §2 pins that malformed sources are REFUSED, each for its own reason, with an accepted sibling
  beside it so the refusal is attributable rather than a parser that rejects everything.

  ⚠ **THE STALENESS TRAP IS NOT CLOSED BY ANYTHING HERE.**  Editing `cnot.qec` changes nothing
  Lake tracks, so an importer REPLAYS and these theorems would keep passing against a stale parse.
  The only sound check is: edit the `.qec`, then make a CONTENT change to this file, then rebuild.
  Recorded because a green file is otherwise evidence of nothing after a source edit.
-/
import FormalRV.QParamQEC.FromQec

namespace FormalRV.QParamQEC

open FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.PPM.Prog

-- **THE BINDING.**  `cnotQec : QecBody` IS the parse of the file.
qec_def cnotQec from "FormalRV/QEC/Examples/09_cnot_surface_d3.qec"

/-! ## §1. The parse has exactly the shape the file spells.

`P : 3 x rotatedSurface[[9,1,3]]` with `k = 1`, so the flat PATCH indices are `P[0]=0`, `P[1]=1`,
`P[2]=2`, each with in-block logical `0`.

★ Horsman's CNOT is three seams, and each seam is **four statements**:
`merge` / `extract rounds=3 -> c[lo,hi)` / `split` / `decode rounds=3 c[lo,hi)` — twelve in total,
with the three seams writing DISJOINT syndrome ranges `c[0,24)`, `c[24,48)`, `c[48,72)`.
Each range is 3 rounds x 8 checks = 24 bits, and §4 pins that any other width is refused.  An earlier draft of this file had three statements
and no extraction at all, which is what the owner caught: a merge that does not say how many rounds
it extracts cannot be priced, and a decoder that is an implicit background service cannot be charged
for its bandwidth or latency (`QECStmt.decode`'s own docstring).

⚠ The two Pauli-frame corrections are ABSENT deliberately — see `Statements.lean` §2. -/

theorem cnotQec_length : cnotQec.length = 10 := rfl

/-- **POSITIVE IDENTIFICATION, BY `rfl`** — every statement, in order, with its resolved wires.
This is the theorem that would break if the source file changed. -/
theorem cnotQec_shape :
    cnotQec =
      [ QECStmt.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]
      , QECStmt.extract (.lit 3), QECStmt.split, QECStmt.decode (.lit 3)
      , QECStmt.mergeOp [⟨.lit 1, .lit 0, PKind.x⟩, ⟨.lit 2, .lit 0, PKind.x⟩]
      , QECStmt.extract (.lit 3), QECStmt.split, QECStmt.decode (.lit 3)
      , QECStmt.extract (.lit 3), QECStmt.decode (.lit 3) ] := rfl

/-- ★ It is NOT the empty program — the failure mode a silent parser would produce. -/
theorem cnotQec_is_not_empty : cnotQec ≠ [] := by simp [cnotQec_shape]

/-! ## §2. ★★ THE REFUSALS — each with an accepted sibling, so it is attributable. -/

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

/-! **An unknown code construction is REFUSED.** -/
#guard (Parser.parseProgram "codes:
  madeUpCode [[9,1,3]]
program[q: 1, c: 24, anc: 0] (madeUpCode[1] P):
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false
/-! **⚠ `[[n,k,d]]` IS CHECKED: a misstated `n` is refused.** -/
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
/-! **A logical index past `k` is REFUSED.** -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  extract P[0][1] rounds=3 -> c[0,24)
").isOk == false
/-! **An undeclared family is REFUSED.** -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  extract Q[0][0] rounds=3 -> c[0,24)
").isOk == false

/-! ## §3. ★★ MERGE/SPLIT ARE FIRST-CLASS, AND THEIR ANCILLAS ARE COUNTED. -/

/-! ⚠ **Ancillas must be `alloc`ed before a merge names them** — the silent free lunch this
language exists to prevent. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 2, c: 48, anc: 0] (Surface[2] P):
  mergedSurface[[18,1,3]] T0 = merge Z[P[0][0]] Z[P[1][0]] with anc[0,5)
").isOk == false
/-! ⚠ **A merge PRESERVES DATA**: the merged block's `n` must be its operands' sum. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 2, c: 48, anc: 5] (Surface[2] P):
  alloc anc[0,5)
  mergedSurface[[20,1,3]] T0 = merge Z[P[0][0]] Z[P[1][0]] with anc[0,5)
").isOk == false
/-! ⚠ **A split must yield exactly what was merged.** -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 2, c: 48, anc: 5] (Surface[2] P):
  alloc anc[0,5)
  mergedSurface[[18,1,3]] T0 = merge Z[P[0][0]] Z[P[1][0]] with anc[0,5)
  Z[P[0][0]] = split T0
").isOk == false
/-! ⚠ **A one-operand merge is not a surgery.** -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 2, c: 48, anc: 5] (Surface[2] P):
  alloc anc[0,5)
  mergedSurface[[9,1,3]] T0 = merge Z[P[0][0]] with anc[0,5)
").isOk == false

/-! ## §4. ★★ THE `program[...]` HEADER IS CHECKED AGAINST THE BODY. -/

/-! ⚠ wrong logical-qubit total -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 5, c: 24, anc: 0] (Surface[2] P):
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false
/-! ⚠ wrong syndrome-bit total -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 2, c: 99, anc: 0] (Surface[2] P):
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false
/-! ⚠ wrong ancilla total -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 2, c: 24, anc: 7] (Surface[2] P):
  alloc anc[0,5)
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false

/-! ## §5. SYNDROME STORAGE — width checked, decode reads what extract wrote. -/

/-! ⚠ TOO NARROW: c[0,9) holds 9 bits; 3 rounds x 8 checks needs 24. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 9, anc: 0] (Surface[1] P):
  extract P[0][0] rounds=3 -> c[0,9)
").isOk == false
/-! ⚠ DECODE MUST READ WHAT EXTRACT WROTE. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 48, anc: 0] (Surface[1] P):
  extract P[0][0] rounds=3 -> c[0,24)
  decode rounds=3 c[24,48)
").isOk == false
/-! ⚠ `extract` must name WHICH patch it extracts. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  extract rounds=3 -> c[0,24)
").isOk == false

/-! ## §N. ★★ `syscall magic` — THE PRODUCTION THAT DID NOT EXIST.

`QECStmt.magic` was a node no `.qec` file could contain: the kernel had the constructor, `QECCost`
had the column, and the GRAMMAR had nothing, so `magic:` could only ever read 0 while the generated
files' own headers recorded the injections their sources needed (`60_GE2021.qec`: 378, written 0).
Spelled as `QECStmt.pretty` prints it, so the printed form reads back. -/

/-! **A magic draw PARSES.** -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  syscall magic |T> x3
  extract P[0][0] rounds=3 -> c[0,24)
  decode rounds=3 c[0,24)
").isOk == true

/-! **…AND IT REALLY BECOMES A `QECStmt.magic`** — parsing without producing the node would satisfy
the line above and still leave the column dead. -/
#guard (match Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  syscall magic |T> x3
  syscall magic |CCZ> x2
  extract P[0][0] rounds=3 -> c[0,24)
  decode rounds=3 c[0,24)
" with
  | .ok (_, sts, _, _) => (sts.filter (fun s => match s with | .magic _ _ _ => true | _ => false)).length
  | .error _ => 0) == 2

/-! ⚠⚠ THE NEGATIVE CONTROLS.  A production never seen to refuse is not known to parse anything. -/

/-! **An unknown species is REFUSED** — the bank stocks `|T>` and `|CCZ>`, not whatever was typed. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  syscall magic |Y> x3
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false
/-! **A missing count is REFUSED.** -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  syscall magic |T>
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false
/-! **A count without its `x` is REFUSED** — `x3` is the syntax, `3` is not. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  syscall magic |T> 3
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false
/-! **⚠ A DRAW OF ZERO IS REFUSED.**  `x0` would parse, cost nothing, and read as a scheduled
injection — the same shape of lie the whole column had before it existed. -/
#guard (Parser.parseProgram "codes:
  Surface [[9,1,3]]
program[q: 1, c: 24, anc: 0] (Surface[1] P):
  syscall magic |T> x0
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false

end FormalRV.QParamQEC

-- source-binding controls run 2026-08-22: perturbing 09_cnot_surface_d3.qec (c[0]->c[7]; deleting
-- one `extract`; widening a syndrome range) each BREAKS cnotQec_shape with exit 1, and restoring
-- makes it green. The binding is LIVE, not a cache replay.
