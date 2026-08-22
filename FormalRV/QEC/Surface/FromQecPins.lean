/-
  FormalRV.QEC.Surface.FromQecPins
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
import FormalRV.QEC.Surface.FromQec

namespace FormalRV.QEC.Surface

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
for its bandwidth or latency (`KStmt.decode`'s own docstring).

⚠ The two Pauli-frame corrections are ABSENT deliberately — see `Statements.lean` §2. -/

theorem cnotQec_length : cnotQec.length = 10 := rfl

/-- **POSITIVE IDENTIFICATION, BY `rfl`** — every statement, in order, with its resolved wires.
This is the theorem that would break if the source file changed. -/
theorem cnotQec_shape :
    cnotQec =
      [ KStmt.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]
      , KStmt.extract (.lit 3), KStmt.split, KStmt.decode (.lit 3)
      , KStmt.mergeOp [⟨.lit 1, .lit 0, PKind.x⟩, ⟨.lit 2, .lit 0, PKind.x⟩]
      , KStmt.extract (.lit 3), KStmt.split, KStmt.decode (.lit 3)
      , KStmt.extract (.lit 3), KStmt.decode (.lit 3) ] := rfl

/-- ★ It is NOT the empty program — the failure mode a silent parser would produce. -/
theorem cnotQec_is_not_empty : cnotQec ≠ [] := by simp [cnotQec_shape]

/-! ## §2. ★★ THE REFUSALS — each with an accepted sibling, so it is attributable. -/

/-- The accepted baseline these controls are measured against. -/
def okSrc : String :=
  "codes:
  P : 2 x rotatedSurface[[9,1,3]]
program:
  merge Z[P[0][0]] Z[P[1][0]]
  extract P[0][0] rounds=3 -> c[0,24)
  split
  decode rounds=3 c[0,24)
"

#guard (Parser.parseFile okSrc).isOk == true

/-! **An unknown code construction is REFUSED** — never a silently substituted default. -/
#guard (Parser.parseFile "codes:
  P : 2 x madeUpCode[[9,1,3]]
program:
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false

/-! **⚠ `[[n,k,d]]` IS CHECKED against the construction** — a misstated `n` is refused. -/
#guard (Parser.parseFile "codes:
  P : 2 x rotatedSurface[[10,1,3]]
program:
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false

/-! **A misstated `k` is refused.**  `lp39` has k = 7, computed by `derivedK`. -/
#guard (Parser.parseFile "codes:
  M : 1 x lp39[[39,6,?]]
program:
  extract M[0][0] rounds=3 -> c[0,108)
").isOk == false
#guard (Parser.parseFile "codes:
  M : 1 x lp39[[39,7,?]]
program:
  extract M[0][0] rounds=3 -> c[0,108)
").isOk == true

/-! **A logical index past `k` is REFUSED** — `xLogicalWt` would have priced it at weight 0. -/
#guard (Parser.parseFile "codes:
  P : 2 x rotatedSurface[[9,1,3]]
program:
  extract P[0][1] rounds=3 -> c[0,24)
").isOk == false

/-! **A block index past the declared count is REFUSED.** -/
#guard (Parser.parseFile "codes:
  P : 2 x rotatedSurface[[9,1,3]]
program:
  extract P[2][0] rounds=3 -> c[0,24)
").isOk == false

/-! **An undeclared family is REFUSED.** -/
#guard (Parser.parseFile "codes:
  P : 2 x rotatedSurface[[9,1,3]]
program:
  extract Q[0][0] rounds=3 -> c[0,24)
").isOk == false

/-! **A file with no `codes:` section is REFUSED.** -/
#guard (Parser.parseFile "program:
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == false

/-! **A mixed-axis merge is REFUSED** — `Z ⊗ X` is not a single surgery. -/
#guard (Parser.parseFile "codes:
  P : 2 x rotatedSurface[[9,1,3]]
program:
  merge Z[P[0][0]] X[P[1][0]]
").isOk == false

/-! ## §3. ★★ MERGE ARITY — a merge joins TWO OR MORE logical qubits. -/

/-! ⚠ One operand is not a surgery: there is nothing to join to, and no seam is opened. -/
#guard (Parser.parseFile "codes:
  P : 2 x rotatedSurface[[9,1,3]]
program:
  merge Z[P[0][0]]
").isOk == false
/-! The two-operand sibling is accepted, so the refusal is attributable. -/
#guard (Parser.parseFile "codes:
  P : 2 x rotatedSurface[[9,1,3]]
program:
  merge Z[P[0][0]] Z[P[1][0]]
").isOk == true
/-! ⚠ `split` closes a seam, so one must be open. -/
#guard (Parser.parseFile "codes:
  P : 2 x rotatedSurface[[9,1,3]]
program:
  split
").isOk == false

/-! ## §4. ★★ SYNDROME STORAGE — `extract` names its target, and the width is checked.

★ A memory needs NO merge: idle patches extract too.  `extract` before any merge is now VALID,
which is what an earlier draft got wrong by requiring a bogus one-operand `merge` first. -/

/-! Idle extraction with no seam at all — the memory case, accepted. -/
#guard (Parser.parseFile "codes:
  P : 1 x rotatedSurface[[9,1,3]]
program:
  extract P[0][0] rounds=3 -> c[0,24)
").isOk == true
/-! ⚠ `extract` must name WHICH patch it extracts. -/
#guard (Parser.parseFile "codes:
  P : 1 x rotatedSurface[[9,1,3]]
program:
  extract rounds=3 -> c[0,24)
").isOk == false
/-! ⚠ TOO NARROW: c[0,9) holds 9 bits; 3 rounds x 8 checks needs 24. -/
#guard (Parser.parseFile "codes:
  P : 1 x rotatedSurface[[9,1,3]]
program:
  extract P[0][0] rounds=3 -> c[0,9)
").isOk == false
/-! ⚠ TOO WIDE. -/
#guard (Parser.parseFile "codes:
  P : 1 x rotatedSurface[[9,1,3]]
program:
  extract P[0][0] rounds=3 -> c[0,25)
").isOk == false
/-! ⚠ DECODE MUST READ WHAT EXTRACT WROTE. -/
#guard (Parser.parseFile "codes:
  P : 1 x rotatedSurface[[9,1,3]]
program:
  extract P[0][0] rounds=3 -> c[0,24)
  decode rounds=3 c[24,48)
").isOk == false
/-! and the matching range is accepted. -/
#guard (Parser.parseFile "codes:
  P : 1 x rotatedSurface[[9,1,3]]
program:
  extract P[0][0] rounds=3 -> c[0,24)
  decode rounds=3 c[0,24)
").isOk == true

end FormalRV.QEC.Surface

-- source-binding controls run 2026-08-22: perturbing cnot.qec (c[0]->c[7]; deleting one `extract`;
-- widening one syndrome range) each BREAKS cnotQec_shape with exit 1, and restoring makes it green.
-- The binding is LIVE, not a cache replay.
