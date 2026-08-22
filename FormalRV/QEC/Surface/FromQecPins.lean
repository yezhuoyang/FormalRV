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
qec_def cnotQec from "FormalRV/QEC/Surface/programs/cnot.qec"

/-! ## §1. The parse has exactly the shape the file spells.

`P : 3 x rotatedSurface(3)` with `k = 1`, so the flat PATCH indices are `P[0]=0`, `P[1]=1`,
`P[2]=2`, each with in-block logical `0`.

★ Horsman's CNOT is three seams, and each seam is **four statements**: `merge`, `extract rounds=3`,
`split`, `decode rounds=3` — twelve in total.  An earlier draft of this file had three statements
and no extraction at all, which is what the owner caught: a merge that does not say how many rounds
it extracts cannot be priced, and a decoder that is an implicit background service cannot be charged
for its bandwidth or latency (`KStmt.decode`'s own docstring).

⚠ The two Pauli-frame corrections are ABSENT deliberately — see `Statements.lean` §2. -/

theorem cnotQec_length : cnotQec.length = 12 := rfl

/-- **POSITIVE IDENTIFICATION, BY `rfl`** — every statement, in order, with its resolved wires.
This is the theorem that would break if the source file changed. -/
theorem cnotQec_shape :
    cnotQec =
      [ KStmt.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]
      , KStmt.extract (.lit 3), KStmt.split, KStmt.decode (.lit 3)
      , KStmt.mergeOp [⟨.lit 1, .lit 0, PKind.x⟩, ⟨.lit 2, .lit 0, PKind.x⟩]
      , KStmt.extract (.lit 3), KStmt.split, KStmt.decode (.lit 3)
      , KStmt.mergeOp [⟨.lit 1, .lit 0, PKind.z⟩]
      , KStmt.extract (.lit 3), KStmt.split, KStmt.decode (.lit 3) ] := rfl

/-- ★ It is NOT the empty program — the failure mode a silent parser would produce. -/
theorem cnotQec_is_not_empty : cnotQec ≠ [] := by simp [cnotQec_shape]

/-! ## §2. ★★ THE REFUSALS — each with an accepted sibling, so it is attributable. -/

/-- The accepted baseline these controls are measured against. -/
def okSrc : String :=
  "codes:\n  P : 2 x rotatedSurface(3)\nprogram:\n  merge Z[P[0][0]] Z[P[1][0]]\n  extract rounds=3\n  split\n  decode rounds=3\n"

#guard (Parser.parseFile okSrc).isOk == true

/-! **An unknown code construction is REFUSED** — never a silently substituted default, which
would leave every resource number wrong while the file still parsed. -/
#guard (Parser.parseFile "codes:\n  P : 2 x surface(3)\nprogram:\n  merge Z[P[0][0]]\n").isOk == false

/-! **A logical index past `k` is REFUSED.**  `rotatedSurface` has `k = 1`, so `P[0][1]` does not
exist — and `xLogicalWt` would have priced it at weight `0`, i.e. a free surgery. -/
#guard (Parser.parseFile "codes:\n  P : 2 x rotatedSurface(3)\nprogram:\n  merge Z[P[0][1]]\n").isOk == false

/-! **A block index past the declared count is REFUSED.** -/
#guard (Parser.parseFile "codes:\n  P : 2 x rotatedSurface(3)\nprogram:\n  merge Z[P[2][0]]\n").isOk == false

/-! **An undeclared family is REFUSED.** -/
#guard (Parser.parseFile "codes:\n  P : 2 x rotatedSurface(3)\nprogram:\n  merge Z[Q[0][0]]\n").isOk == false

/-! **A file with no `codes:` section is REFUSED** — a program with no declared blocks has no
physical resource, and would price at zero. -/
#guard (Parser.parseFile "program:\n  merge Z[P[0][0]]\n").isOk == false

/-! **A mixed-axis merge is REFUSED.**  `Z ⊗ X` is not a single surgery, and admitting it would
misprice the ancilla system. -/
#guard (Parser.parseFile "codes:\n  P : 2 x rotatedSurface(3)\nprogram:\n  merge Z[P[0][0]] X[P[1][0]]\n").isOk == false

/-! ## §3. ★ A MALFORMED `extract` / `decode` IS REFUSED — the rounds are not optional. -/
#guard (Parser.parseFile "codes:
  P : 1 x rotatedSurface(3)
program:
  extract
").isOk == false
#guard (Parser.parseFile "codes:
  P : 1 x rotatedSurface(3)
program:
  decode
").isOk == false
#guard (Parser.parseFile "codes:
  P : 1 x rotatedSurface(3)
program:
  extract rounds=3
").isOk == true
#guard (Parser.parseFile "codes:
  P : 1 x rotatedSurface(3)
program:
  decode rounds=3
").isOk == true

end FormalRV.QEC.Surface

-- source-binding control run 2026-08-22: perturbing cnot.qec c[0]->c[7] BREAKS
-- cnotQec_shape (exit 1); restoring makes it green. The binding is LIVE, not a replay.

-- source-binding control re-run 2026-08-22: deleting ONE `extract` line from cnot.qec
-- breaks cnotQec_shape (exit 1). Syndrome extraction is genuinely load-bearing in the parse.
