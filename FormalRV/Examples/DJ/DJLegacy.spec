# ══════════════════════════════════════════════════════════════════════════════════════════════
# DJ — THE SPECIFICATION.  The PROGRAM is `DJLegacy.prog`; this file says what it MUST DO.
#
# ★★★ TWO LANGUAGES, TWO FILES.  `DJLegacy.prog` is written in QParam, the parametric CIRCUIT language
# (`params` / `gadget` / `program[...]`).  THIS file is written in QParamSpec, the SPECIFICATION
# language layered on it (`requires` / `assumes` / `ensures` / `outcomes` / `resource`).  A reader
# who wants to know WHAT IS CLAIMED opens this file and nothing else; a reader who wants to know
# WHAT IS RUN opens `DJLegacy.prog`.  Neither is a `.lean`.
#
# ★ `use` IS WHAT MAKES THE SPLIT POSSIBLE, and it is the grammar's own production
# (`FormalRV/QParamSpec/QParam/GRAMMAR.md`): it makes the named file's `define`s and gadget
# declarations visible here.  Three things are needed from it and would otherwise be MISSING:
#   * `params n, a, rec`     -- or every name in the clauses below is unbound, and an unbound name
#                               EVALUATES TO 0 rather than failing
#   * the `define` table     -- same reason
#   * `program[q: rec + n, c: n]:`  -- this is what fixes the RECORD BASE.  Without it `parseQWidth`
#                               returns `none`, `Ctx.recBase` reads 0, and every `c[j]` below would
#                               silently address the DATA band instead of the record band.
# ══════════════════════════════════════════════════════════════════════════════════════════════
use DJLegacy.prog

# ── ★★★ THE GADGET SPECIFICATION ──────────────────────────────────────────────────────────────
# `djOracle` is `for 0 <= i < n: if (a >> i) % 2 = 1: CX(i, n)` — every CX has its TARGET on wire
# `n` and its control inside the data band.
#
# ★★★ WHY THIS IS A **FRAME** SPEC AND NOT A STATE EQUALITY, STATED SO NOBODY "STRENGTHENS" IT.
# The oracle's full action is a PHASE KICKBACK: on the `|−⟩` eigenspace of wire `n`, `CX(i,n)` acts
# as `Z(i)` on its control, so the data band picks up `(−1)^(a·x)`.  Writing that as an `ensures`
# would need the post-state as an explicit superposition `Σ x . ((−1)^(a·x)/√2ⁿ)·|x⟩`, and proving
# it would need the input `|+…+⟩` expanded into 2ⁿ terms.  DJ's shipped proof is engineered to
# AVOID exactly that: it stays at the operator level (`cnot_minusProj`, `oracle_eq_zprod`,
# `hband_sandwich`) and never forms a 2ⁿ-term sum.
#
# ⇒ What this block claims is the part that COMPOSES: the oracle leaves wire `n` in `|−⟩`.  That is
# the hypothesis every later gadget needs, it is true, and it is provable from the operator lemmas
# that already exist.  It is deliberately WEAKER than the oracle's full action.
#   ⚠ It does NOT claim the data band is unchanged — it is not; that band is where the phase lands.
spec djOracle:
  requires  0 < n ∧ n + 1 ≤ dim
  assumes   {{ |+⟩_q[0,n) ⊗ |−⟩_q[n] }}
  ensures   {{ |−⟩_q[n] }}

# ── THE SPECIFICATION ─────────────────────────────────────────────────────────────────────────
# ★★★ THE PRECONDITION IS PART OF THE FILE, NOT PART OF A .lean.  `FormalRV/QParamSpec/DJ.lean`'s
# `dj_W` IS the `holds` of this line -- there is no second copy in Lean that could drift.
#   W1  0 < n              at n = 0 every loop is zero-trip and no record is ever written
#   W2  n + 1 <= dim       the data band [0,n] fits the device
#   W3  rec + n + n <= dim the record band [rec+n, rec+2n) fits
#   W4  n < rec            records are disjoint from the data band [0,n]
#   W5  a < 2^n            the secret lives in the band the oracle reads
# `dim` is the RESERVED ambient device width (never a `params` entry); the other four names are
# the `params` above.  A name that is neither is REFUSED, because an unbound name evaluates to 0.
spec program:
  requires  0 < n ∧ n + 1 ≤ dim ∧ rec + n + n ≤ dim ∧ n < rec ∧ a < 2^n

# ── ★★★ THE SEMANTIC COLUMNS, APPENDED 2026-08-20 ────────────────────────────────────────────
# Until now this file carried `requires` ONLY, so `FormalRV/QParamSpec/QParamMeaning.specTriple` was
# VACUOUSLY true of it — `triple_is_vacuous_without_assumes` is the compiled proof of that, and a
# lane reporting "spec satisfied" off a `requires`-only file would have been reporting nothing.
# These two lines are taken from `FormalRV/QParamSpec/QParam/DJ.prog`, the design corpus, unchanged.
#   assumes  every wire of the data band [0, n] starts at |0>
#   ensures  the inputs are back at |0> and the target is left in |->  (phase kickback, undone)
#   outcomes the record band reads the secret `a` WITH CERTAINTY.  Added 2026-08-21, once
#            `specOutcomes` existed: the Born read-off is `bandReadsProb`, the SAME projector the
#            `ensures` writer denotes, and `c[j]` resolves to wire `q + j` from this file's own
#            `program[q: rec + n, c: n]` declaration.
#            ⚠ STRICTLY STRONGER than `FormalRV/QParamSpec/DJ.lean`'s `dj_S`, which reports only the
#            all-zeros outcome (`= if a = 0 then 1 else 0`).  The strength is available:
#            `djFinal_rec` (DJ.lean:2621) proves record wire `rec+n+i` carries `testBit a i`.
#   resource SIX keys, appended 2026-08-21 — the five `Cost` ones (`specCostOK`) and `depth`
#            (`FormalRV/QParamSpec/QParamLayering.specLayeringOK`, against `FormalRV.QParam.ExH.circDepth`,
#            "ASAP depth over ALL operations").  ⚠ Every number here AGREES with what Lean proves,
#            character for character -- unlike Grover, whose corpus `clifford` was short by `4*k`.
#            `dj_R_holds` (DJ.lean:1393) and `dj_R_depth_holds` (:3623) are both `#verify_clean`.
#
# ⚠⚠ `popCountBelow(n, a)` AND `djDepth(n, a)` ARE INLINED, NOT `define`d, AND THE REASON IS A LIVE
#    DEFECT IN THE DESIGN CORPUS.  `FormalRV/QParamSpec/QParam/DJ.prog` opens with `use primer.prog` and takes
#    `popCountBelow` from there -- but `use` IS NOT FILE INCLUSION.  The only `"use"` in the reader
#    is a line-head marker in `logicalLines` (`QParamParser.lean:932`); nothing reads the named
#    file.  So the corpus's own DJ block currently means `clifford: 3*n + 2 + 0` and `depth: 4`:
#    an undeclared name is `.app`, and `evalF`'s `.app` arm returns `0` for a name it cannot find.
#    Porting it verbatim would import that vacuity.  Inlining is the same function written in
#    `GRAMMAR.md` §1 leaves, and `Σ` costs no fuel where a recursive `define` would.
#            ⚠ `width: n + 1`, `ops: 4*n + 2 + popCountBelow(n,a)` and `qubits: n + 1` are OMITTED:
#            no shipped function computes any of the three (`resKeyHasMeaning = false`), so writing
#            them would manufacture obligations no program could fail.  `resourceIsFullyMeant` pins
#            that they stay out.
  assumes   {{ |0⟩_q[0, n+1) }}
  ensures   {{ |0⟩_q[0,n) ⊗ |−⟩_q[n] }}
  outcomes  Pr[ c[0,n) = a ] = 1
  resource  { toffoli: 0, t: 0, clifford: 3*n + 2 + (Σ i < n . (a >> i) % 2), rot: 0, meas: n, depth: if (Σ i < n . (a >> i) % 2) = 0 then 4 else (Σ i < n . (a >> i) % 2) + 5 }
