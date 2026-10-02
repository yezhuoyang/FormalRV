# ══════════════════════════════════════════════════════════════════════════════════════════════
# Shor — THE SPECIFICATION.  The PROGRAM is `ShorLegacy.prog`; this file says what it MUST DO.
#
# ★★★ TWO LANGUAGES, TWO FILES.  `ShorLegacy.prog` is written in QParam, the parametric CIRCUIT
# language (`params` / `gadget` / `program[...]`).  THIS file is written in QParamSpec, the
# SPECIFICATION language layered on it (`requires` / `assumes` / `ensures` / `outcomes` /
# `resource`).  A reader who wants to know WHAT IS CLAIMED opens this file and nothing else; a
# reader who wants to know WHAT IS RUN opens `ShorLegacy.prog`.  Neither is a `.lean`.
#
# ★ `use` IS WHAT MAKES THE SPLIT POSSIBLE, and it is the grammar's own production
# (`FormalRV/QParamSpec/QParam/GRAMMAR.md`): it makes the named file's `define`s and gadget
# declarations visible here.  Three things are needed from it and would otherwise be MISSING:
#   * `params`                 -- or every name below is unbound, and an unbound name EVALUATES
#                                 TO 0 rather than failing
#   * the `define` table       -- same reason
#   * the `program[q: ...]` /  -- this is what fixes the RECORD BASE.  Without it `parseQWidth`
#     `gadget X[q: ...]` lines    returns `none`, `Ctx.recBase` reads 0, and every `c[j]` below
#                                 would silently address the DATA band.
# ══════════════════════════════════════════════════════════════════════════════════════════════
use ShorLegacy.prog

# ── THE PRECONDITION, AS TEXT ────────────────────────────────────────────────────────────────
# `FormalRV/QParamSpec/Shor.lean` §3's `W`, minus the one clause the language cannot state (`W5`, the
# self-check that the big-endian encoding of the accumulator decodes to the residue 1 — it names
# `funbool_to_nat` and `shorInputFun`, both Lean definitions of that file, and is a THEOREM of
# `0 < bits` rather than a constraint on any env).  Every other clause is here and nowhere else.
#
# ⚠⚠ ONE DELIBERATE STRENGTHENING, DECLARED: `∃ r < 2^m`, not `∃ r`.  `SProp` has only BOUNDED
# quantifiers (`GRAMMAR.md` §2), and the bound is the honest one — `BasicSetting` already gives
# `N^2 < 2^m`, and the multiplicative order of `a` mod `N` satisfies `r ≤ N ≤ N^2 < 2^m` at every
# admitted point.  The parsed precondition is therefore STRONGER than the hand-written one; that
# is SAFE for every consumer (all five W-conditioned obligations become easier), and the reverse
# implication is OPEN — see `shor_bounded_order_residual` in `FormalRV/QParamSpec/Shor.lean` §3b.
#
# ⚠ `Order`'s two hypotheses are SWAPPED relative to the Lean predicate: a bounded `∀ s < r .`
# can only produce `∀ s, s < r → 0 < s → …`, while `FormalRV.SQIRPort.Order` writes
# `∀ s, 0 < s → s < r → …`.  Equivalent, not defeq — `shor_order_iff` (§3b) is the two-line shuffle.
# ── ⚠⚠★★★★★★ WHY THIS FILE HAS NO `resource` LINE — 2026-08-21 ───────────────────
# The other four lanes ported their `resource` line from the design corpus.  SHOR'S CANNOT BE
# PORTED, because `FormalRV/QParamSpec/QParam/Shor.prog:82` PRICES THE UNCONTROLLED MULTIPLIER:
#
#     resource { toffoli: shorTof(m, bits, N, a, ainv), … }
#     define shorTof(m, bits, N, a, ainv) = Σ j < m . mmTof(bits, N, powStep(a, N, m, j), …)
#
# and `mmTof` counts `modMulMCP` STANDALONE.  The modexp body below runs it under `ctrl j`, and
# `Circ.toBaseCom` lowers a control by applying `Com.control?` → `BaseUCom.control` PER `embedU`
# LEAF — so the shipped circuit's Toffoli count is `6·(CCX leaves) + (CX leaves)`, not `mmTof`.
#
# ⚠ THIS IS NOT A GUESS.  `FormalRV/QParamSpec/Shor.lean:1223`'s `shor_R_count_uncontrolled_is_false`
# REFUTES the uncontrolled reading with the program's real numbers at `m = bits = 3`:
#   toffoli  the uncontrolled bound wants ≤ 432   — the program runs 3675
#   rot      the uncontrolled clause wants 2      — the program runs 15554
# Porting the corpus line would therefore install a spec line this tree has ALREADY PROVED FALSE
# of the program below — the exact failure `never-prove-a-paper-unfaithful-program` names, in
# reverse.  A `.prog` line is a CLAIM, and a refuted claim is worse than a missing one.
#
# ★ WHAT A CORRECT LINE WOULD NEED, and why it does not exist yet: the EXACT controlled counts
# at general `(m, bits)`.  `Shor.lean` §6 has `modMulToffoliCtrl bits = 6·modMulToffoli bits +
# modMulCnot bits`, but `modMulCnot bits = 44·bits² + 15·bits` is an UPPER BOUND (it bounds each
# `prepMasked`/`prepConst` by `bits`), and `R3` had to become a SANDWICH rather than an equality
# because `shor_R_count` is quantified over every `env` — at `a = 0` the `cAddModN` guard is live
# and the chains vanish.  `specCostOK` demands EQUALITY per key, so a bound cannot satisfy it.
# ⇒ Shor's `resource` column is blocked on ARITHMETIC (exact controlled counts), not on the
#   language, the parser or the calculus.  Everything else in this file's spec block is parsed.
spec program:
  requires 0 < m ∧ 0 < bits ∧ (∃ r < 2^m . (0 < a ∧ a < N) ∧ (0 < r ∧ (a^r) % N = 1 ∧ (∀ s < r . 0 < s → (a^s) % N ≠ 1)) ∧ (N^2 < 2^m ∧ 2^m ≤ 2*(N^2)) ∧ N < 2^bits) ∧ (1 ≤ bits ∧ N ≤ 2^bits ∧ 2*N ≤ 2^bits) ∧ (a*ainv) % N = 1 ∧ m + ((4*bits) + 3) ≤ rec ∧ rec + m + m ≤ dim ∧ a % N ≠ 1

# ── ★★★ CORRECTION, 2026-08-20 — APPENDED (this file is append-only) ─────────────────────────
# THE "ONE DELIBERATE STRENGTHENING" NOTE ABOVE IS WITHDRAWN.  `∃ r < 2^m` is NOT stronger than
# `∃ r`: the bound is a CONSEQUENCE of the very body it quantifies.  That body contains
# `0 < a ∧ a < N` (so `0 < N`), `Order a r N`, and `N^2 < 2^m`; `FormalRV.SQIRPort.Order_r_lt_N`
# (`ShorStatesAndHeadlineStatements.lean:118`, closed 2026-05-23 via Euler) gives `r < N`, and
# `r < N ≤ N^2 < 2^m` closes it.  ⇒ the `requires` line above and the nine-clause `W` that
# `FormalRV/QParamSpec/Shor.lean` historically wrote are EQUAL, and `shor_W_eq` is an `↔` against the
# HISTORICAL shape.  `shor_bounded_order_residual` is now a THEOREM, not an open `def : Prop`;
# the claim that "this tree does not have it" was a search failure, not a missing lemma.
