# FormalRV/NumberTheory — the classical number theory that makes Shor actually FACTOR

## Purpose
Shor's quantum subroutine finds the multiplicative **order** `r` of `a` mod `N`; turning that order
into a nontrivial **factor** of `N` is pure classical number theory. This folder supplies exactly
that missing link (previously the repo had only `Framework.L1_Algorithm.rsa_correct : True`),
separating the PROVEN mathematics — the order→factoring reduction, the good-element `≥ 1/2` density,
and the nontrivial-square-root core — from the genuinely-conjectural literature assumptions (which
live elsewhere, e.g. CFS/Ekerå, and are never faked here). Each file header carries the standard
"No `sorry`, no `native_decide`, no axioms beyond the prelude" attestation.

## Canonical entry points
Read the aggregator [`NumberTheory.lean`](../NumberTheory.lean) first — it enumerates the whole
folder and its proven/remaining split. Then the headline capstone:

- `FormalRV.NumberTheory.ShorFactoring.shor_factoring_succeeds_good_base` —
  [ShorFactoringEndToEnd.lean](ShorFactoringEndToEnd.lean) (line 130). For a **good base** it welds
  the axiom-clean quantum order-finding bound (`Shor_correct_var_relaxed`) to the classical
  reduction into ONE claim: `factoringSuccessProb a N m n anc u ≥ κ/(log₂N)⁴ ∧ ∃ d, d ∣ N ∧ 1 < d ∧ d < N`.
  This is **vanilla** order-finding — no Ekerå–Håstad, no Assumption 1.
- `FormalRV.NumberTheory.shor_classical_step_correct` — [ShorReduction.lean](ShorReduction.lean)
  (line 31): the standalone order→factor reduction.
- `FormalRV.NumberTheory.card_good_ge_half` — [ShorBadSet.lean](ShorBadSet.lean) (line 160): a
  uniformly random unit of `(ℤ/N)ˣ` (`N = p·q`) is good with probability ≥ 1/2.

## Map
- **NontrivialSqrt.lean** — `nontrivialSqrt_factor`: a nontrivial √1 mod N gives a factor (gcd core).
- **OrderToFactor.lean** — `order_even_factor`: even order with `a^(r/2) ≢ −1` yields a factor.
- **ShorReduction.lean** — assembles the reduction; `nontrivialSqrt_exists` / `factor_of_coprime_split` (non-vacuity via CRT).
- **GoodElements.lean** — abstract Shor/Miller `≥ 1/2` counting: `card_atom_le_half`, `card_diag_v2_le_half`, `prodBad_iff_diag`, `card_prodBad_le_half`.
- **ShorBadSet.lean** — transports that bound to `(ℤ/N)ˣ`, `N = p·q`: `card_bad_le_half`, `card_good_ge_half`.
- **ShorFactoringEndToEnd.lean** — the end-to-end factoring-success capstone (GAP ④).

## Naming
This folder's declarations sit in namespace `FormalRV.NumberTheory` (capstone under
`FormalRV.NumberTheory.ShorFactoring`) and follow the repo-wide vocabulary in
[GLOSSARY.md](../../docs/reference/GLOSSARY.md) — note "good/bad element" is the Shor `a^(r/2) ≢ −1` condition, and
the counting is the textbook Shor/Miller argument (Nielsen–Chuang A4.13). Two files
(`NontrivialSqrt.lean`, `GoodElements.lean`) use whole-library `import Mathlib` (flagged for import
narrowing).

## Related
- [FormalRV/Shor/VerifiedShor/RelaxedQPE_MMI.lean](../Shor/VerifiedShor/RelaxedQPE_MMI.lean) — the quantum order-finding half (`Shor_correct_var_relaxed`) this folder consumes.
- [FormalRV/Shor/](../Shor/README.md) — the Shor-algorithm correctness stack, the downstream consumer of this reduction.
