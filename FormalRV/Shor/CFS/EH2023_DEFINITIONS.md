# Ekerå 2023 (arXiv:2309.01754) → Lean map (cont-80)

Faithful definitions for the τ-good / t-balanced Ekerå-2023 model, replacing the mismodeled `EHGoodPairPlus`
route (cont-79 finding: `EHGoodPairPlus`'s fixed `2^{m-2}` threshold is NOT the paper's τ-dependent `2^{m+τ}`).
Source: `Library/2309.01754/README.md`.  Lean file: `EHIdealEkera2023.lean`.

| Paper (2309.01754) | Lean name (`FormalRV.CFS`) |
|---|---|
| Def 1: `(j,k)` τ-good, `\|{dj+2^m·k}_{2^{m+ℓ}}\| ≤ 2^{m+τ}` | `IdealTauGoodPairPlus ℓ m d τ j k` (CFS direct-plus sign `2^m·k − d·j`; τ-dependent threshold `2^(m+τ)`) |
| — τ-good mass at j | `idealTauGoodMassPlus ℓ m d τ j` |
| — τ-good conditional | `idealTauCondGoodPlus ℓ m d τ j` |
| Def 2: `L^τ(j) = ⟨(j,2^τ),(2^{m+ℓ},0)⟩` | `inLatticeTauJ ℓ m τ j v` (v ∈ ℤ×ℤ in the ℤ-span) |
| Def 3: t-balanced, `λ₁ ≥ 2^{m−t}` | `isTBalancedTauJ ℓ m t τ j` (∀ nonzero lattice v, `‖v‖² ≥ (2^{m−t})²`) |
| — t-balanced first-register set | `idealBalancedJPlus ℓ m t τ` (filter of `range 2^{ℓ+m}`; noncomputable Classical filter) |
| Lemma 1 (τ-good cond ≥ 1−ψ'(2^τ)) — ✅ **CLOSED cont-84** | `IdealLemma1TauPlus_closed ℓ m d τ balancedJ` (PROVEN under `1≤ℓ, 0<d<2^m`, any `balancedJ`) |
| — Pillar A: exact uniform Born marginal | `ehCircuitMeasProbPlus_firstReg_marginal_uniform : ∑_k … = 1/2^{ℓ+m}` (via reusable `qft_parseval` in `QFT/TwoRegisterQFT/Parseval.lean`) |
| — Pillar B: coset trigamma tail | `Lemma7TrigammaTail_closed` (`cosetInvSqTail_le` ∘ `invSq_sum_le_trigamma`, no gcd/oddness on d) |
| Lemma 2 (t-balanced mass) — ✅ **FULLY PROVEN cont-86** | `IdealLemma2BalancedPlus_closed ℓ m d τ Δ tE` (under `1≤ℓ, tE+τ≤m, m≤ℓ+Δ`); via `IdealBalancedCardBound_closed` (geometry-of-numbers: `perA_residue_count_le` tight `2B−g≤2B` from `congr_fibre_count`+`window_multiples_count`, `bad_card_le` union bound) — `EHIdealEkeraLemma2Card.lean`, axiom-clean |
| Theorem 1 (two-factor success) | `idealTauPlusEkeraSuccess_ge_of_decomposition` (reuses `EkeraDLPSuccess.success_ge`) |
| Def 1 LITERAL paper sign `dj+2^m·k` | `PaperTauGoodPair ℓ m d τ j k` (cont-82 P0) |
| — CFS residue = native meas. convention | `ehCircuitMeasProbPlus_eq_lemma7Expr` (Born = `ehPlusLemma7Expr` at `bmod(2^m·k−d·j)`) |
| — paper ⇔ CFS reflection (EVENT level) | `bmod_paper_reflect_eq` + `paperTauGoodPair_reflect_iff` (reflect `j↦(2^{ℓ+m}−j) mod 2^{ℓ+m}`) |
| Lemma 1 REDUCED to explicit tail (cont-82 P3) | `Lemma7TrigammaTail` + `badTauMassPlus_eq_lemma7_tail` + `IdealLemma1TauPlus_of_lemma7Tail` |

Notes: (1) The CFS uses the direct-plus sign `2^m·k − d·j`.  cont-82 P0 makes the sign a THEOREM, not prose:
`ehCircuitMeasProbPlus_eq_lemma7Expr` shows the circuit Born literally depends on `bmod(2^m·k − d·j)` (native
convention); `paperTauGoodPair_reflect_iff` proves the LITERAL paper `dj + 2^m·k` = the CFS τ-good EVENT under the
frequency reflection `j↦(2^{ℓ+m}−j) mod 2^{ℓ+m}` (EVENT-level only — no distribution intertwiner is claimed, and none
is needed since every mass object is built on the CFS residue directly).  (1b) cont-82 P3: Lemma 1's remaining content
is now the SINGLE explicit trig-kernel inequality `Lemma7TrigammaTail` (Gauss-sum tail over `|c|>2^{m+τ}`); the
`badTauMassPlus`→kernel reindex and the algebraic reduction are PROVEN; the tail (P2) is the open multi-round analytic
step.  (2) `L^τ(j)` t-balanced
is stated faithfully as a `∀`-over-lattice Prop (geometry-of-numbers content: Lemma 2's measure bound is CARRIED, not
proved — the shortest-vector / Minkowski analysis is the remaining L2 work).  (3) `EHGoodPairPlus` (1702.00249, fixed
`2^{m-2}`, ≥1/8 aggregate) is a DIFFERENT, stricter event — kept only for the sound ≥1/8 route, NOT as τ-good.
