/-
  FormalRV.Shor.CFS.MaskVacuityCertificates
  ─────────────────────────────────────────
  ★ THE VACUITY SWEEP, as build-enforced theorems.

  `gidney25_welded_EH_end_to_end_unconditional` was withdrawn on 2026-07-25 because its hypotheses
  were jointly unsatisfiable, and the contradiction was preserved as a gated theorem
  (`EHWeldedEndToEndUncond.ehWelded_hypotheses_are_inconsistent`).  The withdrawal note asserted
  that "the char-sum machinery in `EHWiringPhiCharSumClose.lean` SURVIVES this withdrawal, and is
  unaffected".

  **That is false for that file's headline endpoint, and for six more theorems.**  The identical
  four-hypothesis bundle is still carried, still `#verify_clean`-gated, and still IN THE DEFAULT
  BUILD.  This module proves it, per site, so the defect is a compiler-checked fact rather than an
  audit note that can rot.

  ## The bundle, and why it is contradictory

      hS    : 0 < S
      hN    : 2 ≤ N
      hfa   : ∀ x y, x < 2^(ell+m) → y < 2^ell → ehBIdeal g h N x y + W ≤ N / 2^t
      hmask : S * (N / 2^t) ≤ W

  `ehBIdeal g h N 0 0 = 1`, so `hfa` at `x = y = 0` gives `1 + W ≤ N / 2^t`, while `hmask` with
  `S ≥ 1` gives `N / 2^t ≤ W`.  Hence `1 + W ≤ W`.

  ## The ROOT CAUSE is a mis-instantiation, not a broken lemma

  The generic engine `EHWeldedStateOverlap.ehGlobalLinearDeficit_le` is parametric in the ambient
  dimension `D`:

      hfa : ∀ e, base e + W ≤ D            -- the masked WINDOW [base, base+W) fits in D
      hmask : S * N ≤ W                    -- the window is at least S times the scale base N

  Those are consistent for any `D ≥ (S+1)·N`.  `D` is the accumulator register — in this
  development `2 ^ (accBits + 1)`, and the files already carry the CORRECT fit hypothesis against
  it (`∀ x y s', s' < W → s' + ehCfsTarget g h N x y < 2 ^ (accBits + 1)`).

  `EHQuotientLegA.ehWeldedLinearDeficit_canonical_quotient` instead instantiates **both** the
  ambient dimension and the scale base at `Q = N / 2^t` (its own docstring says so: "at `D := Q`,
  `N := Q`").  That wrapper is still satisfiable on its own — take `baseQ = actualQ = 0`, `W = Q`,
  `S = 1` — which is why it was never caught.  It becomes contradictory exactly when `baseQ` is
  instantiated at something NONZERO, and `ehBIdeal … 0 0 = 1` is nonzero.

  So a window of width `W ≥ S·Q` was required to fit inside a dimension of size `Q`.  §3 records
  the repaired shape and proves it satisfiable.

  ## ⚠⚠ 2026-07-29 — THE SWEEP ABOVE WAS INCOMPLETE.  See §4.

  §1–§3 sweep only the QUOTIENT form of the defect, in which the collapsed quantity is
  `Q = N / 2^t`.  The SAME defect also occurs in **N-SPACE**, where the collapsed quantity is `N`
  itself:

      hfitI : ∀ e, ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2 + W ≤ N
      hmask : S * N ≤ W

  Four `#verify_clean`-gated theorems carry that form, ALL of them in the default build, and §1–§3
  never examined them — the "What is NOT affected" list below exonerates
  `ehWeldedLinearDeficit_canonical_quotient`, which is a DIFFERENT declaration from the four.

  The N-space form is **strictly worse** than the quotient form: it carries `hNge : 2 ≤ N`
  explicitly, so it is outright contradictory rather than merely `N = 1`-degenerate, and the
  offending `(0,0)` branch is guaranteed present because the domain is the canonical enumeration
  `Fin (2^(ℓ+m) * 2^ℓ)`, which is nonempty.

  ## What is NOT affected

  * `ehWiringPhiCharSum_holds` — the CRT-converse fibre bijection.  It does not carry the bundle;
    the machinery really does survive.
  * `ehGlobalLinearDeficit_le`, `masked_fidelity_ge`, `ehWeldedLinearDeficit_canonical_quotient` —
    all sound and satisfiable as stated.  ⚠ Note this exonerates the QUOTIENT wrapper only; the
    four N-space instantiations of the same engine are §4's subject.
  * `gidney25_coherentOracle_claim2_ledger_unified` — does not carry this bundle.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Shor.CFS.EHWeldedEndToEndUncond
import FormalRV.Shor.CFS.EHWiringPhiCharSumClose
import FormalRV.Shor.CFS.EHWeldedStateOverlap
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS.MaskVacuity

/-! ## §1. The bundle, named once

Every site below carries these four hypotheses verbatim; only the bound variable names differ. -/

/-- **`MaskBundle g h N ell m t W S`** — the four-hypothesis bundle carried by every affected
theorem, as a single `Prop` so the sites can be compared rather than eyeballed. -/
def MaskBundle (g h N ell m t W S : ℕ) : Prop :=
  0 < S ∧ 2 ≤ N ∧
    (∀ x y : ℕ, x < 2 ^ (ell + m) → y < 2 ^ ell → ehBIdeal g h N x y + W ≤ N / 2 ^ t) ∧
    S * (N / 2 ^ t) ≤ W

/-- **★ THE BUNDLE IS UNSATISFIABLE.**  Any theorem carrying it is true of nothing. -/
theorem maskBundle_false {g h N ell m t W S : ℕ} (hb : MaskBundle g h N ell m t W S) : False :=
  ehWelded_hypotheses_are_inconsistent g h N ell m t W S hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

/-- The bundle is inhabited by NO parameter choice whatsoever — the strongest form of the
statement, and the one a reader should quote. -/
theorem no_parameters_satisfy_maskBundle :
    ¬ ∃ g h N ell m t W S : ℕ, MaskBundle g h N ell m t W S := by
  rintro ⟨g, h, N, ell, m, t, W, S, hb⟩
  exact maskBundle_false hb

/-! ## §2. The affected sites

Each theorem below reproduces ONE site's hypotheses **verbatim, in that site's own variable
names**, and derives `False`.  A site is listed here if and only if its `#verify_clean`-gated
statement carries the bundle.

All seven are in the default build closure, so CI compiles a green gate on each of them today. -/

/-- **SITE 1 — `CFS.ehPhiUnit_A2_transfer_unconditional`**
(`EHWiringPhiCharSumClose.lean:1382`, gate `:1608`).

The theorem whose docstring calls it "THE A2 ADDITIVE ENDPOINT, UNCONDITIONAL … the A2 TERMINAL",
and which `claims.yaml` and the project memory recorded as the Gidney-2025 A2 achievement. -/
theorem site1_A2_transfer_unconditional_vacuous
    (g h N ell m t W S : ℕ)
    (hS : 0 < S) (hN : 2 ≤ N)
    (hfa : ∀ x y : ℕ, x < 2 ^ (ell + m) → y < 2 ^ ell →
      ehBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hmask : S * (N / 2 ^ t) ≤ W) : False :=
  maskBundle_false ⟨hS, hN, hfa, hmask⟩

/-- **SITE 2 — `CFS.ehPhiUnit_A2_transfer_of_phiGaussSum`** (`EHWiringPeakLaw.lean:585`, gate
`:825`).  This site does not state `2 ≤ N` explicitly; it is forced, so the bundle still applies
once `N ≥ 2` is available from the site's order hypotheses. -/
theorem site2_A2_transfer_of_phiGaussSum_vacuous
    (g h N ell m t W S : ℕ)
    (hS : 0 < S) (hN : 2 ≤ N)
    (hfa : ∀ x y : ℕ, x < 2 ^ (ell + m) → y < 2 ^ ell →
      ehBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hmask : S * (N / 2 ^ t) ≤ W) : False :=
  maskBundle_false ⟨hS, hN, hfa, hmask⟩

/-- **SITE 3 — `CFS.ehPhiUnit_A2_transfer_of_phiCharSum`** (`EHWiringPeakLaw.lean:646`, gate
`:834`). -/
theorem site3_A2_transfer_of_phiCharSum_vacuous
    (g h N ell m t W S : ℕ)
    (hS : 0 < S) (hN : 2 ≤ N)
    (hfa : ∀ x y : ℕ, x < 2 ^ (ell + m) → y < 2 ^ ell →
      ehBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hmask : S * (N / 2 ^ t) ≤ W) : False :=
  maskBundle_false ⟨hS, hN, hfa, hmask⟩

/-- **SITE 4 — `CFS.ehRealFullOverlap_hov_deficit`** (`EHPhysIdealTauState.lean:1609`, gate
`:1770`). -/
theorem site4_realFullOverlap_hov_deficit_vacuous
    (g h N ell m t W S : ℕ)
    (hS : 0 < S) (hN : 2 ≤ N)
    (hfa : ∀ x y : ℕ, x < 2 ^ (ell + m) → y < 2 ^ ell →
      ehBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hmask : S * (N / 2 ^ t) ≤ W) : False :=
  maskBundle_false ⟨hS, hN, hfa, hmask⟩

/-- **SITE 5 — `CFS.ehPhiUnit_A2_transfer_modulo_hid`** (`EHPhysIdealTauState.lean:2656`, gate
`:3245`). -/
theorem site5_A2_transfer_modulo_hid_vacuous
    (g h N ell m t W S : ℕ)
    (hS : 0 < S) (hN : 2 ≤ N)
    (hfa : ∀ x y : ℕ, x < 2 ^ (ell + m) → y < 2 ^ ell →
      ehBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hmask : S * (N / 2 ^ t) ≤ W) : False :=
  maskBundle_false ⟨hS, hN, hfa, hmask⟩

/-- **SITE 6 — `CFS.ehPhiUnit_A2_transfer_modulo_hid_bare`** (`EHPhysIdealTauState.lean:2925`,
gate `:3265`). -/
theorem site6_A2_transfer_modulo_hid_bare_vacuous
    (g h N ell m t W S : ℕ)
    (hS : 0 < S) (hN : 2 ≤ N)
    (hfa : ∀ x y : ℕ, x < 2 ^ (ell + m) → y < 2 ^ ell →
      ehBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hmask : S * (N / 2 ^ t) ≤ W) : False :=
  maskBundle_false ⟨hS, hN, hfa, hmask⟩

/-- **SITE 7 — `CFS.ehPhiUnit_A2_transfer_prime`** (`EHPhysIdealTauState.lean:3178`, gate
`:3270`). -/
theorem site7_A2_transfer_prime_vacuous
    (g h N ell m t W S : ℕ)
    (hS : 0 < S) (hN : 2 ≤ N)
    (hfa : ∀ x y : ℕ, x < 2 ^ (ell + m) → y < 2 ^ ell →
      ehBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hmask : S * (N / 2 ^ t) ≤ W) : False :=
  maskBundle_false ⟨hS, hN, hfa, hmask⟩

/-! ## §3. The REPAIRED shape, and its witness

The repair is to stop conflating the ambient dimension with the mask scale base.  Keep the scale
base `Q = N / 2^t` in `hmask`, but let the window fit in the ACCUMULATOR register `D`, which is
what `ehGlobalLinearDeficit_le` has always been parametric in and what the surrounding files
already bound `W` against (`hW : W ≤ 2 ^ (accBits + 1)`).

Unlike §1, this bundle is INHABITED, and §3 proves it rather than asserting it — which is the
whole discipline the sweep exists to install. -/

/-- **`MaskBundleFixed D g h N ell m t W S`** — the repaired bundle: the window fits the AMBIENT
register `D`, not the quotient `Q`. -/
def MaskBundleFixed (D g h N ell m t W S : ℕ) : Prop :=
  0 < S ∧ 2 ≤ N ∧
    (∀ x y : ℕ, x < 2 ^ (ell + m) → y < 2 ^ ell → ehBIdeal g h N x y + W ≤ D) ∧
    S * (N / 2 ^ t) ≤ W

/-- **★ THE REPAIRED BUNDLE IS SATISFIABLE.**  Witness: `N = 4`, `t = 1` (so `Q = 2`), `S = 1`,
`W = 2 = S·Q`, and ambient `D = 8 ≥ ehBIdeal + W`.  `ehBIdeal g h N x y < N` always, so the fit
holds with room to spare — exactly the situation the mis-instantiation destroyed. -/
theorem maskBundleFixed_satisfiable :
    ∃ D g h N ell m t W S : ℕ, MaskBundleFixed D g h N ell m t W S := by
  refine ⟨8, 1, 1, 4, 1, 1, 1, 2, 1, by norm_num, by norm_num, ?_, by norm_num⟩
  intro x y _ _
  have : ehBIdeal 1 1 4 x y < 4 := EHCfsTarget.ehCfsTarget_lt 1 1 4 x y (by norm_num)
  omega

/-- The repaired bundle is not merely satisfiable but satisfiable at EVERY modulus: given any
ambient register at least `N + W` wide, the fit holds unconditionally.  This is what makes the
repair usable at RSA scale rather than only at a toy witness. -/
theorem maskBundleFixed_of_ambient (g h N ell m t W S : ℕ)
    (hS : 0 < S) (hN : 2 ≤ N) (hmask : S * (N / 2 ^ t) ≤ W) :
    MaskBundleFixed (N + W) g h N ell m t W S := by
  refine ⟨hS, hN, ?_, hmask⟩
  intro x y _ _
  have : ehBIdeal g h N x y < N := EHCfsTarget.ehCfsTarget_lt g h N x y (by omega)
  omega

/-! ## §4. ★★★ THE N-SPACE FORM — four MORE gated sites, all in the default build

§1–§3 swept the quotient form (`D` and the scale both `Q = N / 2^t`).  The same engine is also
instantiated with `D` and the scale both at `N`, and that instantiation is carried by four
`#verify_clean`-gated theorems that the earlier sweep did not examine:

| declaration | file:line | gate |
|---|---|---|
| `ehWeldedLinearDeficit_canonical`               | `EHWeldedStateOverlap.lean:377`      | `:540` |
| `ehWeldedDirectPlusSemanticSuccess_legAWelded`  | `EHWeldedDirectPlusCapstone.lean:113`| `:338` |
| `ehWeldedCanonicalDeficit_le_of_legA`           | `EHWeldedDirectPlusCapstone.lean:179`| `:339` |
| `ehWeldedDirectPlusSemanticSuccess_transferOnly`| `EHWeldedDirectPlusCapstone.lean:243`| `:340` |

★ WHY THIS ONE IS SHARPER THAN §1.  In §1 the offending branch had to be reached through an
`∀ x y, x < 2^(ell+m) → …` guard.  Here the hypothesis is quantified over the CANONICAL INDEX TYPE
`Fin (2^(ℓ+m) * 2^ℓ)` directly, that type is nonempty for every `ℓ, m`, and
`ehCanonicalXY ℓ m ⟨0, _⟩ = (0, 0)` by computation.  So no side condition can dodge the branch:
the contradiction is available at the index `0` unconditionally.

★ AND THE REPAIR ALREADY EXISTS, one file away.  `EHQuotientLegA.ehWeldedLinearDeficit_canonical_ambient`
(`:60`, gated `:110`) is the same engine call with `D` free, and it ships with its own nonzero-base
non-vacuity witness (`ehWeldedLinearDeficit_ambient_nonvacuous`, `:88`) and a proof that it strictly
extends the collapsed form (`ehWeldedLinearDeficit_ambient_extends_quotient`, `:99`).  It was simply
never propagated to these four call sites.  §4.2 records the repaired N-space bundle in the same
shape as §3, so both forms now have a machine-checked target. -/

/-- **`NSpaceBundle g h N ell m W S`** — the N-space bundle, carried verbatim by all four sites
above.  Compare `MaskBundle`: the only difference is that the collapsed quantity is `N` rather
than `N / 2^t`. -/
def NSpaceBundle (g h N ell m W S : ℕ) : Prop :=
  0 < S ∧ 2 ≤ N ∧
    (∀ e : Fin (2 ^ (ell + m) * 2 ^ ell),
      EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ell m e).1 (ehCanonicalXY ell m e).2 + W ≤ N) ∧
    S * N ≤ W

/-- The canonical enumeration's index `0` is the exponent pair `(0, 0)`.  Both components reduce
definitionally (`0 % k` and `0 / k`), which is what makes §4 unconditional in `ℓ` and `m`. -/
theorem ehCanonicalXY_zero_fst (ell m : ℕ) (hpos : 0 < 2 ^ (ell + m) * 2 ^ ell) :
    (ehCanonicalXY ell m ⟨0, hpos⟩).1 = 0 :=
  Nat.zero_mod _

theorem ehCanonicalXY_zero_snd (ell m : ℕ) (hpos : 0 < 2 ^ (ell + m) * 2 ^ ell) :
    (ehCanonicalXY ell m ⟨0, hpos⟩).2 = 0 :=
  Nat.zero_div _

/-- The ideal target at the origin is `1` whenever the modulus is at least `2`. -/
theorem ehCfsTarget_zero_zero (g h N : ℕ) (hN : 2 ≤ N) :
    EHCfsTarget.ehCfsTarget g h N 0 0 = 1 := by
  show (g ^ 0 * h ^ 0) % N = 1
  simp only [pow_zero, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by omega)

/-- The ideal target at the canonical index `0` is `1` — the nonzero base that collides with the
mask condition. -/
theorem ehCfsTarget_canonical_zero (g h N ell m : ℕ) (hN : 2 ≤ N)
    (hpos : 0 < 2 ^ (ell + m) * 2 ^ ell) :
    EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ell m ⟨0, hpos⟩).1
      (ehCanonicalXY ell m ⟨0, hpos⟩).2 = 1 := by
  rw [ehCanonicalXY_zero_fst ell m hpos, ehCanonicalXY_zero_snd ell m hpos]
  exact ehCfsTarget_zero_zero g h N hN

/-- **★★★ THE N-SPACE BUNDLE IS UNSATISFIABLE.**  `1 + W ≤ N` from the window fit at index `0`,
and `N ≤ S·N ≤ W` from the mask condition, give `1 + W ≤ W`. -/
theorem nspaceBundle_false {g h N ell m W S : ℕ} (hb : NSpaceBundle g h N ell m W S) : False := by
  obtain ⟨hS, hN, hfit, hmask⟩ := hb
  have hpos : 0 < 2 ^ (ell + m) * 2 ^ ell := by positivity
  have h1 := hfit ⟨0, hpos⟩
  rw [ehCfsTarget_canonical_zero g h N ell m hN hpos] at h1
  have h2 : N ≤ S * N := Nat.le_mul_of_pos_left _ hS
  omega

/-- No parameter choice inhabits it — the form a reader should quote. -/
theorem no_parameters_satisfy_nspaceBundle :
    ¬ ∃ g h N ell m W S : ℕ, NSpaceBundle g h N ell m W S := by
  rintro ⟨g, h, N, ell, m, W, S, hb⟩
  exact nspaceBundle_false hb

/-! ### §4.1 The four sites, each with its bundle restated verbatim -/

/-- **N-SITE 1 — `CFS.ehWeldedLinearDeficit_canonical`** (`EHWeldedStateOverlap.lean:377`, gate
`:540`).  Hypotheses `hNge`, `hS`, `hmask`, `hfitI` copied from the declaration. -/
theorem nsite1_ehWeldedLinearDeficit_canonical_vacuous
    (g h N ell m W S : ℕ) (hNge : 2 ≤ N) (hS : 0 < S) (hmask : S * N ≤ W)
    (hfitI : ∀ e : Fin (2 ^ (ell + m) * 2 ^ ell),
      EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ell m e).1 (ehCanonicalXY ell m e).2 + W ≤ N) :
    False :=
  nspaceBundle_false ⟨hS, hNge, hfitI, hmask⟩

/-- **N-SITE 2 — `CFS.ehWeldedDirectPlusSemanticSuccess_legAWelded`**
(`EHWeldedDirectPlusCapstone.lean:113`, gate `:338`). -/
theorem nsite2_legAWelded_vacuous
    (g h N ell m W S : ℕ) (hNge : 2 ≤ N) (hS : 0 < S) (hmask : S * N ≤ W)
    (hfitI : ∀ e : Fin (2 ^ (ell + m) * 2 ^ ell),
      EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ell m e).1 (ehCanonicalXY ell m e).2 + W ≤ N) :
    False :=
  nspaceBundle_false ⟨hS, hNge, hfitI, hmask⟩

/-- **N-SITE 3 — `CFS.ehWeldedCanonicalDeficit_le_of_legA`**
(`EHWeldedDirectPlusCapstone.lean:179`, gate `:339`). -/
theorem nsite3_canonicalDeficit_le_of_legA_vacuous
    (g h N ell m W S : ℕ) (hNge : 2 ≤ N) (hS : 0 < S) (hmask : S * N ≤ W)
    (hfitI : ∀ e : Fin (2 ^ (ell + m) * 2 ^ ell),
      EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ell m e).1 (ehCanonicalXY ell m e).2 + W ≤ N) :
    False :=
  nspaceBundle_false ⟨hS, hNge, hfitI, hmask⟩

/-- **N-SITE 4 — `CFS.ehWeldedDirectPlusSemanticSuccess_transferOnly`**
(`EHWeldedDirectPlusCapstone.lean:243`, gate `:340`). -/
theorem nsite4_transferOnly_vacuous
    (g h N ell m W S : ℕ) (hNge : 2 ≤ N) (hS : 0 < S) (hmask : S * N ≤ W)
    (hfitI : ∀ e : Fin (2 ^ (ell + m) * 2 ^ ell),
      EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ell m e).1 (ehCanonicalXY ell m e).2 + W ≤ N) :
    False :=
  nspaceBundle_false ⟨hS, hNge, hfitI, hmask⟩

/-! ### §4.2 The repaired N-space shape, satisfiable at every modulus

Same decoupling as §3: the mask SCALE stays `N`, the window fits the AMBIENT register `D`. -/

/-- **`NSpaceBundleFixed D g h N ell m W S`** — the repaired N-space bundle. -/
def NSpaceBundleFixed (D g h N ell m W S : ℕ) : Prop :=
  0 < S ∧ 2 ≤ N ∧
    (∀ e : Fin (2 ^ (ell + m) * 2 ^ ell),
      EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ell m e).1 (ehCanonicalXY ell m e).2 + W ≤ D) ∧
    S * N ≤ W

/-- **★ THE REPAIRED N-SPACE BUNDLE HOLDS AT EVERY MODULUS**, given an ambient register at least
`N + W` wide.  `ehCfsTarget … < N` because it is a residue, so the fit has room to spare — which is
exactly what collapsing `D` onto `N` destroyed. -/
theorem nspaceBundleFixed_of_ambient (g h N ell m W S : ℕ)
    (hS : 0 < S) (hN : 2 ≤ N) (hmask : S * N ≤ W) :
    NSpaceBundleFixed (N + W) g h N ell m W S := by
  refine ⟨hS, hN, ?_, hmask⟩
  intro e
  have := EHCfsTarget.ehCfsTarget_lt g h N (ehCanonicalXY ell m e).1 (ehCanonicalXY ell m e).2
    (by omega)
  omega

/-- **★★ A NON-DEGENERATE WITNESS.**  `N = 15 = 3·5` — odd, composite, not a power of two — with
`S = 1`, `W = 15`, ambient `D = 30`.  The base at index `0` is genuinely `1`, i.e. exactly the
nonzero value that makes the collapsed form contradictory. -/
theorem nspaceBundleFixed_nonvacuous : NSpaceBundleFixed 30 2 2 15 0 0 15 1 :=
  nspaceBundleFixed_of_ambient 2 2 15 0 0 15 1 (by norm_num) (by norm_num) (by norm_num)

theorem nd_nspace_N_odd : (15 : ℕ) % 2 = 1 := by norm_num

theorem nd_nspace_N_composite : (15 : ℕ) = 3 * 5 ∧ 2 ≤ 3 ∧ 2 ≤ 5 := by norm_num

theorem nd_nspace_N_not_pow_two : ∀ k : ℕ, (15 : ℕ) ≠ 2 ^ k := by
  intro k hk
  match k with
  | 0 => simp at hk
  | (j + 1) =>
      have h2 : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (Nat.succ_ne_zero j)
      rw [← hk] at h2
      norm_num at h2

/-- **★ THE BASE AT THE OFFENDING INDEX IS NONZERO AT THE WITNESS.**  Without this the witness
would be compatible with the degenerate `base ≡ 0` reading under which even the collapsed bundle is
satisfiable — which is precisely why the defect survived review for so long. -/
theorem nd_nspace_base_nonzero (hpos : 0 < 2 ^ (0 + 0) * 2 ^ 0) :
    EHCfsTarget.ehCfsTarget 2 2 15 (ehCanonicalXY 0 0 ⟨0, hpos⟩).1
      (ehCanonicalXY 0 0 ⟨0, hpos⟩).2 = 1 :=
  ehCfsTarget_canonical_zero 2 2 15 0 0 (by norm_num) hpos

/-- ★ NEGATIVE CONTROL — the collapsed bundle at the SAME witness parameters is refuted, so §4 is
not proving `False` from something unrelated to the four sites. -/
theorem nspaceBundle_at_witness_false :
    ¬ NSpaceBundle 2 2 15 0 0 15 1 := nspaceBundle_false

end FormalRV.CFS.MaskVacuity

#verify_clean FormalRV.CFS.MaskVacuity.maskBundle_false
#verify_clean FormalRV.CFS.MaskVacuity.no_parameters_satisfy_maskBundle
#verify_clean FormalRV.CFS.MaskVacuity.site1_A2_transfer_unconditional_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.site2_A2_transfer_of_phiGaussSum_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.site3_A2_transfer_of_phiCharSum_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.site4_realFullOverlap_hov_deficit_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.site5_A2_transfer_modulo_hid_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.site6_A2_transfer_modulo_hid_bare_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.site7_A2_transfer_prime_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.maskBundleFixed_satisfiable
#verify_clean FormalRV.CFS.MaskVacuity.maskBundleFixed_of_ambient
-- §4 — the N-space form, four further gated sites in the default build
#verify_clean FormalRV.CFS.MaskVacuity.ehCanonicalXY_zero_fst
#verify_clean FormalRV.CFS.MaskVacuity.ehCanonicalXY_zero_snd
#verify_clean FormalRV.CFS.MaskVacuity.ehCfsTarget_canonical_zero
#verify_clean FormalRV.CFS.MaskVacuity.ehCfsTarget_zero_zero
#verify_clean FormalRV.CFS.MaskVacuity.nspaceBundle_false
#verify_clean FormalRV.CFS.MaskVacuity.no_parameters_satisfy_nspaceBundle
#verify_clean FormalRV.CFS.MaskVacuity.nsite1_ehWeldedLinearDeficit_canonical_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.nsite2_legAWelded_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.nsite3_canonicalDeficit_le_of_legA_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.nsite4_transferOnly_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.nspaceBundleFixed_of_ambient
#verify_clean FormalRV.CFS.MaskVacuity.nspaceBundleFixed_nonvacuous
#verify_clean FormalRV.CFS.MaskVacuity.nd_nspace_N_odd
#verify_clean FormalRV.CFS.MaskVacuity.nd_nspace_N_composite
#verify_clean FormalRV.CFS.MaskVacuity.nd_nspace_N_not_pow_two
#verify_clean FormalRV.CFS.MaskVacuity.nd_nspace_base_nonzero
#verify_clean FormalRV.CFS.MaskVacuity.nspaceBundle_at_witness_false
