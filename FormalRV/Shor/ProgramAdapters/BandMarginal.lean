/-
  FormalRV.Shor.ProgramAdapters.BandMarginal
  ═══════════════════════════════════════════
  ★★★★★ **THE OFFSET-BAND MARGINAL — the shared fix for a defect found at THREE layers in one day.**

  ## The defect, and why it kept recurring

  `partialMeasDensity m_dim x ρ = ∑ y, ρ ⟨x * (full_dim / m_dim) + y⟩ ⟨…⟩`
  (`Shor/MeasuredQPE.lean:74-96`) places the outcome `x` in the **HIGH-ORDER index bits**.  And
  `pad_u dim n M = (Iₙ (2^n) ⊗ₖ M) ⊗ₖ Iₙ (2^(dim-n-1))` (`GateMatricesAndPadding.lean:253-260`) gives
  wire `n` place value `2^(dim-n-1)`, so **wire 0 is the MSB** and the high-order index bits are the
  LOW-NUMBERED wires.

  ⇒ `partialMeasDensity (2^k) x ρ` always reads wires `[0, k)`.  If the register you actually want is
  anywhere else, it reads the wrong thing — silently, with no type error, and `#verify_clean` cannot
  see it.  Three live instances, all found 2026-07-31:

  1. `RecycledEHInterleavedTier4.recycledGoodMassOf` — reads `[0, kctrl)` = the WORK register, while the
     ~3n exponent records sit at `[recBaseFF, recBaseFF + nWin·wEmax)`, the TOP wires.
  2. `RecycledBandDefect.recordFibreIndex` — my own partial repair.  It fixes only the `lo = D - k`
     case, i.e. records at the very top; it cannot express a band in the MIDDLE.
  3. `CircProgramSeam.progOutcomeDist` (`:60-63`) — reads `[0, kctrl)`, which at `fullEnvG` is
     `pBase = 0`, the PRODUCT register.  The frozen program's exponent records are at `recBase = 500`.
     So the program seam has been comparing the product register against an exponent-outcome
     probability.

  All three are the same bug.  This module states the general object once so it cannot recur.

  ## What is here

  `bandIndex D lo k x hi rest` — the flat index whose wire band `[lo, lo+k)` reads `x`, with `hi` the
  wires above it and `rest` the wires below.  `partialMeasDensityAt` sums the density diagonal over
  `hi` and `rest`.  §3 proves the band is load-bearing — different `lo` sums different entries of `ρ`.

  ⚠ HONEST GAPS, recorded rather than papered over:
  * §2 proves only the INDEX-VALUE equality at `lo = 0` (`bandIndex_zero`), NOT the functional
    equality `partialMeasDensityAt D 0 k hfit x ρ = partialMeasDensity (2^k) x.val ρ`.  Two obstacles:
    the two sums range over only-propositionally-equal types (`Fin (2^D / 2^k)` vs `Fin (2^(D-0-k))`),
    and `partialMeasDensity` is guarded by a `dif` on `m_dim ∣ full_dim ∧ x < m_dim` that nothing here
    discharges.  ⇒ A caller CANNOT yet rewrite `progOutcomeDist` into `progRecordDist` at `lo = 0`;
    "nothing is orphaned" is not established.  **STILL OPEN.**
  * ⚠⚠ **CLOSED by §4 (2026-08-01).**  This slot used to read "`partialMeasDensityAt` carries NO
    theorems — not `bandIndex` injectivity in `(hi, rest)`, not the total-mass identity."  Both now
    exist: `bandPack_bijective` and `partialMeasDensityAt_sum_eq_diag_sum` /
    `partialMeasDensityAt_sum_eq_trace`, ∀ `D lo k` and ∀ `ρ`.
  * ⚠ WHAT §4 STILL DOES NOT GIVE, and §5 proves it does not: **normalization**.  The marginal sums
    to `(trace ρ).re`, which is neither `1` nor non-negative in general
    (`band_marginal_is_not_yet_a_distribution`).  The Born side-conditions `0 ≤ P x` and `∑ P ≤ 1`
    that the Ekerå–Håstad routes require are SEPARATE and UNDISCHARGED; they need a positivity
    hypothesis on `ρ`, which this module deliberately does not assume.  `Matrix.PosSemidef` is not in
    this module's import closure and `PosSemidef`/`IsHermitian` have 0 uses under `FormalRV/` — but
    both exist in Mathlib, so that is an import away, not new mathematics.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.MeasuredQPE
import Mathlib.LinearAlgebra.Matrix.PosDef
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.BandMarginal

open FormalRV.Framework
open FormalRV.Shor.MeasuredQPE (partialMeasDensity)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE OFFSET-BAND INDEX

Wire `w` of a `D`-wire register carries place value `2^(D-1-w)`.  So the band `[lo, lo+k)` occupies the
index bits `[D-lo-k, D-lo)`, and a flat index splits as

    idx = hi · 2^(D-lo)  +  x · 2^(D-lo-k)  +  rest

with `hi < 2^lo` the wires ABOVE the band, `x < 2^k` the band itself, `rest < 2^(D-lo-k)` below. -/

/-- The flat index whose wire band `[lo, lo+k)` carries `x`. -/
def bandIndex (D lo k : Nat) (hfit : lo + k ≤ D)
    (x : Fin (2 ^ k)) (hi : Fin (2 ^ lo)) (rest : Fin (2 ^ (D - lo - k))) : Fin (2 ^ D) :=
  ⟨hi.val * 2 ^ (D - lo) + x.val * 2 ^ (D - lo - k) + rest.val, by
    have hr : k + (D - lo - k) = D - lo := by omega
    have hd : lo + (D - lo) = D := by omega
    calc hi.val * 2 ^ (D - lo) + x.val * 2 ^ (D - lo - k) + rest.val
        < hi.val * 2 ^ (D - lo) + x.val * 2 ^ (D - lo - k) + 2 ^ (D - lo - k) := by
          have := rest.isLt; omega
      _ = hi.val * 2 ^ (D - lo) + (x.val + 1) * 2 ^ (D - lo - k) := by ring
      _ ≤ hi.val * 2 ^ (D - lo) + 2 ^ k * 2 ^ (D - lo - k) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ x.isLt) _
      _ = hi.val * 2 ^ (D - lo) + 2 ^ (D - lo) := by rw [← pow_add, hr]
      _ = (hi.val + 1) * 2 ^ (D - lo) := by ring
      _ ≤ 2 ^ lo * 2 ^ (D - lo) := Nat.mul_le_mul_right _ hi.isLt
      _ = 2 ^ D := by rw [← pow_add, hd]⟩

/-- **The band index really does carry `x` in the band** — extracting bits `[D-lo-k, D-lo)` returns `x`.
    Without this, "reads the band" would be an assertion about a name rather than about the index. -/
theorem bandIndex_recovers (D lo k : Nat) (hfit : lo + k ≤ D)
    (x : Fin (2 ^ k)) (hi : Fin (2 ^ lo)) (rest : Fin (2 ^ (D - lo - k))) :
    (bandIndex D lo k hfit x hi rest).val / 2 ^ (D - lo - k) % 2 ^ k = x.val := by
  show (hi.val * 2 ^ (D - lo) + x.val * 2 ^ (D - lo - k) + rest.val)
      / 2 ^ (D - lo - k) % 2 ^ k = x.val
  -- `2^(D-lo) = 2^k · 2^(D-lo-k)`, so the whole index is `2^(D-lo-k) · (hi·2^k + x) + rest`.
  have hpow : (2 : ℕ) ^ (D - lo) = 2 ^ k * 2 ^ (D - lo - k) := by
    rw [← pow_add]; congr 1; omega
  have hsplit : hi.val * 2 ^ (D - lo) + x.val * 2 ^ (D - lo - k) + rest.val
      = 2 ^ (D - lo - k) * (hi.val * 2 ^ k + x.val) + rest.val := by
    rw [hpow]; ring
  rw [hsplit, Nat.mul_add_div (Nat.two_pow_pos (D - lo - k)),
      Nat.div_eq_of_lt rest.isLt, Nat.add_zero,
      Nat.add_comm (hi.val * 2 ^ k) x.val, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt x.isLt

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.bandIndex_recovers

/-- **The offset-band Born marginal.**  The density diagonal summed over everything outside the band
    `[lo, lo+k)`, at band value `x`.  `partialMeasDensity` is the `lo = 0` case (§2). -/
def partialMeasDensityAt (D lo k : Nat) (hfit : lo + k ≤ D)
    (x : Fin (2 ^ k)) (ρ : Matrix (Fin (2 ^ D)) (Fin (2 ^ D)) ℂ) : ℝ :=
  ∑ hi : Fin (2 ^ lo), ∑ rest : Fin (2 ^ (D - lo - k)),
    (ρ (bandIndex D lo k hfit x hi rest) (bandIndex D lo k hfit x hi rest)).re

/-! ## §2. IT GENERALISES THE EXISTING MARGINAL

At `lo = 0` the `hi` sum is over `Fin 1` and `bandIndex` collapses to `x * 2^(D-k) + rest` — exactly
`partialMeasDensity`'s index.  So every existing use is the `lo = 0` instance and nothing is orphaned. -/

/-- **`lo = 0` reproduces the old index.** -/
theorem bandIndex_zero (D k : Nat) (hfit : 0 + k ≤ D)
    (x : Fin (2 ^ k)) (hi : Fin (2 ^ 0)) (rest : Fin (2 ^ (D - 0 - k))) :
    (bandIndex D 0 k hfit x hi rest).val = x.val * 2 ^ (D - k) + rest.val := by
  show hi.val * 2 ^ (D - 0) + x.val * 2 ^ (D - 0 - k) + rest.val = _
  have h0 : hi.val = 0 := Nat.lt_one_iff.mp (by simpa using hi.isLt)
  simp [h0]

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.bandIndex_zero

/-! ## §3. THE BAND IS LOAD-BEARING

A repair that changed nothing would be worse than none.  §3 exhibits two bands of the SAME width over
the SAME register that select DIFFERENT flat indices — so `partialMeasDensityAt` at different `lo` is
genuinely a different observable, and the three defects above are real. -/

/-- ⚠★★★★ **DIFFERENT BAND, DIFFERENT INDEX.**  At `D = 2`, band width `k = 1`, value `x = 1`:
    reading the TOP wire (`lo = 0`) selects flat index `2`, reading the BOTTOM wire (`lo = 1`) selects
    flat index `1`.  So which wires a marginal reads is not a naming question. -/
theorem band_offset_changes_the_index :
    (bandIndex 2 0 1 (by norm_num) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩).val = 2
      ∧ (bandIndex 2 1 1 (by norm_num) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩).val = 1 := by
  constructor <;> · show _ * _ + _ * _ + _ = _; norm_num

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.band_offset_changes_the_index

/-- ⚠★★★★★ **THE TWO BANDS SUM DIFFERENT ENTRIES OF ρ — a concrete index, named.**

⚠ An earlier draft of this control was `¬ (∀ (f : Fin 2 → ℝ) (i j : Fin 2), f i = f j)` — a fact about
arbitrary functions that mentioned no band, no index and no marginal, and would have stayed provable
if this entire module were deleted.  That is the `guard-oracle-must-not-restate-input` failure mode,
and it is replaced here.

At `D = 2`, band width `k = 1`, band value `x = 1`: flat index `2` **is** a summand of the `lo = 0`
marginal and is **never** a summand of the `lo = 1` marginal (whose summands are all odd).  Since
`partialMeasDensityAt` is exactly the sum of `ρ` over its summand indices, the two are different
functionals of `ρ`.

⚠ SCOPE: this is stated at the SUMMAND-INDEX level.  The fully-evaluated functional disagreement
(`∃ ρ, partialMeasDensityAt … 0 … ρ ≠ partialMeasDensityAt … 1 … ρ`) is TRUE and elementary — take the
matrix unit at `(2,2)`, giving `1` versus `0` — but `Fin.sum_univ_*` will not fire through the
unreduced `2 ^ 0` / `2 ^ (2-0-1)` index types, and forcing it is numeral plumbing rather than
mathematics.  Recorded as a gap, not papered over. -/
theorem two_bands_sum_different_entries :
    (bandIndex 2 0 1 (by norm_num) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩).val = 2
      ∧ ∀ (hi : Fin (2 ^ 1)) (rest : Fin (2 ^ (2 - 1 - 1))),
          (bandIndex 2 1 1 (by norm_num) ⟨1, by norm_num⟩ hi rest).val ≠ 2 := by
  refine ⟨by show _ * _ + _ * _ + _ = _; norm_num, ?_⟩
  intro hi rest
  show hi.val * 2 ^ (2 - 1) + 1 * 2 ^ (2 - 1 - 1) + rest.val ≠ 2
  have hr : rest.val = 0 := Nat.lt_one_iff.mp (by simpa using rest.isLt)
  simp only [hr]
  omega

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.two_bands_sum_different_entries

/-! ## §4. ★★★★★ THE BAND DECOMPOSITION IS A BIJECTION — the total-mass identity

§3 shows that DIFFERENT bands read different entries.  What it does not show — and what the header
above names as an open gap (`:42-44`) — is that a SINGLE band's marginal is a **partition** of the
diagonal rather than a double count.  Until that is proved, `∑ x, partialMeasDensityAt …` need not be
the trace at all, and the Born side-conditions both Ekerå–Håstad routes demand of a circuit
(`0 ≤ P x` and `∑ P ≤ 1`, `EHResourceSeparatingMass.lean:300-312`) cannot even be *stated* about an
offset band.

§4 closes it.  `bandIndex` is inverted componentwise by three recovery lemmas (`x` was already done in
§1); that gives injectivity; a cardinality count upgrades it to a bijection onto `Fin (2 ^ D)`; and
`Fintype.sum_bijective` turns the triple sum into the sum over the whole index set.

⚠ SCOPE, stated before the theorems rather than after.  This is a **reindexing** result.  It says the
band marginal partitions the diagonal — it does NOT say the marginal is a probability distribution.
`§5`'s controls pin both halves of that gap: the total mass is `(trace ρ).re`, which is unconstrained
without positivity, and this repo has **no** positive-semidefiniteness vocabulary at all.  So
`0 ≤ P x` and `∑ P ≤ 1` remain separate, undischarged obligations. -/

/-- `rest` is the LOW bits: the band index reduced mod `2 ^ (D - lo - k)` returns it. -/
theorem bandIndex_recovers_rest (D lo k : Nat) (hfit : lo + k ≤ D)
    (x : Fin (2 ^ k)) (hi : Fin (2 ^ lo)) (rest : Fin (2 ^ (D - lo - k))) :
    (bandIndex D lo k hfit x hi rest).val % 2 ^ (D - lo - k) = rest.val := by
  show (hi.val * 2 ^ (D - lo) + x.val * 2 ^ (D - lo - k) + rest.val) % 2 ^ (D - lo - k) = rest.val
  have hpow : (2 : ℕ) ^ (D - lo) = 2 ^ k * 2 ^ (D - lo - k) := by
    rw [← pow_add]; congr 1; omega
  have hsplit : hi.val * 2 ^ (D - lo) + x.val * 2 ^ (D - lo - k) + rest.val
      = 2 ^ (D - lo - k) * (hi.val * 2 ^ k + x.val) + rest.val := by
    rw [hpow]; ring
  rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt rest.isLt]

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.bandIndex_recovers_rest

/-- The part of the index strictly below the band is smaller than the band's place value.  This is
    what makes `hi` recoverable by a single division, and it is exactly the bound `bandIndex`'s own
    well-formedness proof establishes for the top of the range. -/
theorem below_band_lt (D lo k : Nat) (hfit : lo + k ≤ D)
    (x : Fin (2 ^ k)) (rest : Fin (2 ^ (D - lo - k))) :
    x.val * 2 ^ (D - lo - k) + rest.val < 2 ^ (D - lo) := by
  have hr : k + (D - lo - k) = D - lo := by omega
  calc x.val * 2 ^ (D - lo - k) + rest.val
      < x.val * 2 ^ (D - lo - k) + 2 ^ (D - lo - k) := by have := rest.isLt; omega
    _ = (x.val + 1) * 2 ^ (D - lo - k) := by ring
    _ ≤ 2 ^ k * 2 ^ (D - lo - k) := Nat.mul_le_mul_right _ x.isLt
    _ = 2 ^ (D - lo) := by rw [← pow_add, hr]

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.below_band_lt

/-- `hi` is the HIGH bits: the band index divided by `2 ^ (D - lo)` returns it. -/
theorem bandIndex_recovers_hi (D lo k : Nat) (hfit : lo + k ≤ D)
    (x : Fin (2 ^ k)) (hi : Fin (2 ^ lo)) (rest : Fin (2 ^ (D - lo - k))) :
    (bandIndex D lo k hfit x hi rest).val / 2 ^ (D - lo) = hi.val := by
  show (hi.val * 2 ^ (D - lo) + x.val * 2 ^ (D - lo - k) + rest.val) / 2 ^ (D - lo) = hi.val
  have hre : hi.val * 2 ^ (D - lo) + x.val * 2 ^ (D - lo - k) + rest.val
      = 2 ^ (D - lo) * hi.val + (x.val * 2 ^ (D - lo - k) + rest.val) := by ring
  rw [hre, Nat.mul_add_div (Nat.two_pow_pos (D - lo)),
      Nat.div_eq_of_lt (below_band_lt D lo k hfit x rest), Nat.add_zero]

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.bandIndex_recovers_hi

/-- The band decomposition, uncurried — the map whose bijectivity is the content of §4. -/
def bandPack (D lo k : Nat) (hfit : lo + k ≤ D)
    (p : Fin (2 ^ k) × Fin (2 ^ lo) × Fin (2 ^ (D - lo - k))) : Fin (2 ^ D) :=
  bandIndex D lo k hfit p.1 p.2.1 p.2.2

/-- **★★★★ THE BAND DECOMPOSITION IS INJECTIVE** — so summing over `(hi, rest)` at each band value
    visits each flat index AT MOST once.  Each component is recovered by its own arithmetic:
    `x` by `bandIndex_recovers`, `rest` by a mod, `hi` by a div. -/
theorem bandPack_injective (D lo k : Nat) (hfit : lo + k ≤ D) :
    Function.Injective (bandPack D lo k hfit) := by
  rintro ⟨x₁, hi₁, rest₁⟩ ⟨x₂, hi₂, rest₂⟩ h
  have hv : (bandIndex D lo k hfit x₁ hi₁ rest₁).val
      = (bandIndex D lo k hfit x₂ hi₂ rest₂).val := congrArg Fin.val h
  have hx : x₁.val = x₂.val := by
    rw [← bandIndex_recovers D lo k hfit x₁ hi₁ rest₁,
        ← bandIndex_recovers D lo k hfit x₂ hi₂ rest₂, hv]
  have hr : rest₁.val = rest₂.val := by
    rw [← bandIndex_recovers_rest D lo k hfit x₁ hi₁ rest₁,
        ← bandIndex_recovers_rest D lo k hfit x₂ hi₂ rest₂, hv]
  have hh : hi₁.val = hi₂.val := by
    rw [← bandIndex_recovers_hi D lo k hfit x₁ hi₁ rest₁,
        ← bandIndex_recovers_hi D lo k hfit x₂ hi₂ rest₂, hv]
  simp only [Prod.mk.injEq]
  exact ⟨Fin.ext hx, Fin.ext hh, Fin.ext hr⟩

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.bandPack_injective

/-- **★★★★★ …AND SURJECTIVE, hence a BIJECTION.**  Injectivity plus `2^k · 2^lo · 2^(D-lo-k) = 2^D`
    — which is exactly where the hypothesis `hfit : lo + k ≤ D` is spent. -/
theorem bandPack_bijective (D lo k : Nat) (hfit : lo + k ≤ D) :
    Function.Bijective (bandPack D lo k hfit) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨bandPack_injective D lo k hfit, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [← pow_add, ← pow_add]
  congr 1
  omega

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.bandPack_bijective

/-- **★★★★★★ THE TOTAL-MASS IDENTITY.**  Summing the offset-band marginal over every band value
    recovers the ENTIRE density diagonal — at every device width `D`, every band offset `lo`, every
    band width `k`, and for EVERY `ρ`.  No positivity, no normalization, no circuit.

    This is the fact that makes `partialMeasDensityAt` a marginal rather than an arbitrary sum: the
    band partitions the index set, so no diagonal entry is counted twice or missed. -/
theorem partialMeasDensityAt_sum_eq_diag_sum (D lo k : Nat) (hfit : lo + k ≤ D)
    (ρ : Matrix (Fin (2 ^ D)) (Fin (2 ^ D)) ℂ) :
    (∑ x : Fin (2 ^ k), partialMeasDensityAt D lo k hfit x ρ)
      = ∑ i : Fin (2 ^ D), (ρ i i).re := by
  rw [← Fintype.sum_bijective (bandPack D lo k hfit) (bandPack_bijective D lo k hfit)
        (fun p => (ρ (bandPack D lo k hfit p) (bandPack D lo k hfit p)).re)
        (fun i => (ρ i i).re) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, partialMeasDensityAt, bandPack]

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.partialMeasDensityAt_sum_eq_diag_sum

/-- …and in `Matrix.trace` form, which is the shape a Born argument consumes. -/
theorem partialMeasDensityAt_sum_eq_trace (D lo k : Nat) (hfit : lo + k ≤ D)
    (ρ : Matrix (Fin (2 ^ D)) (Fin (2 ^ D)) ℂ) :
    (∑ x : Fin (2 ^ k), partialMeasDensityAt D lo k hfit x ρ) = (Matrix.trace ρ).re := by
  rw [partialMeasDensityAt_sum_eq_diag_sum]
  simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.partialMeasDensityAt_sum_eq_trace

/-! ## §5. ⚠ CONTROLS — attributable to §4's content, in the same increment

Two controls, each aimed at a specific way §4 could be misread.  Neither restates its input: both
mention `partialMeasDensityAt` and would fail if §4's theorem were replaced by a generic reindex or
read as a normalization result. -/

/-- ⚠★★★★★ **CONTROL 1 — THE `hi` SUM IS LOAD-BEARING, so §4 is about the OFFSET band.**

The mistake anyone carries over from the `lo = 0` case is to sum only over the wires BELOW the band
and forget `hi`.  At `D = 2, lo = 1, k = 1` with `ρ = 1`, that truncated sum is `2` while the true
total is `4`.  So `partialMeasDensityAt_sum_eq_diag_sum` genuinely depends on summing the wires
ABOVE the band — it is not a repackaging of the pre-existing `lo = 0` structure, which is exactly the
defect this module exists to fix. -/
theorem hi_sum_is_load_bearing :
    (∑ x : Fin (2 ^ 1), ∑ rest : Fin (2 ^ (2 - 1 - 1)),
        ((1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
            (bandIndex 2 1 1 (by norm_num) x ⟨0, by norm_num⟩ rest)
            (bandIndex 2 1 1 (by norm_num) x ⟨0, by norm_num⟩ rest)).re) = 2
      ∧ (∑ x : Fin (2 ^ 1), partialMeasDensityAt 2 1 1 (by norm_num) x
            (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)) = 4 := by
  refine ⟨?_, ?_⟩
  · simp [Matrix.one_apply_eq]
  · rw [partialMeasDensityAt_sum_eq_diag_sum]; simp [Matrix.one_apply_eq]

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.hi_sum_is_load_bearing

/-- …hence the truncated sum is genuinely a DIFFERENT functional — `2 ≠ 4`. -/
theorem hi_sum_truncation_differs :
    (∑ x : Fin (2 ^ 1), ∑ rest : Fin (2 ^ (2 - 1 - 1)),
        ((1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
            (bandIndex 2 1 1 (by norm_num) x ⟨0, by norm_num⟩ rest)
            (bandIndex 2 1 1 (by norm_num) x ⟨0, by norm_num⟩ rest)).re)
      ≠ (∑ x : Fin (2 ^ 1), partialMeasDensityAt 2 1 1 (by norm_num) x
            (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)) := by
  rw [hi_sum_is_load_bearing.1, hi_sum_is_load_bearing.2]
  norm_num

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.hi_sum_truncation_differs

/-- ⚠★★★★★ **CONTROL 2 — §4 IS NOT A NORMALIZATION RESULT.**

`partialMeasDensityAt_sum_eq_trace` says the band marginal sums to `(trace ρ).re`.  It says nothing
about that number being `1`, or about the individual terms being non-negative — and both Ekerå–Håstad
routes demand exactly those two facts of a circuit (`0 ≤ P x`, `∑ P ≤ 1`;
`EHResourceSeparatingMass.lean:300-312`).

Here are the two counterexamples, on the same band: `ρ = 1` has total mass `4 > 1`, and `ρ = -1` has
total mass `< 0` with a strictly negative marginal at a band value.  ⇒ **`0 ≤ P x` and `∑ P ≤ 1`
remain SEPARATE, UNDISCHARGED obligations**, and no amount of further reindexing supplies them —
they need a POSITIVITY hypothesis on `ρ`, which is extra input, not a consequence of §4.

⚠ PRECISE STATUS of that hypothesis, since the difference matters: `Matrix.PosSemidef` is an
**unknown constant in this module's import closure** (measured, not assumed), and `PosSemidef` /
`IsHermitian` have **0 occurrences anywhere under `FormalRV/`**.  So the repo has never used this
vocabulary — but it does exist in Mathlib, so the cost of stating `0 ≤ P x` is an import plus a
hypothesis, NOT new mathematics.  Do not read this control as "positivity is unreachable".

Stated so nobody quotes §4 as "the frozen program's band marginal is a probability distribution". -/
theorem band_marginal_is_not_yet_a_distribution :
    (1 : ℝ) < (∑ x : Fin (2 ^ 1), partialMeasDensityAt 2 1 1 (by norm_num) x
        (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ))
    ∧ (∑ x : Fin (2 ^ 1), partialMeasDensityAt 2 1 1 (by norm_num) x
        (-1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)) < 0
    ∧ partialMeasDensityAt 2 1 1 (by norm_num) ⟨0, by norm_num⟩
        (-1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [partialMeasDensityAt_sum_eq_diag_sum]; simp [Matrix.one_apply_eq]
  · rw [partialMeasDensityAt_sum_eq_diag_sum]; simp [Matrix.one_apply_eq]
  · simp [partialMeasDensityAt, Matrix.one_apply_eq]

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.band_marginal_is_not_yet_a_distribution

/-! ## §6. ★★★★★★ POSITIVITY — the band marginal IS a sub-distribution

§5's control shows the total-mass identity alone does NOT make the marginal a probability: there is a
`ρ` with mass `4` and a strictly negative marginal.  What was missing was a hypothesis on `ρ`, and
this repo had no vocabulary for one — `PosSemidef` had **zero** occurrences under `FormalRV/`.

§6 supplies it.  `Matrix.PosSemidef` comes from `Mathlib.LinearAlgebra.Matrix.PosDef`; over `ℂ` it
needs the SCOPED order instance `open scoped ComplexOrder`, without which `PartialOrder ℂ` does not
synthesise and the statement will not even elaborate.  (Measured: that failure is the first thing one
hits.)

⇒ With positivity, each band value's marginal is `≥ 0` and `≤ (trace ρ).re`.  Together with §4's
total-mass identity that is exactly the interface both Ekerå–Håstad routes demand of a circuit
(`0 ≤ P x`, `∑ P ≤ 1` once `trace ρ = 1`). -/

open scoped ComplexOrder

/-- **★★★★★ EACH BAND VALUE'S MARGINAL IS NON-NEGATIVE**, for a positive-semidefinite `ρ`.

    The diagonal of a PSD matrix is non-negative (`Matrix.PosSemidef.diag_nonneg`), and over `ℂ`
    `0 ≤ z` unfolds through `Complex.le_def` to `0 ≤ z.re`; the marginal is a sum of such entries. -/
theorem partialMeasDensityAt_nonneg (D lo k : Nat) (hfit : lo + k ≤ D)
    (x : Fin (2 ^ k)) (ρ : Matrix (Fin (2 ^ D)) (Fin (2 ^ D)) ℂ) (h : ρ.PosSemidef) :
    0 ≤ partialMeasDensityAt D lo k hfit x ρ := by
  refine Finset.sum_nonneg (fun hi _ => Finset.sum_nonneg (fun rest _ => ?_))
  have h2 : (0 : ℂ) ≤ ρ (bandIndex D lo k hfit x hi rest) (bandIndex D lo k hfit x hi rest) :=
    h.diag_nonneg
  simpa using (Complex.le_def.mp h2).1

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.partialMeasDensityAt_nonneg

/-- **★★★★★★ …AND IS BOUNDED BY THE TOTAL MASS** — so the band marginal is a genuine
    SUB-DISTRIBUTION: `0 ≤ P x ≤ (trace ρ).re`, and `∑ x, P x = (trace ρ).re` exactly (§4).

    ⇒ At `trace ρ = 1` this is `0 ≤ P x ≤ 1` with `∑ P = 1`: a probability distribution over the
    band's outcomes. That is the object the Ekerå–Håstad analyses consume. -/
theorem partialMeasDensityAt_le_trace (D lo k : Nat) (hfit : lo + k ≤ D)
    (x : Fin (2 ^ k)) (ρ : Matrix (Fin (2 ^ D)) (Fin (2 ^ D)) ℂ) (h : ρ.PosSemidef) :
    partialMeasDensityAt D lo k hfit x ρ ≤ (Matrix.trace ρ).re := by
  rw [← partialMeasDensityAt_sum_eq_trace D lo k hfit ρ]
  exact Finset.single_le_sum
    (fun y _ => partialMeasDensityAt_nonneg D lo k hfit y ρ h) (Finset.mem_univ x)

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.partialMeasDensityAt_le_trace

/-- ⚠★★★★★ **CONTROL — POSITIVITY IS THE LOAD-BEARING HYPOTHESIS, NOT DECORATION.**

    `band_marginal_is_not_yet_a_distribution` (§5) exhibits `ρ = -1`, for which a band marginal is
    strictly negative.  So §6's conclusion genuinely fails without `h : ρ.PosSemidef`, and the
    hypothesis is not one the statement shape hands out for free.

    ⚠ And the witness is attributable: `-1` is not PSD precisely because its diagonal is negative,
    which is the exact step §6 uses. -/
theorem positivity_hypothesis_is_load_bearing :
    ¬ ((-1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ).PosSemidef) := by
  intro h
  have h2 : (0 : ℂ) ≤ (-1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) ⟨0, by norm_num⟩
      ⟨0, by norm_num⟩ := h.diag_nonneg
  have h3 : (0 : ℝ) ≤ ((-1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) ⟨0, by norm_num⟩
      ⟨0, by norm_num⟩).re := by simpa using (Complex.le_def.mp h2).1
  rw [show ((-1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩)
      = (-1 : ℂ) from by simp [Matrix.one_apply_eq]] at h3
  norm_num at h3

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.positivity_hypothesis_is_load_bearing

/-! ## §7. ⚠⚠★★★★★★ THE BOUNDARY — a SUB-DISTRIBUTION CARRIES NO PER-OUTCOME FLOOR

§6 gives the Born interface: `0 ≤ P x ≤ (trace ρ).re` with `∑ P = (trace ρ).re`.  Both Ekerå–Håstad
routes need MORE than that — Route A needs a per-outcome FLOOR,
`∀ j ∈ goodOutcomes, c · 2^(-(ℓ+m+2)) ≤ P j` (`EHResourceSeparatingMass.lean:300-312` and
`EHFlatLadderEndToEnd.lean:203-209`).

⚠⚠ **SCOPE, CORRECTED AFTER AN ADVERSARIAL AUDIT.**  An earlier version of this header said §7
"proves the Ekerå–Håstad floor cannot be reached from the Born interface".  **That was an
over-extrapolation.**  What §7 proves is:

    no positive constant lower-bounds the band marginal at EVERY outcome,

whereas the EH obligation is a floor on a FILTERED subset — `∀ j ∈ goodOutcomes ℓ m d, … ≤ P j`
(`EHFlatLadderEndToEnd.lean:203-205`).  Refuting a uniform floor does NOT refute a floor on a
designated good set: §7's own witness, a point mass at `x = 0`, would SATISFY such a floor if the
good set were `{0}`.  The theorem also names no EH object — no `goodOutcomes`, no
`composedGoodMeasProb`, no frozen program — and is pinned at `D = 2, lo = 0, k = 1`, while the EH
floor is parameter-dependent (`2^(-(ℓ+m+2))`).  It would remain true if the entire GE2021 stack were
deleted.

⇒ **What §7 IS:** a control showing the §6 interface alone carries no uniform per-outcome floor —
the motivation for expecting a floor to come from the value layer, not a proof of it.  Establishing
the EH claim would need a witness placing sub-floor mass on a member of `goodOutcomes` at the EH
parameters, which is NOT done here.  Stated so §6 is never quoted as progress toward the floor, and
so §7 is never quoted as an impossibility result about Ekerå–Håstad. -/

/-- The pure state `|0…0⟩⟨0…0⟩` on two wires, as `A * Aᴴ` so positivity is one lemma. -/
def basisZeroCol : Matrix (Fin (2 ^ 2)) (Fin 1) ℂ := fun i _ => if i = 0 then 1 else 0

/-- ⚠⚠★★★★★★ **POSITIVITY + NORMALISATION DO NOT IMPLY ANY PER-OUTCOME FLOOR.**

    No positive constant is a lower bound for the band marginal at every outcome, over all legitimate
    states — witnessed by a pure basis state whose marginal vanishes off one outcome. -/
theorem no_per_outcome_floor_from_subdistribution :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (ρ : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ),
        ρ.PosSemidef → Matrix.trace ρ = 1 →
        ∀ x : Fin (2 ^ 1), c ≤ partialMeasDensityAt 2 0 1 (by norm_num) x ρ := by
  rintro ⟨c, hc, hfloor⟩
  set ρ : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
    basisZeroCol * basisZeroCol.conjTranspose with hρdef
  have hpsd : ρ.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose basisZeroCol
  have htr : Matrix.trace ρ = 1 := by
    simp [hρdef, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, basisZeroCol,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  -- the marginal VANISHES at the outcome `x = 1`
  have hzero : partialMeasDensityAt 2 0 1 (by norm_num) ⟨1, by norm_num⟩ ρ = 0 := by
    simp [partialMeasDensityAt, bandIndex, hρdef, Matrix.mul_apply, basisZeroCol,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  have := hfloor ρ hpsd htr ⟨1, by norm_num⟩
  rw [hzero] at this
  linarith

#verify_clean FormalRV.Shor.ProgramAdapters.BandMarginal.no_per_outcome_floor_from_subdistribution

end

end FormalRV.Shor.ProgramAdapters.BandMarginal
