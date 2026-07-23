/-
  FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNormAt — Round 70 (Deliverable E support): the VARIABLE-WIDTH
  (`At`) analogue of `EHTwoBaseFoldNorm`'s exp-superposition normalization.  Proves
  `pmNorm (foldIdealStateAt …) ≤ 1` (both the `t = 0` physical input and any `t`), the two `pmNorm ≤ 1`
  side-conditions the measured good-outcome transfer consumes.

  A direct port of `EHTwoBaseFoldNorm` (fixed `(2^wE)^numExpWin` → variable `2^Le`, `eBaseDefault/expTopIdx →
  eBaseDefaultV/expTopIdxV`), rebuilt on `cosetBandStateTwoAt_normalized` + `cosetBandStateTwoAt_eq_kron` +
  the generic `expBasis_orth` / `normSq_sum_apply_orth`.  The At layer indexes the exponent superposition by
  `Fin (2^Le)` directly, so NO `(2^wE)^numExpWin = 2^(numExpWin·wE)` cardinality cast is needed.

  Kernel-clean; no `sorry`/`native_decide`/new axioms.  Resource counting remains forbidden.  Coherent ideal
  QFT scope only.  `numWin * wM = bits` remains the multiplication-window exactness assumption.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceFoldAt
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldNorm
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNormAt

open FormalRV.Framework (normSq_sum_apply_orth)
open FormalRV.SQIRPort (kron_vec_inner_split)
open FormalRV.Shor.CosetBornWeight (bornWeightOn)
open FormalRV.Shor.Approx (pmNorm)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (expBasis)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm (expBasis_orth)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (mulResidueV)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (foldIdealStateAt mulResidueV_lt)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt
  (cosetBandStateTwoAt cosetBandStateTwoExpSuperRAt cosetBandStateTwoAt_normalized
   cosetBandStateTwoAt_eq_kron dataBandStateTwoAt expTopIdxV)

/-- **★★ The two-coset exponent-superposition summands are ORTHONORMAL across the exponent `e`** (At layer).
    Diagonal (`e = e'`): total Born mass `1` (`cosetBandStateTwoAt_normalized`).  Off-diagonal: the exponent
    registers `|e⟩`, `|e'⟩` are orthogonal, so the kron inner product factors (`kron_vec_inner_split`) through
    the vanishing exponent factor (`expBasis_orth`). -/
theorem cosetBandStateTwoAt_orth (wEmax wM bits numWin Le N cm : Nat) (R : ℕ → ℕ)
    (hbits : numWin * wM = bits) (hN : 0 < N)
    (hfit : ∀ ee, R ee + (2 ^ cm - 1) * N < 2 ^ bits)
    (e e' : Nat) (he : e < 2 ^ Le) (he' : e' < 2 ^ Le) :
    (∑ y : Fin (2 ^ expTopIdxV wEmax wM bits numWin Le),
        starRingEnd ℂ (cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 (R e') e' y 0)
          * cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 (R e) e y 0)
      = if e = e' then 1 else 0 := by
  by_cases hee : e = e'
  · subst hee
    rw [if_pos rfl]
    have hnorm := cosetBandStateTwoAt_normalized wEmax wM bits numWin Le N cm 0 (R e) e hbits hN
      (by have := hfit e; omega) (hfit e)
    have hconv : (∑ y : Fin (2 ^ expTopIdxV wEmax wM bits numWin Le),
          starRingEnd ℂ (cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 (R e) e y 0)
            * cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 (R e) e y 0)
        = ((bornWeightOn (cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 (R e) e)
              Finset.univ : ℝ) : ℂ) := by
      unfold bornWeightOn
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun y _ => Complex.normSq_eq_conj_mul_self.symm)
    rw [hconv, hnorm, Complex.ofReal_one]
  · rw [if_neg hee, cosetBandStateTwoAt_eq_kron, cosetBandStateTwoAt_eq_kron]
    have hsplit := kron_vec_inner_split
      (dataBandStateTwoAt wEmax wM bits numWin Le N cm 0 (R e) e (fun v => v))
      (dataBandStateTwoAt wEmax wM bits numWin Le N cm 0 (R e') e' (fun v => v))
      (expBasis Le e) (expBasis Le e')
    rw [expBasis_orth Le e e' he he', if_neg hee, mul_zero] at hsplit
    exact hsplit

/-- **★★★ The exp-superposition NORMALIZATION** (At layer): `pmNorm² = ∑ₑ‖c e‖²` (the summand states are
    orthonormal across `e`, Parseval via `normSq_sum_apply_orth`). -/
theorem pmNorm_cosetBandStateTwoExpSuperRAt_sq (wEmax wM bits numWin Le N cm : Nat)
    (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hbits : numWin * wM = bits) (hN : 0 < N)
    (hfit : ∀ ee, R ee + (2 ^ cm - 1) * N < 2 ^ bits) :
    pmNorm (cosetBandStateTwoExpSuperRAt wEmax wM bits numWin Le N cm R c) ^ 2
      = ∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e) := by
  have hpt : ∀ y : Fin (2 ^ expTopIdxV wEmax wM bits numWin Le),
      (cosetBandStateTwoExpSuperRAt wEmax wM bits numWin Le N cm R c) y 0
        = ∑ j : Fin (2 ^ Le),
            c j.val * (cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 (R j.val) j.val) y 0 := by
    intro y
    unfold cosetBandStateTwoExpSuperRAt
    rw [Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range
        (fun e => (c e • cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 (R e) e) y 0)]
    exact Finset.sum_congr rfl (fun j _ => by rw [Matrix.smul_apply, smul_eq_mul])
  unfold pmNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _))]
  simp_rw [hpt]
  rw [normSq_sum_apply_orth
      (fun j : Fin (2 ^ Le) =>
        cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 (R j.val) j.val)
      (fun j j' => by
        rw [cosetBandStateTwoAt_orth wEmax wM bits numWin Le N cm R hbits hN hfit j.val j'.val
              j.isLt j'.isLt]
        simp only [Fin.val_eq_val])
      (fun j => c j.val)]
  exact Fin.sum_univ_eq_sum_range (fun e => Complex.normSq (c e)) _

/-- **★★★ The fold ideal state at ANY pass `t` is `ℓ²`-normalized** (At layer) whenever the coefficient mass is
    `≤ 1`.  `foldIdealStateAt … t` IS the exp superposition with per-branch residue `mulResidueV … t`
    (bounded `< N` by `mulResidueV_lt`, so the fit holds under the resource budget);
    `pmNorm_cosetBandStateTwoExpSuperRAt_sq` gives `pmNorm² = ∑ₑ‖c e‖² ≤ 1`. -/
theorem pmNorm_foldIdealStateAt_le (wEmax wM bits numWin Le N cm : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (t : Nat) (hbits : numWin * wM = bits) (hN : 0 < N) (hN1 : 1 < N)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hnorm : (∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e)) ≤ 1) :
    pmNorm (foldIdealStateAt wEmax wM bits numWin Le N cm w gSchedule c t) ≤ 1 := by
  have hfit : ∀ ee, mulResidueV w gSchedule N ee t + (2 ^ cm - 1) * N < 2 ^ bits := fun ee => by
    have := mulResidueV_lt w gSchedule N ee t hN1; omega
  have hsq := pmNorm_cosetBandStateTwoExpSuperRAt_sq wEmax wM bits numWin Le N cm
    (fun e => mulResidueV w gSchedule N e t) c hbits hN hfit
  unfold foldIdealStateAt
  have hle1 : pmNorm (cosetBandStateTwoExpSuperRAt wEmax wM bits numWin Le N cm
      (fun e => mulResidueV w gSchedule N e t) c) ^ 2 ≤ 1 := by rw [hsq]; exact hnorm
  nlinarith [hle1, sq_nonneg (pmNorm (cosetBandStateTwoExpSuperRAt wEmax wM bits numWin Le N cm
      (fun e => mulResidueV w gSchedule N e t) c) - 1)]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNormAt.cosetBandStateTwoAt_orth
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNormAt.pmNorm_cosetBandStateTwoExpSuperRAt_sq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNormAt.pmNorm_foldIdealStateAt_le

end FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNormAt
