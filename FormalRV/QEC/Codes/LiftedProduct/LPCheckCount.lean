import FormalRV.QEC.Instances
import FormalRV.QEC.Kernel.SyndromeLoad
import FormalRV.Verifier.ProofGate

/-!
# Check-row count of lifted-product codes

This module counts the parities that a lifted-product extraction round measures, `patchChecks` (the
rows of `hx ++ hz`). It is the counterpart of `rotatedSyndromeQubits_eq` for the rotated surface
code. Row-count lemmas for the protograph constructors (`liftMat_length`, `pKron_length`, …) give
the closed form `patchChecks_liftedProduct` for any seed `A` that is `rA × nA`, over any ring size.
On the four Cain–Xu codes it evaluates to 990 rows for `lpproc`, 1890 for `lp16`, 3150 for `lp20`
and 3822 for `lp24`.

Lifted-product checks are redundant, so these counts exceed the numbers `n − k` of independent
stabilizers (974, 1866, 3126, 3798) by 16 or 24 rows (`lpproc_rows_exceed_rank` and its siblings).
The decoder's input is the row count: a redundant check is still measured, sent over the readout
link and consumed by the decoder. A decoder load computed from `n − k` is too small, by 0.6% to 1.6%
on these codes.
-/

namespace FormalRV.QEC.Codes.LiftedProduct.LPCheckCount

open FormalRV.QEC
open FormalRV.QEC.Algebraic
open FormalRV.QEC.Instances
open FormalRV.QEC.Kernel.SyndromeLoad

/-! ## §1. Row counts of the protograph constructors. -/

/-- Lifting replaces each polynomial row by `ℓ` GF(2) rows. -/
theorem liftMat_length (ℓ : Nat) (A : List (List Circ)) :
    (liftMat ℓ A).length = A.length * ℓ := by
  induction A with
  | nil => simp [liftMat]
  | cons r rest ih =>
      unfold liftMat at ih ⊢
      rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
          List.length_cons]
      have hs : (rest.length + 1) * ℓ = rest.length * ℓ + ℓ := Nat.succ_mul _ _
      omega

/-- The Kronecker product of protographs multiplies row counts. -/
theorem pKron_length (ℓ : Nat) (A B : List (List Circ)) :
    (pKron ℓ A B).length = A.length * B.length := by
  induction A with
  | nil => simp [pKron]
  | cons r rest ih =>
      unfold pKron at ih ⊢
      rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
      have hs : (rest.length + 1) * B.length = rest.length * B.length + B.length :=
        Nat.succ_mul _ _
      omega

/-- `pIdent n` is `n × n`. -/
@[simp] theorem pIdent_length (n : Nat) : (pIdent n).length = n := by
  simp [pIdent]

/-- `A†` has one row per column of `A`. -/
@[simp] theorem pDagger_length (ℓ : Nat) (A : List (List Circ)) :
    (pDagger ℓ A).length = (A.headD []).length := by
  simp [pDagger]

/-- Horizontal concatenation is a `zipWith`, so it keeps the shorter row count. -/
@[simp] theorem pHcat_length (L R : List (List Circ)) :
    (pHcat L R).length = min L.length R.length := by
  simp [pHcat]

/-! ## §2. The check count of any lifted product. -/

/-- **A lifted product measures `2·rA·nA·ℓ` parities per round.**

`hx` and `hz` each contribute `rA·nA·ℓ`.  Hypotheses say only that the seed `A` is genuinely
`rA × nA`; no property of the ring, the circulants or the code's distance is used. -/
theorem patchChecks_liftedProduct (ℓ rA nA : Nat) (A : List (List Circ))
    (hrows : A.length = rA) (hcols : (A.headD []).length = nA) :
    patchChecks (liftedProduct ℓ A rA nA) = 2 * (rA * nA * ℓ) := by
  unfold patchChecks liftedProduct
  simp only [liftMat_length, pHcat_length, pKron_length, pIdent_length, pDagger_length,
             hrows, hcols]
  -- hx rows: min (rA * nA) (rA * nA);  hz rows: min (nA * rA) (nA * rA)
  rw [Nat.mul_comm nA rA]
  simp
  omega

/-- The two axes carry the same number of checks — an `X`/`Z` asymmetry would mean the seed was not
square-completed, and the decoder's two halves would differ in size. -/
theorem lp_axes_balanced (ℓ rA nA : Nat) (A : List (List Circ))
    (hrows : A.length = rA) (hcols : (A.headD []).length = nA) :
    (liftedProduct ℓ A rA nA).hx.length = (liftedProduct ℓ A rA nA).hz.length := by
  unfold liftedProduct
  simp only [liftMat_length, pHcat_length, pKron_length, pIdent_length, pDagger_length,
             hrows, hcols]
  rw [Nat.mul_comm nA rA]

/-! ## §3. The four shipped Cain–Xu codes.

`decide` here is on a closed term — the seeds are literals — so no parameter is bound.  The
counts are read off `§2`, not recomputed, so the kernel never builds a 990 × 1122 matrix. -/

theorem lpproc_seed_shape : A_lpproc.length = 3 ∧ (A_lpproc.headD []).length = 5 := by
  constructor <;> rfl

theorem lp16_seed_shape : A_lp16.length = 3 ∧ (A_lp16.headD []).length = 7 := by
  constructor <;> rfl

theorem lp20_seed_shape : A_lp20.length = 3 ∧ (A_lp20.headD []).length = 7 := by
  constructor <;> rfl

theorem lp24_seed_shape : A_lp24.length = 3 ∧ (A_lp24.headD []).length = 7 := by
  constructor <;> rfl

/-- **The processing block measures 990 parities per round** — against a declared 974. -/
theorem patchChecks_lpproc : patchChecks lpproc = 990 := by
  obtain ⟨hr, hc⟩ := lpproc_seed_shape
  rw [show lpproc = liftedProduct 33 A_lpproc 3 5 from rfl,
      patchChecks_liftedProduct 33 3 5 A_lpproc hr hc]

theorem patchChecks_lp16 : patchChecks lp16 = 1890 := by
  obtain ⟨hr, hc⟩ := lp16_seed_shape
  rw [show lp16 = liftedProduct 45 A_lp16 3 7 from rfl,
      patchChecks_liftedProduct 45 3 7 A_lp16 hr hc]

theorem patchChecks_lp20 : patchChecks lp20 = 3150 := by
  obtain ⟨hr, hc⟩ := lp20_seed_shape
  rw [show lp20 = liftedProduct 75 A_lp20 3 7 from rfl,
      patchChecks_liftedProduct 75 3 7 A_lp20 hr hc]

theorem patchChecks_lp24 : patchChecks lp24 = 3822 := by
  obtain ⟨hr, hc⟩ := lp24_seed_shape
  rw [show lp24 = liftedProduct 91 A_lp24 3 7 from rfl,
      patchChecks_liftedProduct 91 3 7 A_lp24 hr hc]

/-! ## §4. The row count exceeds the rank -/

/-- The extraction of `lpproc`, a `[[1122, 148]]` code with `n − k = 974`, measures 990 parities. A
decoder load computed from `n − k` misses 16 parities per block per round. -/
theorem lpproc_rows_exceed_rank : patchChecks lpproc = 974 + 16 := by
  rw [patchChecks_lpproc]

theorem lp16_rows_exceed_rank : patchChecks lp16 = 1866 + 24 := by
  rw [patchChecks_lp16]

theorem lp20_rows_exceed_rank : patchChecks lp20 = 3126 + 24 := by
  rw [patchChecks_lp20]

theorem lp24_rows_exceed_rank : patchChecks lp24 = 3798 + 24 := by
  rw [patchChecks_lp24]

/-- **And the count is not a constant of the family** — it moves with the ring size, so a model
that hardcoded one block's figure would be wrong on the other three. -/
theorem lp_count_varies :
    patchChecks lpproc < patchChecks lp16
      ∧ patchChecks lp16 < patchChecks lp20
      ∧ patchChecks lp20 < patchChecks lp24 := by
  rw [patchChecks_lpproc, patchChecks_lp16, patchChecks_lp20, patchChecks_lp24]
  exact ⟨by omega, by omega, by omega⟩

/-! ## §5. The gate. -/

#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.liftMat_length
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.pKron_length
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.pIdent_length
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.pDagger_length
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.pHcat_length
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.patchChecks_liftedProduct
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.lp_axes_balanced
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.patchChecks_lpproc
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.patchChecks_lp16
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.patchChecks_lp20
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.patchChecks_lp24
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.lpproc_rows_exceed_rank
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.lp16_rows_exceed_rank
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.lp20_rows_exceed_rank
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.lp24_rows_exceed_rank
#verify_clean FormalRV.QEC.Codes.LiftedProduct.LPCheckCount.lp_count_varies

end FormalRV.QEC.Codes.LiftedProduct.LPCheckCount
