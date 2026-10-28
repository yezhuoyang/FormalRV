import FormalRV.QEC.Instances
import FormalRV.QEC.Kernel.SyndromeLoad
import FormalRV.Verifier.ProofGate

/-!
# Check-row count of lifted-product codes and of the four shipped Cain–Xu codes

This module counts the parities a lifted-product extraction round measures, `patchChecks` (the rows
of `hx ++ hz`), as the counterpart of `rotatedSyndromeQubits_eq` for the rotated surface code. It
proves row-count lemmas for the protograph constructors (`liftMat_length`, `pKron_length`, …) and
the closed form `patchChecks_liftedProduct` for any well-formed seed, then evaluates it on the
shipped codes: 990 rows for `lpproc`, 1890 for `lp16`, 3150 for `lp20` and 3822 for `lp24`.
Because lifted-product checks are redundant, these exceed the independent-generator counts `n − k`
(974, 1866, 3126, 3798) that the presets declare as `checks_per_block` by 16 or 24 rows
(`lpproc_rows_exceed_rank`, …, `lp_count_varies`). Every theorem is `#verify_clean`-gated.

## Rows against rank

Both numbers are meaningful. `n − k` is the number of independent stabilizers, the right count for
logical qubits. `|hx| + |hz|` is the number of parities the extraction measures, the right count for
the decoder's input: a redundant check is still measured, shipped over the readout link and consumed
by the decoder (in qLDPC codes the redundancy is what single-shot and meta-check decoding use). A
preset declaring `n − k` therefore under-declares the decoder's input, by 1.6% on the processing
block and 1.3% on the memory blocks.

## Generality

§1 and §2 hold for `liftedProduct` of an arbitrary seed `A` over an arbitrary ring size, with no
Cain–Xu constant; the only hypotheses are that `A` is `rA × nA` (its row count and its first row's
length). §3 instantiates at the four shipped codes.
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

/-- `A†` has one row per COLUMN of `A`. -/
@[simp] theorem pDagger_length (ℓ : Nat) (A : List (List Circ)) :
    (pDagger ℓ A).length = (A.headD []).length := by
  simp [pDagger]

/-- Horizontal concatenation is a `zipWith`, so it keeps the shorter row count. -/
@[simp] theorem pHcat_length (L R : List (List Circ)) :
    (pHcat L R).length = min L.length R.length := by
  simp [pHcat]

/-! ## §2. The check count of any lifted product. -/

/-- **A LIFTED PRODUCT MEASURES `2·rA·nA·ℓ` PARITIES PER ROUND.**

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
  simp [Nat.min_self]
  omega

/-- The two axes carry the SAME number of checks — an `X`/`Z` asymmetry would mean the seed was not
square-completed, and the decoder's two halves would differ in size. -/
theorem lp_axes_balanced (ℓ rA nA : Nat) (A : List (List Circ))
    (hrows : A.length = rA) (hcols : (A.headD []).length = nA) :
    (liftedProduct ℓ A rA nA).hx.length = (liftedProduct ℓ A rA nA).hz.length := by
  unfold liftedProduct
  simp only [liftMat_length, pHcat_length, pKron_length, pIdent_length, pDagger_length,
             hrows, hcols]
  rw [Nat.mul_comm nA rA]

/-! ## §3. The four shipped Cain–Xu codes.

`decide` here is on a CLOSED term — the seeds are literals — so no parameter is bound.  The
counts are read off `§2`, not recomputed, so the kernel never builds a 990 × 1122 matrix. -/

theorem lpproc_seed_shape : A_lpproc.length = 3 ∧ (A_lpproc.headD []).length = 5 := by
  constructor <;> rfl

theorem lp16_seed_shape : A_lp16.length = 3 ∧ (A_lp16.headD []).length = 7 := by
  constructor <;> rfl

theorem lp20_seed_shape : A_lp20.length = 3 ∧ (A_lp20.headD []).length = 7 := by
  constructor <;> rfl

theorem lp24_seed_shape : A_lp24.length = 3 ∧ (A_lp24.headD []).length = 7 := by
  constructor <;> rfl

/-- **THE PROCESSING BLOCK MEASURES 990 PARITIES PER ROUND** — against a declared 974. -/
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

/-! ## §4. The defect, as a theorem.

The shipped presets declare `checks_per_block = n − k`.  These say what the extraction actually
measures.  They differ, and the direction is an UNDER-declaration of the decoder's input. -/

/-- **THE ROW COUNT EXCEEDS THE RANK — the decoder is fed more than `n − k` bits.**

`lpproc` is `[[1122, 148]]`, so `n − k = 974`; the extraction measures 990.  A model that prices the
decoder on `n − k` under-charges by 16 parities per block per round. -/
theorem lpproc_rows_exceed_rank : patchChecks lpproc = 974 + 16 := by
  rw [patchChecks_lpproc]

theorem lp16_rows_exceed_rank : patchChecks lp16 = 1866 + 24 := by
  rw [patchChecks_lp16]

theorem lp20_rows_exceed_rank : patchChecks lp20 = 3126 + 24 := by
  rw [patchChecks_lp20]

theorem lp24_rows_exceed_rank : patchChecks lp24 = 3798 + 24 := by
  rw [patchChecks_lp24]

/-- **AND THE COUNT IS NOT A CONSTANT OF THE FAMILY** — it moves with the ring size, so a model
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
