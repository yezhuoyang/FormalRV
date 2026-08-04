/-
  FormalRV.QEC.Codes.LiftedProduct.LPStabilizerWeight
  ───────────────────────────────────────────────────
  **★★★★★★ A PROVED PROPERTY OF CAIN–XU'S REAL LP CODES, AT FULL SIZE.**

  The paper (arXiv:2603.28627, Extended Data Table `tab:all_codes`) gives a **stabilizer weight**
  column: `8` for the `3×5` processor seed, `10` for the `3×7` memory seeds.  It is not decoration.
  §A of the paper ties it to "how many entangling gates are needed for stabilizer measurements", and
  Appendix `app:surgery` charges the operation zone by the physical weight of the operators being
  measured — so this is the number a surgery gadget's ancilla cost is billed against.

  This file proves it, for the real codes, at their real sizes:

      lpproc = [[1122, 148]]   every stabilizer has weight exactly 8
      lp24   = [[5278, 1480]]  every stabilizer has weight exactly 10

  ## ★★★★★ HOW — AND WHY IT IS NOT A `decide` AT CODE SCALE

  A direct `decide` would have to evaluate `1911 × 5278` booleans for `lp24`.  It is out of reach,
  and `native_decide` is forbidden by the verifier.  `LPCssCondition` §10–§11 removes the need for
  either, in two steps:

  1. **A lifted row is a concatenation of `ℓ`-wide circulant rows**, so its GF(2) weight is the SUM
     of its per-ring-column weights (`liftRow_weight`).  Each of those is `1` for a monomial and `0`
     for zero (`circulant_row_weight_monomial` / `_nil`) — both ∀-`ℓ`, ∀-seed.
  2. Hence the weight of EVERY stabilizer equals the number of non-zero entries in ONE RING ROW
     (`liftMat_row_weight_of_ringRowsUniform`).

  And the ring matrix of a `3×7` seed is **`21 × 58` whatever `ℓ` is**.  So the residual computation
  is a `decide` on a 21×58 table of tiny exponent lists, not on 1911×5278 booleans.  `lp16`, `lp20`
  and `lp24` differ ONLY in `ℓ` (45 / 75 / 91) and therefore share one ring shape and one argument;
  the 2610, 4350 and 5278 GF(2) columns never appear in the proof.

  ⚠ **THE `decide`s BELOW ARE CLOSED INSTANCES, AND THEY ARE NOT FREE.**  The `lp24` pair costs
  ≈ 47 s each of kernel reduction; `lpproc` is ≈ 8 s.  That is the honest price of the last step and
  it is recorded here rather than discovered in CI.  `lp16` and `lp20` are deliberately NOT
  instantiated: they add ~70 s of build time to restate a fact whose proof is identical in shape,
  and `LPCssCondition.liftMat_row_weight_of_ringRowsUniform` is available to anyone who wants them.

  ⚠ **WHAT THIS IS NOT.**  It is not the CSS condition (`LPOverlapEven`, still open), not the
  distance (an unverified decoder-search upper bound in the paper), and not a gadget.  It is one
  paper-quoted structural number, proved on the real objects at real scale.

  No `sorry`, no `axiom`, no `native_decide`.  `decide` only on closed instances.
-/
import FormalRV.QEC.LPCssCondition
import FormalRV.QEC.Instances
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Codes.LP.Weight

open FormalRV.QEC.Algebraic
open FormalRV.QEC.Instances

set_option maxRecDepth 1000000

/-! ## §1. The processor code `lp_20^{3,5} = [[1122, 148, ≤20]]`, stabilizer weight 8. -/

/-- The `X`-checks of the processor block, as a ring matrix: `15 × 34`, independent of `ℓ`. -/
def procHx : List (List Circ) :=
  pHcat (pKron 33 A_lpproc (pIdent 5)) (pKron 33 (pIdent 3) (pDagger 33 A_lpproc))

/-- The `Z`-checks of the processor block. -/
def procHz : List (List Circ) :=
  pHcat (pKron 33 (pIdent 5) A_lpproc) (pKron 33 (pDagger 33 A_lpproc) (pIdent 3))

/-- **★★★★★ EVERY `X`-STABILIZER OF THE `[[1122, 148]]` PROCESSOR CODE HAS WEIGHT 8.** -/
theorem lpproc_hx_weight : ∀ row ∈ liftMat 33 procHx, row.countP id = 8 :=
  liftMat_row_weight_of_ringRowsUniform 33 8 procHx (by decide)

/-- **★★★★★ …and every `Z`-stabilizer likewise.** -/
theorem lpproc_hz_weight : ∀ row ∈ liftMat 33 procHz, row.countP id = 8 :=
  liftMat_row_weight_of_ringRowsUniform 33 8 procHz (by decide)

/-- The ring matrices really are the code's, so §1 is about `lpproc` and not a lookalike. -/
theorem lpproc_hx_is_procHx : lpproc.hx = liftMat 33 procHx := rfl
theorem lpproc_hz_is_procHz : lpproc.hz = liftMat 33 procHz := rfl

/-- **★★★★★★ THE STATEMENT, ON THE CODE ITSELF.** -/
theorem lpproc_stabilizer_weight :
    (∀ row ∈ lpproc.hx, row.countP id = 8) ∧ (∀ row ∈ lpproc.hz, row.countP id = 8) := by
  refine ⟨?_, ?_⟩
  · rw [lpproc_hx_is_procHx]; exact lpproc_hx_weight
  · rw [lpproc_hz_is_procHz]; exact lpproc_hz_weight

/-! ## §2. The large memory code `lp_24^{3,7} = [[5278, 1480, ≤24]]`, stabilizer weight 10.

⚠ `n = 5278` and there are `1911` checks of each type.  Nothing below touches either number: the
`decide` runs on `procHx`'s `3×7` analogue, `21 × 58`. -/

/-- The `X`-checks of the large memory block, as a ring matrix: `21 × 58`, independent of `ℓ`. -/
def memHx : List (List Circ) :=
  pHcat (pKron 91 A_lp24 (pIdent 7)) (pKron 91 (pIdent 3) (pDagger 91 A_lp24))

/-- The `Z`-checks of the large memory block. -/
def memHz : List (List Circ) :=
  pHcat (pKron 91 (pIdent 7) A_lp24) (pKron 91 (pDagger 91 A_lp24) (pIdent 3))

/-- **★★★★★★ EVERY `X`-STABILIZER OF THE `[[5278, 1480]]` MEMORY CODE HAS WEIGHT 10.** -/
theorem lp24_hx_weight : ∀ row ∈ liftMat 91 memHx, row.countP id = 10 :=
  liftMat_row_weight_of_ringRowsUniform 91 10 memHx (by decide)

/-- **★★★★★★ …and every `Z`-stabilizer likewise.** -/
theorem lp24_hz_weight : ∀ row ∈ liftMat 91 memHz, row.countP id = 10 :=
  liftMat_row_weight_of_ringRowsUniform 91 10 memHz (by decide)

theorem lp24_hx_is_memHx : lp24.hx = liftMat 91 memHx := rfl
theorem lp24_hz_is_memHz : lp24.hz = liftMat 91 memHz := rfl

/-- **★★★★★★ THE STATEMENT, ON THE CODE ITSELF — 1 911 CHECKS OVER 5 278 QUBITS.** -/
theorem lp24_stabilizer_weight :
    (∀ row ∈ lp24.hx, row.countP id = 10) ∧ (∀ row ∈ lp24.hz, row.countP id = 10) := by
  refine ⟨?_, ?_⟩
  · rw [lp24_hx_is_memHx]; exact lp24_hx_weight
  · rw [lp24_hz_is_memHz]; exact lp24_hz_weight

/-! ## §3. ⚠ THE NEGATIVE CONTROL — the weight claim is not vacuous.

`liftMat_row_weight_of_ringRowsUniform` would prove anything if `ringRowsUniform` were satisfiable
at every `w`.  It is not: the weight is pinned, and `9` is refused for the same code. -/

theorem lp24_weight_is_not_nine : ringRowsUniform 91 9 memHx = false := by decide

/-! ## §4. THE GATE. -/

#verify_clean lpproc_hx_weight
#verify_clean lpproc_hz_weight
#verify_clean lpproc_hx_is_procHx
#verify_clean lpproc_hz_is_procHz
#verify_clean lpproc_stabilizer_weight
#verify_clean lp24_hx_weight
#verify_clean lp24_hz_weight
#verify_clean lp24_hx_is_memHx
#verify_clean lp24_hz_is_memHz
#verify_clean lp24_stabilizer_weight
#verify_clean lp24_weight_is_not_nine

end FormalRV.QEC.Codes.LP.Weight
