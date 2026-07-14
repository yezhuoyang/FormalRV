/-
  FormalRV.Shor.CFS.EHTwoRegNormalization — the INPUT-STATE NORMALIZATION of the welded Ekerå–Håstad
  period-finding circuit, closing the raw two-register `(j,k)` Born marginal into a genuine probability
  distribution (total mass `= 1`).

  The seed `s` of `selectTruncSeedInput … (x+2^nx·y) s` is encoded (via `adder_input_F`) in the
  `(accBits+1)`-bit Gidney target accumulator, so distinct seeds collide once `s ≥ 2^(accBits+1)`.  Hence
  every `= 1` result here carries the EXPLICIT FIT `W ≤ 2^(accBits+1)` (mask seeds `s < W`); WITHOUT it the
  input state need not be normalized.

  Contents:
    • `selectTruncSeedInput_seed_decode` — the seed's Gidney target register decodes to `s % 2^(accBits+1)`
      (reuses `adder_input_F_target` + `gidney_target_val_eq_sum_when_bits_match`).
    • `selectTruncSeedInput_funbool_inj` — under the fit, the basis index `funbool_to_nat … (seed …)` is
      injective in `(x,y,s)` (recover `e` via `decodeExp`/`selectTruncSeedInput_decode`, split via base-`2^nx`
      uniqueness; recover `s` via the seed decoder).
    • `ehPeriodFindingCircuitBR_uniform_input_normSq` — the uniform `(x,y,s)` input state has squared norm
      `∑_{x,y} ‖amp(x+2^nx·y)‖²` (Parseval on the distinct seed indices via `basis_sum_normSq_weighted`; the
      `s`-sum collapses the `1/√W`).
    • `ehPeriodFindingCircuitBR_postIQFT_normSq_one` / `ehPeriodFindingCircuitBR_rawTwoReg_marginal_total_eq_one`
      — under `0 < W`, `W ≤ 2^(accBits+1)`, and `∑_{x,y} ‖amp(x+2^nx·y)‖² = 1`, the post-circuit state is a
      UNIT vector and the raw `(j,k)` Born marginal SUMS TO 1 (a genuine probability distribution) on the
      ACTUAL welded circuit.

  NO masked/exact fibre identification, NO Assumption-2, NO `EkeraSuccess` — only normalization of the actual
  welded Born marginal.  No `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.EHTwoRegBornMarginal

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Framework (funbool_to_nat funbool_to_nat_lt funbool_to_nat_testBit basis_vector f_to_vec)
open scoped BigOperators

/-! ## §1. The seed's Gidney target register decodes to `s`. -/

/-- **★ Seed `s`-decoder.**  The Gidney target register `{target_idx i : i < accBits+1}` of the seed input
    holds exactly the bits of `s`, so `gidney_target_val` decodes it to `s % 2^(accBits+1)`.  Reuses
    `adder_input_F_target` (the accumulator's target bits are `s.testBit`) +
    `gidney_target_val_eq_sum_when_bits_match`. -/
theorem selectTruncSeedInput_seed_decode (accBits w bits numWin numP m e s : Nat) :
    gidney_target_val (accBits + 1)
        (selectTruncSeedInput accBits w bits numWin numP m e s) = s % 2 ^ (accBits + 1) := by
  apply gidney_target_val_eq_sum_when_bits_match (accBits + 1) s
  intro i hi
  have htgt : target_idx i < accSpan accBits := by
    simp only [target_idx, accSpan, loBase, adder_n_qubits]; omega
  have hacc : accSpan accBits ≤ gidney25Dim accBits w bits numWin numP := by
    simp only [gidney25Dim]; exact Nat.le_add_right _ _
  simp only [selectTruncSeedInput, gidney25Input]
  rw [if_pos (by omega), if_pos htgt, adder_input_F_target (accBits + 1) 0 s i,
      decide_eq_true hi, Bool.true_and]

/-! ## §2. A basis index determines the funbool (below its width). -/

/-- Equal `funbool_to_nat` of two funbools forces pointwise agreement on `[0, dim)` (each bit is recovered
    by `funbool_to_nat_testBit`). -/
theorem funbool_agree_of_funbool_to_nat_eq (dim : Nat) (f g : Nat → Bool)
    (h : funbool_to_nat dim f = funbool_to_nat dim g) : ∀ p, p < dim → f p = g p := by
  intro p hp
  have hf := funbool_to_nat_testBit dim f (dim - 1 - p) (by omega)
  have hg := funbool_to_nat_testBit dim g (dim - 1 - p) (by omega)
  have hpp : dim - 1 - (dim - 1 - p) = p := by omega
  rw [hpp] at hf hg
  rw [← hf, ← hg, h]

/-! ## §3. Seed → basis-index injectivity, with the explicit accumulator fit `s < 2^(accBits+1)`. -/

/-- **★★ Seed injectivity (with the accumulator fit).**  Under `s, s' < 2^(accBits+1)`, equal basis indices
    `funbool_to_nat … (seed … (x+2^nx·y) s)` force `x=x' ∧ y=y' ∧ s=s'`.  Recover the exponent `e = x+2^nx·y`
    via `decodeExp` (`decodeExp_congr` on the agreeing funbools + `selectTruncSeedInput_decode`), split into
    `x,y` by base-`2^nx` uniqueness; recover `s` via `selectTruncSeedInput_seed_decode`. -/
theorem selectTruncSeedInput_funbool_inj (accBits w bits numWin numP nx ny : Nat)
    (x y s x' y' s' : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) (hx' : x' < 2 ^ nx) (hy' : y' < 2 ^ ny)
    (hs : s < 2 ^ (accBits + 1)) (hs' : s' < 2 ^ (accBits + 1))
    (heq : funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
      = funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x' + 2 ^ nx * y') s')) :
    x = x' ∧ y = y' ∧ s = s' := by
  have hagree := funbool_agree_of_funbool_to_nat_eq
    (selectModexpDim accBits w bits numWin numP (nx + ny))
    (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
    (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x' + 2 ^ nx * y') s') heq
  have he : x + 2 ^ nx * y = x' + 2 ^ nx * y' := by
    have hc := decodeExp_congr (gidney25Dim accBits w bits numWin numP)
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x' + 2 ^ nx * y') s') (nx + ny)
      (fun k hk => hagree (gidney25Dim accBits w bits numWin numP + k)
        (by simp only [selectModexpDim]; omega))
    rwa [selectTruncSeedInput_decode accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s
          (encode_lt nx ny x y hx hy),
        selectTruncSeedInput_decode accBits w bits numWin numP (nx + ny) (x' + 2 ^ nx * y') s'
          (encode_lt nx ny x' y' hx' hy')] at hc
  have hss : s = s' := by
    have hc := congrArg (natTargetVal (selectModexpDim accBits w bits numWin numP (nx + ny))
      (accBits + 1)) heq
    rw [natTargetVal_funbool _ _ (accBits + 1)
          (fun i hi => target_idx_lt_selectModexpDim accBits w bits numWin numP (nx + ny) i hi),
        natTargetVal_funbool _ _ (accBits + 1)
          (fun i hi => target_idx_lt_selectModexpDim accBits w bits numWin numP (nx + ny) i hi),
        selectTruncSeedInput_seed_decode, selectTruncSeedInput_seed_decode,
        Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs'] at hc
    exact hc
  have hxx : x = x' := by
    have h1 : (x + 2 ^ nx * y) % 2 ^ nx = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx'] at h1
    exact h1.symm
  refine ⟨hxx, ?_, hss⟩
  rw [hxx] at he
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos nx) (by omega)

/-! ## §4. The uniform `(x,y,s)` input state is normalized (Parseval + `s`-sum collapse). -/

set_option maxHeartbeats 1000000 in
/-- **★★ INPUT-STATE NORM.**  The uniform `(x,y,s)` exponent+mask input state has squared norm
    `∑_{x,y} ‖amp(x+2^nx·y)‖²` — Parseval on the DISTINCT seed indices (`basis_sum_normSq_weighted` +
    `selectTruncSeedInput_funbool_inj`, using the fit `W ≤ 2^(accBits+1)`), with the `s`-sum collapsing the
    `1/√W` normalization (`∑_{s<W} ‖(√W)⁻¹‖² = 1`).  Requires `0 < W`, `W ≤ 2^(accBits+1)`. -/
theorem ehPeriodFindingCircuitBR_uniform_input_normSq (accBits w bits numWin numP nx ny : Nat)
    (amp : Nat → ℂ) (W : Nat) (hW : 0 < W) (hWfit : W ≤ 2 ^ (accBits + 1)) :
    ∑ i : Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny)),
        Complex.normSq
          ((∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
              (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
                    (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
                      (x.val + 2 ^ nx * y.val) s)) i 0)
      = ∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), Complex.normSq (amp (x.val + 2 ^ nx * y.val)) := by
  have hflat : (∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
            (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
              • f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
                  (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
                    (x.val + 2 ^ nx * y.val) s))
        = ∑ a ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range W :
                  Finset (Fin (2 ^ nx) × Fin (2 ^ ny) × Nat)),
            (amp (a.1.val + 2 ^ nx * a.2.1.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
              • basis_vector (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny))
                  (funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
                    (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
                      (a.1.val + 2 ^ nx * a.2.1.val) a.2.2)) := by
    simp only [Finset.sum_product]; rfl
  have hinj : ∀ a ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range W :
        Finset (Fin (2 ^ nx) × Fin (2 ^ ny) × Nat)),
      ∀ b ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range W :
        Finset (Fin (2 ^ nx) × Fin (2 ^ ny) × Nat)),
      funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
            (a.1.val + 2 ^ nx * a.2.1.val) a.2.2)
        = funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
            (b.1.val + 2 ^ nx * b.2.1.val) b.2.2) → a = b := by
    intro a ha b hb hab
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at ha hb
    obtain ⟨hxx, hyy, hss⟩ := selectTruncSeedInput_funbool_inj accBits w bits numWin numP nx ny
      a.1.val a.2.1.val a.2.2 b.1.val b.2.1.val b.2.2 a.1.isLt a.2.1.isLt b.1.isLt b.2.1.isLt
      (lt_of_lt_of_le ha hWfit) (lt_of_lt_of_le hb hWfit) hab
    exact Prod.ext (Fin.ext hxx) (Prod.ext (Fin.ext hyy) hss)
  have hbs := basis_sum_normSq_weighted (selectModexpDim accBits w bits numWin numP (nx + ny))
        (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range W)
        (fun a : Fin (2 ^ nx) × Fin (2 ^ ny) × Nat =>
          amp (a.1.val + 2 ^ nx * a.2.1.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
        (fun a : Fin (2 ^ nx) × Fin (2 ^ ny) × Nat =>
          funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
            (a.1.val + 2 ^ nx * a.2.1.val) a.2.2))
        (fun a _ => funbool_to_nat_lt (selectModexpDim accBits w bits numWin numP (nx + ny)) _) hinj
  rw [hflat, hbs]
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  dsimp only
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Complex.normSq_mul,
      show Complex.normSq ((Real.sqrt (W : ℝ) : ℂ)⁻¹) = 1 / W by
        rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity), one_div]]
  field_simp

/-! ## §5. The post-circuit state is a unit vector and the raw `(j,k)` marginal sums to 1. -/

/-- **★★★ POST-CIRCUIT STATE IS NORMALIZED.**  Under `0 < W`, `W ≤ 2^(accBits+1)`, and a normalized
    exponent amplitude `∑_{x,y} ‖amp(x+2^nx·y)‖² = 1`, the welded circuit applied to the uniform `(x,y,s)`
    input is a UNIT vector (`∑_i ‖·‖² = 1`).  The welded circuit is unitary (`sum_normSq_uc_eval_preserved`)
    so it preserves the input norm (`ehPeriodFindingCircuitBR_uniform_input_normSq`). -/
theorem ehPeriodFindingCircuitBR_postIQFT_normSq_one (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hnx : 0 < nx) (hny : 0 < ny) (amp : Nat → ℂ) (W : Nat) (hW : 0 < W)
    (hWfit : W ≤ 2 ^ (accBits + 1))
    (hnorm : ∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny),
        Complex.normSq (amp (x.val + 2 ^ nx * y.val)) = 1) :
    ∑ i : Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny)),
        Complex.normSq
          ((uc_eval (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N nx ny d M accBits t)
            * (∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
                (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                  • f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
                      (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
                        (x.val + 2 ^ nx * y.val) s))) i 0) = 1 := by
  rw [sum_normSq_uc_eval_preserved
        (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        (ehPeriodFindingCircuitBR_wellTyped P ainvssOf numP w bits numWin g N nx ny d M accBits t
          hnumP hw hbits haccBits h2t hnx hny),
      ehPeriodFindingCircuitBR_uniform_input_normSq accBits w bits numWin numP nx ny amp W hW hWfit,
      hnorm]

/-- **★★★ THE RAW `(j,k)` BORN MARGINAL IS A PROBABILITY DISTRIBUTION (total mass 1).**  Under `0 < W`,
    the accumulator fit `W ≤ 2^(accBits+1)`, and a normalized exponent amplitude
    `∑_{x,y} ‖amp(x+2^nx·y)‖² = 1`, the raw two-register Born marginal of the ACTUAL welded circuit sums to
    `1` over all frequency pairs `(j,k)`.  Combines
    `ehPeriodFindingCircuitBR_rawTwoReg_marginal_total_eq_input_normSq` (conservation) +
    `ehPeriodFindingCircuitBR_uniform_input_normSq` (input norm).  NO masking, NO fibre identification, NO
    `EkeraSuccess`. -/
theorem ehPeriodFindingCircuitBR_rawTwoReg_marginal_total_eq_one (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hnx : 0 < nx) (hny : 0 < ny) (amp : Nat → ℂ) (W : Nat) (hW : 0 < W)
    (hWfit : W ≤ 2 ^ (accBits + 1))
    (hnorm : ∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny),
        Complex.normSq (amp (x.val + 2 ^ nx * y.val)) = 1) :
    ∑ j : Fin (2 ^ nx), ∑ k : Fin (2 ^ ny),
        ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP (nx + ny))
          (gidney25Dim accBits w bits numWin numP) nx ny
          (uc_eval (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N nx ny d M accBits t)
            * (∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
                (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                  • f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
                      (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
                        (x.val + 2 ^ nx * y.val) s))) j.val k.val = 1 := by
  rw [ehPeriodFindingCircuitBR_rawTwoReg_marginal_total_eq_input_normSq P ainvssOf numP w bits numWin
        g N nx ny d M accBits t hnumP hw hbits haccBits h2t hnx hny amp W,
      ehPeriodFindingCircuitBR_uniform_input_normSq accBits w bits numWin numP nx ny amp W hW hWfit,
      hnorm]

#verify_clean selectTruncSeedInput_seed_decode
#verify_clean funbool_agree_of_funbool_to_nat_eq
#verify_clean selectTruncSeedInput_funbool_inj
#verify_clean ehPeriodFindingCircuitBR_uniform_input_normSq
#verify_clean ehPeriodFindingCircuitBR_postIQFT_normSq_one
#verify_clean ehPeriodFindingCircuitBR_rawTwoReg_marginal_total_eq_one

end FormalRV.CFS
