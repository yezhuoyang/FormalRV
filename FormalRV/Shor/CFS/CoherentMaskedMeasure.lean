/-
  FormalRV.Shor.CFS.CoherentMaskedMeasure — the TARGET-REGISTER MEASUREMENT PROBABILITY (Born rule) of
  the coherent truncated SELECT oracle, upgrading the embedding/projection pair of `CoherentMaskedSelect`
  into an actual observable marginal.

  The Gidney target register is INTERLEAVED (`target_idx i = 3·i + 1`), so the kron two-register
  `prob_partial_meas` machinery does not apply.  This file builds a LOCAL Born marginal `targetMarginalProb`
  over `gidney_target_val`, connected to computational-basis measurement via an MSB-first bit decoder
  (`natTargetVal` on a basis index = `gidney_target_val` of its funbool), and proves:
    * `selectTruncModexp_maskedApprox_target_marginal` — for the state `uc_eval (toUCom C) * |mask seed⟩`
      of the SAME `C = selectTruncModexp …` (whose `tcount`/deviation are proved), the target-register
      measurement probability of value `v` equals `‖maskedApprox(v)‖²` (`= 1/W` on the window, `0` off),
      under the no-wrap / window-fit / `0 < W` hypotheses.

  A REAL Born-rule marginal, not another embedding: `targetMarginalProb ψ v = ∑_i [target(i)=v]·‖ψ_i‖²`
  is the projective measurement probability of the interleaved target register.  This file proves the
  FIXED decoded-`e₀` marginal (and a single-table all-`e` variant); the PAPER-FAITHFUL all-`e` marginal
  (branch-dependent inverse tables `ainvssOf e`, so the per-`e` contract is non-vacuous) is in
  `CoherentAllE` on the gate `selectTruncModexpOf`.  No masked-QPE success is claimed anywhere.
-/
import FormalRV.Shor.CFS.CoherentMaskedSelect

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open scoped BigOperators

/-! ## §1. MSB-first bit recovery for `funbool_to_nat`. -/

/-- The `q`-th bit (MSB-first, `f 0` most significant) of a `dim`-bit computational-basis index `k`. -/
def bitMSB (dim k q : Nat) : Bool := decide (k / 2 ^ (dim - 1 - q) % 2 = 1)

/-- The MSB-first digit-extraction identity for `funbool_to_nat` (via `funbool_to_nat_block_split`). -/
theorem funbool_to_nat_div_mod (dim q : Nat) (f : Nat → Bool) (hq : q < dim) :
    funbool_to_nat dim f / 2 ^ (dim - 1 - q) % 2 = (if f q then 1 else 0) := by
  obtain ⟨r, hr⟩ : ∃ r, dim = q + 1 + r := ⟨dim - q - 1, by omega⟩
  subst hr
  have hidx : q + 1 + r - 1 - q = r := by omega
  rw [hidx, show q + 1 + r = q + (1 + r) by ring, funbool_to_nat_block_split q (1 + r) f,
      funbool_to_nat_block_split 1 r (fun j => f (q + j))]
  have hg0 : funbool_to_nat 1 (fun j => f (q + j)) = (if f q then 1 else 0) := by
    simp [funbool_to_nat]
  rw [hg0]
  have hlow : funbool_to_nat r (fun j => f (q + (1 + j))) < 2 ^ r := funbool_to_nat_lt r _
  set A := funbool_to_nat q f
  set b := (if f q then 1 else 0) with hbdef
  set low := funbool_to_nat r (fun j => f (q + (1 + j)))
  have hb : b ≤ 1 := by rw [hbdef]; split <;> omega
  rw [show A * 2 ^ (1 + r) + (b * 2 ^ r + low) = low + (2 * A + b) * 2 ^ r by
        rw [pow_add, pow_one]; ring]
  rw [Nat.add_mul_div_right low (2 * A + b) (Nat.two_pow_pos r), Nat.div_eq_of_lt hlow]
  omega

/-- **Bit recovery**: reading the `q`-th MSB bit of `funbool_to_nat dim f` returns `f q` (`q < dim`). -/
theorem bitMSB_funbool_to_nat (dim q : Nat) (f : Nat → Bool) (hq : q < dim) :
    bitMSB dim (funbool_to_nat dim f) q = f q := by
  unfold bitMSB
  rw [funbool_to_nat_div_mod dim q f hq]
  cases f q <;> simp

/-! ## §2. The interleaved target-value decoder on a basis index, and its `gidney_target_val` bridge. -/

/-- The value read off the interleaved Gidney target register `{target_idx i : i < nbits}` of the
    computational-basis index `k` (a `dim`-bit register). -/
def natTargetVal (dim : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | (n + 1), k => natTargetVal dim n k + (if bitMSB dim k (target_idx n) then 2 ^ n else 0)

/-- **Decoder bridge**: the target value read off the basis index `funbool_to_nat dim f` equals
    `gidney_target_val nbits f` — provided every target qubit fits in the register. -/
theorem natTargetVal_funbool (dim : Nat) (f : Nat → Bool) :
    ∀ (nbits : Nat), (∀ i, i < nbits → target_idx i < dim) →
      natTargetVal dim nbits (funbool_to_nat dim f) = gidney_target_val nbits f
  | 0, _ => rfl
  | (n + 1), h => by
      simp only [natTargetVal, gidney_target_val,
        natTargetVal_funbool dim f n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        bitMSB_funbool_to_nat dim (target_idx n) f (h n (Nat.lt_succ_self n))]

/-! ## §3. The Born-rule target-register marginal and the `maskedApprox` distribution theorem. -/

/-- **Local Born marginal for the INTERLEAVED target register.**  `targetMarginalProb dim nbits ψ v`
    is the projective measurement probability of reading value `v` off the Gidney target register:
    the sum of `‖ψ_i‖²` over all computational-basis indices `i` whose target register decodes to `v`
    (`natTargetVal` = the interleaved decoder). -/
noncomputable def targetMarginalProb (dim nbits : Nat) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (v : Nat) : ℝ :=
  ∑ i : Fin (2 ^ dim), if natTargetVal dim nbits i.val = v then Complex.normSq (ψ i 0) else 0

/-- **★ WEIGHTED distinct-index basis-superposition marginal ★.**  For `ψ = ∑_{a ∈ T} coeff a·|idx a⟩`
    with `idx` injective on `T` (each index `< 2^dim`), the target-`v` probability is the fibre sum
    `∑_{a ∈ T} [target(idx a) = v]·‖coeff a‖²`.  Reusable over ANY index type `ι`/Finset `T` and
    per-index amplitudes — the engine for both the fixed-`e` and all-`e` marginals. -/
theorem targetMarginalProb_basis_sum_weighted {ι : Type*} (dim nbits : Nat) (T : Finset ι)
    (coeff : ι → ℂ) (idx : ι → Nat)
    (hlt : ∀ a ∈ T, idx a < 2 ^ dim)
    (hinj : ∀ a ∈ T, ∀ b ∈ T, idx a = idx b → a = b) (v : Nat) :
    targetMarginalProb dim nbits (∑ a ∈ T, coeff a • basis_vector (2 ^ dim) (idx a)) v
      = ∑ a ∈ T, if natTargetVal dim nbits (idx a) = v then Complex.normSq (coeff a) else 0 := by
  unfold targetMarginalProb
  have hamp : ∀ i : Fin (2 ^ dim),
      (∑ a ∈ T, coeff a • basis_vector (2 ^ dim) (idx a)) i 0
        = ∑ a ∈ T, (if i.val = idx a then coeff a else 0) := by
    intro i
    rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl; intro a _
    rw [Matrix.smul_apply, basis_vector_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hnormSq : ∀ i : Fin (2 ^ dim),
      Complex.normSq ((∑ a ∈ T, coeff a • basis_vector (2 ^ dim) (idx a)) i 0)
        = ∑ a ∈ T, (if i.val = idx a then Complex.normSq (coeff a) else 0) := by
    intro i
    rw [hamp i, ← Finset.sum_filter, ← Finset.sum_filter]
    have hcard : (T.filter (fun a => i.val = idx a)).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact hinj a ha.1 b hb.1 (ha.2.symm.trans hb.2)
    obtain h0 | h1 : (T.filter (fun a => i.val = idx a)).card = 0
        ∨ (T.filter (fun a => i.val = idx a)).card = 1 := by omega
    · rw [Finset.card_eq_zero] at h0; rw [h0]; simp
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1; rw [ha]; simp
  rw [Finset.sum_congr rfl (fun i _ => by rw [hnormSq i])]
  have hstep : ∀ i : Fin (2 ^ dim),
      (if natTargetVal dim nbits i.val = v then
          (∑ a ∈ T, if i.val = idx a then Complex.normSq (coeff a) else 0) else 0)
        = ∑ a ∈ T,
            (if natTargetVal dim nbits i.val = v ∧ i.val = idx a then Complex.normSq (coeff a) else 0) := by
    intro i
    by_cases hC : natTargetVal dim nbits i.val = v
    · rw [if_pos hC]; apply Finset.sum_congr rfl; intro a _
      by_cases hs : i.val = idx a
      · rw [if_pos hs, if_pos ⟨hC, hs⟩]
      · rw [if_neg hs, if_neg (by tauto)]
    · rw [if_neg hC]; symm; apply Finset.sum_eq_zero; intro a _
      rw [if_neg (by tauto)]
  rw [Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a ha
  rw [Finset.sum_eq_single (⟨idx a, hlt a ha⟩ : Fin (2 ^ dim))]
  · simp
  · intro b _ hb; rw [if_neg]; rintro ⟨_, hb2⟩; exact hb (Fin.ext hb2)
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Total squared norm of a distinct-index basis superposition** = `∑ ‖coeff‖²` (Parseval on the
    computational basis).  The normalization companion of `targetMarginalProb_basis_sum_weighted`. -/
theorem basis_sum_normSq_weighted {ι : Type*} (dim : Nat) (T : Finset ι) (coeff : ι → ℂ)
    (idx : ι → Nat) (hlt : ∀ a ∈ T, idx a < 2 ^ dim)
    (hinj : ∀ a ∈ T, ∀ b ∈ T, idx a = idx b → a = b) :
    ∑ i : Fin (2 ^ dim), Complex.normSq ((∑ a ∈ T, coeff a • basis_vector (2 ^ dim) (idx a)) i 0)
      = ∑ a ∈ T, Complex.normSq (coeff a) := by
  have hamp : ∀ i : Fin (2 ^ dim),
      (∑ a ∈ T, coeff a • basis_vector (2 ^ dim) (idx a)) i 0
        = ∑ a ∈ T, (if i.val = idx a then coeff a else 0) := by
    intro i
    rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl; intro a _
    rw [Matrix.smul_apply, basis_vector_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hnormSq : ∀ i : Fin (2 ^ dim),
      Complex.normSq ((∑ a ∈ T, coeff a • basis_vector (2 ^ dim) (idx a)) i 0)
        = ∑ a ∈ T, (if i.val = idx a then Complex.normSq (coeff a) else 0) := by
    intro i
    rw [hamp i, ← Finset.sum_filter, ← Finset.sum_filter]
    have hcard : (T.filter (fun a => i.val = idx a)).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact hinj a ha.1 b hb.1 (ha.2.symm.trans hb.2)
    obtain h0 | h1 : (T.filter (fun a => i.val = idx a)).card = 0
        ∨ (T.filter (fun a => i.val = idx a)).card = 1 := by omega
    · rw [Finset.card_eq_zero] at h0; rw [h0]; simp
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1; rw [ha]; simp
  rw [Finset.sum_congr rfl (fun i _ => hnormSq i), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a ha
  rw [Finset.sum_eq_single (⟨idx a, hlt a ha⟩ : Fin (2 ^ dim))]
  · simp
  · intro b _ hb; rw [if_neg]; exact fun hb2 => hb (Fin.ext hb2)
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Constant-coefficient corollary** (`T = range W`, `coeff = const c`): the fixed-`e` marginal
    engine, now a thin instance of `targetMarginalProb_basis_sum_weighted`. -/
theorem targetMarginalProb_basis_sum (dim nbits W : Nat) (c : ℂ) (idx : Nat → Nat)
    (hlt : ∀ s, s < W → idx s < 2 ^ dim)
    (hinj : ∀ s, s < W → ∀ s', s' < W → idx s = idx s' → s = s') (v : Nat) :
    targetMarginalProb dim nbits (∑ s ∈ Finset.range W, c • basis_vector (2 ^ dim) (idx s)) v
      = ∑ s ∈ Finset.range W, if natTargetVal dim nbits (idx s) = v then Complex.normSq c else 0 :=
  targetMarginalProb_basis_sum_weighted dim nbits (Finset.range W) (fun _ => c) idx
    (fun s hs => hlt s (Finset.mem_range.mp hs))
    (fun a ha b hb h => hinj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) h) v

/-- Counting: a shifted-equality indicator summed over a seed range. -/
theorem sum_range_ite_add_eq (W fw v : Nat) (K : ℝ) :
    (∑ s ∈ Finset.range W, if s + fw = v then K else 0)
      = if fw ≤ v ∧ v < fw + W then K else 0 := by
  by_cases h : fw ≤ v ∧ v < fw + W
  · rw [if_pos h, Finset.sum_eq_single (v - fw)]
    · rw [if_pos (by omega)]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [if_neg h]; apply Finset.sum_eq_zero; intro s hs
    rw [Finset.mem_range] at hs; rw [if_neg (by omega)]

/-- Every Gidney target qubit `target_idx i` (`i < accBits+1`) fits below `selectModexpDim`. -/
theorem target_idx_lt_selectModexpDim (accBits w bits numWin numP m : Nat) :
    ∀ i, i < accBits + 1 → target_idx i < selectModexpDim accBits w bits numWin numP m := by
  intro i hi
  have hsp : accSpan accBits = 3 * accBits + 7 := by simp only [accSpan, loBase, adder_n_qubits]; omega
  have hge : accSpan accBits ≤ gidney25Dim accBits w bits numWin numP := by
    simp only [gidney25Dim]; exact Nat.le_add_right _ _
  have ht : target_idx i = 3 * i + 1 := rfl
  simp only [selectModexpDim]; omega

/-- **★★★ TARGET-REGISTER MEASUREMENT PROBABILITY = `maskedApprox` DISTRIBUTION ★★★.**  For the state
    produced by `uc_eval (toUCom C)` of the SAME `C = selectTruncModexp …` (whose `tcount`/deviation are
    proved) on the uniform `1/√W` seed-window superposition, MEASURING the interleaved Gidney target
    register yields exactly the `maskedApprox` probability distribution: for every target value `v`,
    `targetMarginalProb (output state) v = ‖maskedApprox(v)‖²`.  A genuine Born-rule marginal (not an
    embedding), under the no-wrap hypothesis.  (Fixed decoded `e₀`; no masked-QPE success claimed.) -/
theorem selectTruncModexp_maskedApprox_target_marginal (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e₀ k * ainvss j k % (P j) = 1)
    (W : Nat) (hnw : truncCleanReadout P numP g N m bits t e₀ + W ≤ N / 2 ^ t)
    (v : Fin (2 ^ (accBits + 1))) :
    targetMarginalProb (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
        (uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
              (selectTruncModexp P ainvss numP w bits numWin g N m accBits t))
          * (∑ s ∈ Finset.range W, (Real.sqrt (W : ℝ) : ℂ)⁻¹
              • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                  (selectTruncSeedInput accBits w bits numWin numP m e₀ s)))
        v.val
      = Complex.normSq
          (maskedApprox (2 ^ (accBits + 1)) 0 (truncCleanReadout P numP g N m bits t e₀) W v) := by
  have hbridge : ∀ s, s < W → natTargetVal (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
      (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
        (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
          (selectTruncSeedInput accBits w bits numWin numP m e₀ s)))
      = s + truncCleanReadout P numP g N m bits t e₀ := by
    intro s hs
    rw [natTargetVal_funbool _ _ (accBits + 1)
          (target_idx_lt_selectModexpDim accBits w bits numWin numP m)]
    exact selectTruncModexp_seed_readout P ainvss numP w bits numWin g N m accBits t hnumP hw hbits
      haccBits h2t hQfit e₀ he₀ hP W s hs hnw
  rw [selectTruncModexp_masked_uc_eval P ainvss numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t e₀ W (fun _ => (Real.sqrt (W : ℝ) : ℂ)⁻¹)]
  simp only [f_to_vec]
  rw [targetMarginalProb_basis_sum (selectModexpDim accBits w bits numWin numP m) (accBits + 1) W
        ((Real.sqrt (W : ℝ) : ℂ)⁻¹)
        (fun s => funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
          (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
            (selectTruncSeedInput accBits w bits numWin numP m e₀ s)))
        (fun s _ => funbool_to_nat_lt _ _)
        (fun s hsW s' hs'W heq => by
          have h1 := hbridge s hsW; have h2 := hbridge s' hs'W
          have h3 : natTargetVal (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
              (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP m e₀ s)))
              = natTargetVal (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
                (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                  (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
                    (selectTruncSeedInput accBits w bits numWin numP m e₀ s'))) := congrArg _ heq
          omega) v.val]
  trans (if truncCleanReadout P numP g N m bits t e₀ ≤ v.val
            ∧ v.val < truncCleanReadout P numP g N m bits t e₀ + W
          then Complex.normSq ((Real.sqrt (W : ℝ) : ℂ)⁻¹) else 0)
  · rw [← sum_range_ite_add_eq W (truncCleanReadout P numP g N m bits t e₀) v.val
          (Complex.normSq ((Real.sqrt (W : ℝ) : ℂ)⁻¹))]
    apply Finset.sum_congr rfl
    intro s hs
    simp only [hbridge s (Finset.mem_range.mp hs)]
  · rw [show maskedApprox (2 ^ (accBits + 1)) 0 (truncCleanReadout P numP g N m bits t e₀) W v
            = if truncCleanReadout P numP g N m bits t e₀ ≤ v.val
                  ∧ v.val < truncCleanReadout P numP g N m bits t e₀ + W
                then (Real.sqrt (W : ℝ) : ℂ)⁻¹ else 0
            from by simp only [maskedApprox, unifSuper, Nat.zero_add, mem_winFin]]
    by_cases hv : truncCleanReadout P numP g N m bits t e₀ ≤ v.val
        ∧ v.val < truncCleanReadout P numP g N m bits t e₀ + W
    · rw [if_pos hv, if_pos hv]
    · rw [if_neg hv, if_neg hv, Complex.normSq_zero]

/-- **0 < W normalized corollary**: the target-register measurement probability is EXACTLY `1/W` on the
    output window `[f̃, f̃+W)` and `0` off it — a genuine (uniform) probability distribution over the
    width-`W` window.  (`normSq (1/√W) = 1/W` needs `0 < W`.) -/
theorem selectTruncModexp_target_marginal_value (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e₀ k * ainvss j k % (P j) = 1)
    (W : Nat) (hW : 0 < W) (hnw : truncCleanReadout P numP g N m bits t e₀ + W ≤ N / 2 ^ t)
    (v : Fin (2 ^ (accBits + 1))) :
    targetMarginalProb (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
        (uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
              (selectTruncModexp P ainvss numP w bits numWin g N m accBits t))
          * (∑ s ∈ Finset.range W, (Real.sqrt (W : ℝ) : ℂ)⁻¹
              • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                  (selectTruncSeedInput accBits w bits numWin numP m e₀ s)))
        v.val
      = if truncCleanReadout P numP g N m bits t e₀ ≤ v.val
            ∧ v.val < truncCleanReadout P numP g N m bits t e₀ + W then (1 / W : ℝ) else 0 := by
  rw [selectTruncModexp_maskedApprox_target_marginal P ainvss numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t hQfit e₀ he₀ hP W hnw v]
  have hWc : Complex.normSq ((Real.sqrt (W : ℝ) : ℂ)⁻¹) = 1 / W := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]
    rw [one_div]
  rw [show maskedApprox (2 ^ (accBits + 1)) 0 (truncCleanReadout P numP g N m bits t e₀) W v
        = if truncCleanReadout P numP g N m bits t e₀ ≤ v.val
              ∧ v.val < truncCleanReadout P numP g N m bits t e₀ + W
            then (Real.sqrt (W : ℝ) : ℂ)⁻¹ else 0
        from by simp only [maskedApprox, unifSuper, Nat.zero_add, mem_winFin]]
  by_cases hv : truncCleanReadout P numP g N m bits t e₀ ≤ v.val
      ∧ v.val < truncCleanReadout P numP g N m bits t e₀ + W
  · rw [if_pos hv, if_pos hv, hWc]
  · rw [if_neg hv, if_neg hv, Complex.normSq_zero]

/-! ## §4. All-`e`: the exponent-register decoder, its preservation, and the mixture marginal. -/

/-- Decode the EXPONENT register `[eBase, eBase+m)` (little-endian, weight `2^j`) from a basis index —
    the analogue of `natTargetVal` for the exponent register, mirroring `decodeExp`'s recursion. -/
def natExpVal (dim eBase : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | (m + 1), k => natExpVal dim eBase m k + (if bitMSB dim k (eBase + m) then 2 ^ m else 0)

/-- **Exponent-decoder bridge**: `natExpVal` on a basis index equals `decodeExp` of its funbool. -/
theorem natExpVal_funbool (dim eBase : Nat) (f : Nat → Bool) :
    ∀ (m : Nat), (∀ j, j < m → eBase + j < dim) →
      natExpVal dim eBase m (funbool_to_nat dim f) = decodeExp eBase m f
  | 0, _ => rfl
  | (m + 1), h => by
      simp only [natExpVal, decodeExp,
        natExpVal_funbool dim eBase f m (fun j hj => h j (Nat.lt_succ_of_lt hj)),
        bitMSB_funbool_to_nat dim (eBase + m) f (h m (Nat.lt_succ_self m))]

/-- **RAW (MSB-first) exponent-register value** from a basis index — the numeric value the inverse-QFT and
    the standard `basis_vector`/`prob_partial_meas`/`s_closest` interfaces read (`funbool_to_nat` of the
    window bits), in contrast to the LITTLE-endian `natExpVal` (`= decodeExp`).  For the corrected
    bit-reversed circuit whose exponent register holds the raw Fourier value, THIS is the observable that
    matches the peak law. -/
def rawExpVal (dim eBase m i : Nat) : Nat := funbool_to_nat m (fun j => bitMSB dim i (eBase + j))

/-- **Raw-decoder bridge**: `rawExpVal` of a basis index is `funbool_to_nat` of the window bits. -/
theorem rawExpVal_funbool (dim eBase : Nat) (f : Nat → Bool) (m : Nat)
    (h : ∀ j, j < m → eBase + j < dim) :
    rawExpVal dim eBase m (funbool_to_nat dim f) = funbool_to_nat m (fun j => f (eBase + j)) := by
  unfold rawExpVal
  apply funbool_to_nat_congr
  intro j hj
  rw [bitMSB_funbool_to_nat dim (eBase + j) f (h j hj)]

/-- **Born measurement probability of the RAW (MSB-first) exponent register.**  The companion of
    `expMarginalProb` for the raw-value observable `rawExpVal` (matching the standard peak-law interface). -/
noncomputable def rawExpMarginalProb (dim eBase m : Nat) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (y0 : Nat) : ℝ :=
  ∑ i : Fin (2 ^ dim), if rawExpVal dim eBase m i.val = y0 then Complex.normSq (ψ i 0) else 0

/-- **Born measurement probability of a register via ANY basis-index DECODER `dec`.**  The generic engine:
    `∑_i [dec(i)=y0]·‖ψ_i‖²`.  `expMarginalProb` (little-endian `natExpVal`) and `rawExpMarginalProb`
    (MSB-first `rawExpVal`) are the two instances. -/
noncomputable def decoderMarginalProb (dim : Nat) (dec : Nat → Nat)
    (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (y0 : Nat) : ℝ :=
  ∑ i : Fin (2 ^ dim), if dec i.val = y0 then Complex.normSq (ψ i 0) else 0

/-- **★ PHASE-PRESERVING decoder-marginal of a basis superposition ★.**  For a state `ψ = ∑_{a ∈ T}
    coeff a·|idx a⟩` (indices NOT assumed distinct — collisions ADD coherently), the probability of decoder
    outcome `y0` is `∑_i [dec(i)=y0]·‖∑_{a: idx a = i} coeff a‖²`: each fibre amplitude is the COHERENT sum
    over branches landing on that basis index, so interference is retained (NOT `∑‖coeff‖²`).  The single
    engine behind both `expMarginalProb_basis_sum` and `rawExpMarginalProb_basis_sum`. -/
theorem decoderMarginalProb_basis_sum {ι : Type*} (dim : Nat) (dec : Nat → Nat) (T : Finset ι)
    (coeff : ι → ℂ) (idx : ι → Nat) (y0 : Nat) :
    decoderMarginalProb dim dec (∑ a ∈ T, coeff a • basis_vector (2 ^ dim) (idx a)) y0
      = ∑ i : Fin (2 ^ dim), if dec i.val = y0 then
          Complex.normSq (∑ a ∈ T.filter (fun a => idx a = i.val), coeff a) else 0 := by
  unfold decoderMarginalProb
  apply Finset.sum_congr rfl
  intro i _
  have hi : (∑ a ∈ T, coeff a • basis_vector (2 ^ dim) (idx a)) i 0
      = ∑ a ∈ T.filter (fun a => idx a = i.val), coeff a := by
    rw [Matrix.sum_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    rw [Matrix.smul_apply, basis_vector_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases h : idx a = i.val
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun he => h he.symm)]
  rw [hi]

/-- **Born measurement probability of the EXPONENT register.**  Measuring the `m`-qubit exponent register
    `[eBase, eBase+m)` of a state `ψ` and reading value `y0` (little-endian `natExpVal`) — the
    `decoderMarginalProb` instance for `natExpVal`. -/
noncomputable def expMarginalProb (dim eBase m : Nat) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (y0 : Nat) : ℝ :=
  ∑ i : Fin (2 ^ dim), if natExpVal dim eBase m i.val = y0 then Complex.normSq (ψ i 0) else 0

/-- **★ PHASE-PRESERVING exponent Born marginal** (thin corollary of `decoderMarginalProb_basis_sum` at
    `dec = natExpVal`). -/
theorem expMarginalProb_basis_sum {ι : Type*} (dim eBase m : Nat) (T : Finset ι) (coeff : ι → ℂ)
    (idx : ι → Nat) (y0 : Nat) :
    expMarginalProb dim eBase m (∑ a ∈ T, coeff a • basis_vector (2 ^ dim) (idx a)) y0
      = ∑ i : Fin (2 ^ dim), if natExpVal dim eBase m i.val = y0 then
          Complex.normSq (∑ a ∈ T.filter (fun a => idx a = i.val), coeff a) else 0 :=
  decoderMarginalProb_basis_sum dim (natExpVal dim eBase m) T coeff idx y0

/-- **★ PHASE-PRESERVING RAW (MSB-first) exponent Born marginal** (thin corollary of
    `decoderMarginalProb_basis_sum` at `dec = rawExpVal`). -/
theorem rawExpMarginalProb_basis_sum {ι : Type*} (dim eBase m : Nat) (T : Finset ι) (coeff : ι → ℂ)
    (idx : ι → Nat) (y0 : Nat) :
    rawExpMarginalProb dim eBase m (∑ a ∈ T, coeff a • basis_vector (2 ^ dim) (idx a)) y0
      = ∑ i : Fin (2 ^ dim), if rawExpVal dim eBase m i.val = y0 then
          Complex.normSq (∑ a ∈ T.filter (fun a => idx a = i.val), coeff a) else 0 :=
  decoderMarginalProb_basis_sum dim (rawExpVal dim eBase m) T coeff idx y0

/-- The decoded exponent value is `< 2^m` (reads exactly `m` bits). -/
theorem natExpVal_lt (dim eBase : Nat) : ∀ (m k : Nat), natExpVal dim eBase m k < 2 ^ m
  | 0, _ => by simp [natExpVal]
  | (m + 1), k => by
      have ih := natExpVal_lt dim eBase m k
      simp only [natExpVal, pow_succ]
      by_cases h : bitMSB dim k (eBase + m) <;> simp [h] <;> omega

/-- **★ EXPONENT MEASUREMENT IS A GENUINE DISTRIBUTION (structural).**  Summing the exponent-register Born
    probability over all outcomes `y0 < 2^m` recovers the total squared norm `∑_i ‖ψ_i‖²` — every basis
    index lands in exactly one exponent fibre.  So for any NORMALIZED state the exponent distribution sums
    to `1`.  Reusable for any `ψ`. -/
theorem expMarginalProb_total_eq_normSq (dim eBase m : Nat)
    (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    ∑ y0 ∈ Finset.range (2 ^ m), expMarginalProb dim eBase m ψ y0
      = ∑ i : Fin (2 ^ dim), Complex.normSq (ψ i 0) := by
  unfold expMarginalProb
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq (Finset.range (2 ^ m)) (natExpVal dim eBase m i.val)
        (fun _ => Complex.normSq (ψ i 0)),
      if_pos (Finset.mem_range.mpr (natExpVal_lt dim eBase m i.val))]

/-- **Exponent register PRESERVED**: applying the coherent SELECT to a seed input whose exponent
    register holds `e` leaves the exponent register decoding to `e` (the branch bodies avoid it). -/
theorem selectTruncModexp_exp_preserved (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (e s : Nat) (he : e < 2 ^ m) :
    decodeExp (gidney25Dim accBits w bits numWin numP) m
        (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
          (selectTruncSeedInput accBits w bits numWin numP m e s)) = e := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hwt := selectTruncModexpBody_wellTyped P ainvss numP w bits numWin g N m accBits t
    hnumP hw hbits haccBits hQpos
  have hbranch : Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
        (selectTruncSeedInput accBits w bits numWin numP m e s)
      = Gate.applyNat (selectTruncModexpBody P ainvss numP w bits numWin g N m accBits t e)
        (selectTruncSeedInput accBits w bits numWin numP m e s) := by
    unfold selectTruncModexp
    exact selectGate_applyNat_eq_branch (gidney25Dim accBits w bits numWin numP)
      (gidney25Dim accBits w bits numWin numP + m) m (selectModexpDim accBits w bits numWin numP m)
      (selectTruncModexpBody P ainvss numP w bits numWin g N m accBits t)
      (fun e' => wellTyped_mono _ (by simp only [selectModexpDim]; omega) (hwt e'))
      (fun e' k => wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt e'))
      (fun e' k => wellTyped_avoids _ _ (by omega) _ (hwt e'))
      (le_refl _) (by simp only [selectModexpDim]; omega)
      (selectTruncSeedInput accBits w bits numWin numP m e s)
      (selectTruncSeedInput_scratch accBits w bits numWin numP m e s) e he
      (selectTruncSeedInput_decode accBits w bits numWin numP m e s he)
  rw [hbranch, decodeExp_congr (gidney25Dim accBits w bits numWin numP)
        (Gate.applyNat (selectTruncModexpBody P ainvss numP w bits numWin g N m accBits t e)
          (selectTruncSeedInput accBits w bits numWin numP m e s))
        (selectTruncSeedInput accBits w bits numWin numP m e s) m
        (fun k _ => applyNat_avoids (gidney25Dim accBits w bits numWin numP + k)
          (selectTruncModexpBody P ainvss numP w bits numWin g N m accBits t e)
          (selectTruncSeedInput accBits w bits numWin numP m e s)
          (wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt e)))]
  exact selectTruncSeedInput_decode accBits w bits numWin numP m e s he

/-- **LEGACY (single-table special case — NOT the canonical CFS all-`e`).**  All-`e` masked-output
    distribution on the SINGLE-table gate `selectTruncModexp` (one fixed `ainvss` for every branch).
    The CANONICAL, paper-faithful all-`e` is
    `CoherentAllE.selectTruncModexpOf_allE_masked_target_marginal` on the BRANCH-DEPENDENT gate (table
    `ainvssOf e` per branch), whose per-`e` contract is satisfiable for nondegenerate Shor bases; this
    single-table variant's `∀e` contract with one fixed table is over-strong for those bases (kept only
    as the `ainvssOf = fun _ => ainvss` specialization).  Measuring the target register of
    `uc_eval (toUCom (selectTruncModexp …))` over ALL `e < 2^m` and seeds `s < W` yields the mixture
    `∑_e ‖amp e‖²·‖maskedApprox_{f̃(e)}(v)‖²`. -/
theorem selectTruncModexp_singleTable_allE_masked_target_marginal (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (amp : Nat → ℂ) (W : Nat)
    (hP : ∀ e, e < 2 ^ m → ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1)
    (hnw : ∀ e, e < 2 ^ m → truncCleanReadout P numP g N m bits t e + W ≤ N / 2 ^ t)
    (v : Fin (2 ^ (accBits + 1))) :
    targetMarginalProb (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
        (uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
              (selectTruncModexp P ainvss numP w bits numWin g N m accBits t))
          * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
              (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                    (selectTruncSeedInput accBits w bits numWin numP m e s)))
        v.val
      = ∑ e ∈ Finset.range (2 ^ m), Complex.normSq (amp e)
          * Complex.normSq (maskedApprox (2 ^ (accBits + 1)) 0
              (truncCleanReadout P numP g N m bits t e) W v) := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hwtC := selectTruncModexp_wellTyped P ainvss numP w bits numWin g N m accBits t
    hnumP hw hbits haccBits h2t
  -- per-branch target-value decode (bridge + seeded read-out).
  have htarg : ∀ e, e < 2 ^ m → ∀ s, s < W →
      natTargetVal (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
        (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
          (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
            (selectTruncSeedInput accBits w bits numWin numP m e s)))
        = s + truncCleanReadout P numP g N m bits t e := by
    intro e he s hs
    rw [natTargetVal_funbool _ _ (accBits + 1)
          (target_idx_lt_selectModexpDim accBits w bits numWin numP m)]
    exact selectTruncModexp_seed_readout P ainvss numP w bits numWin g N m accBits t hnumP hw hbits
      haccBits h2t hQfit e he (hP e he) W s hs (hnw e he)
  -- STATE: push uc_eval through, reindex the (e,s) double sum to a single product Finset.
  have hstate : uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
          (selectTruncModexp P ainvss numP w bits numWin g N m accBits t))
        * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
            (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
              • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                  (selectTruncSeedInput accBits w bits numWin numP m e s))
      = ∑ p ∈ (Finset.range (2 ^ m)) ×ˢ (Finset.range W),
          (amp p.1 * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
            • basis_vector (2 ^ (selectModexpDim accBits w bits numWin numP m))
                (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                  (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
                    (selectTruncSeedInput accBits w bits numWin numP m p.1 p.2))) := by
    rw [Finset.sum_product, Matrix.mul_sum]
    apply Finset.sum_congr rfl; intro e _
    dsimp only
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl; intro s _
    dsimp only
    rw [Matrix.mul_smul, uc_eval_toUCom_acts_on_basis _ _ hwtC _, f_to_vec]
  rw [hstate, targetMarginalProb_basis_sum_weighted (selectModexpDim accBits w bits numWin numP m)
        (accBits + 1) ((Finset.range (2 ^ m)) ×ˢ (Finset.range W))
        (fun p => amp p.1 * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
        (fun p => funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
          (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
            (selectTruncSeedInput accBits w bits numWin numP m p.1 p.2)))
        (fun p _ => funbool_to_nat_lt _ _)
        (fun p hp q hq heq => by
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp hq
          have hep : natExpVal (selectModexpDim accBits w bits numWin numP m)
              (gidney25Dim accBits w bits numWin numP) m
              (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP m p.1 p.2))) = p.1 := by
            rw [natExpVal_funbool _ _ _ m (fun j _ => by simp only [selectModexpDim]; omega)]
            exact selectTruncModexp_exp_preserved P ainvss numP w bits numWin g N m accBits t
              hnumP hw hbits haccBits h2t p.1 p.2 hp.1
          have hqq : natExpVal (selectModexpDim accBits w bits numWin numP m)
              (gidney25Dim accBits w bits numWin numP) m
              (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP m q.1 q.2))) = q.1 := by
            rw [natExpVal_funbool _ _ _ m (fun j _ => by simp only [selectModexpDim]; omega)]
            exact selectTruncModexp_exp_preserved P ainvss numP w bits numWin g N m accBits t
              hnumP hw hbits haccBits h2t q.1 q.2 hq.1
          have heq_e : p.1 = q.1 := by
            rw [← hep, ← hqq]
            exact congrArg (natExpVal (selectModexpDim accBits w bits numWin numP m)
              (gidney25Dim accBits w bits numWin numP) m) heq
          have h1 := htarg p.1 hp.1 p.2 hp.2
          have h2 := htarg q.1 hq.1 q.2 hq.2
          have h3 : natTargetVal (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
              (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP m p.1 p.2)))
              = natTargetVal (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
                (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                  (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
                    (selectTruncSeedInput accBits w bits numWin numP m q.1 q.2))) := congrArg _ heq
          rw [h1, h2, heq_e] at h3
          exact Prod.ext heq_e (by omega)) v.val,
      Finset.sum_product]
  dsimp only
  apply Finset.sum_congr rfl; intro e he_mem
  rw [Finset.mem_range] at he_mem
  trans (∑ s ∈ Finset.range W,
      if s + truncCleanReadout P numP g N m bits t e = v.val
      then Complex.normSq (amp e) * Complex.normSq ((Real.sqrt (W : ℝ) : ℂ)⁻¹) else 0)
  · apply Finset.sum_congr rfl; intro s hs
    rw [Finset.mem_range] at hs
    simp only [htarg e he_mem s hs, Complex.normSq_mul]
  · rw [sum_range_ite_add_eq W (truncCleanReadout P numP g N m bits t e) v.val
          (Complex.normSq (amp e) * Complex.normSq ((Real.sqrt (W : ℝ) : ℂ)⁻¹)),
        show maskedApprox (2 ^ (accBits + 1)) 0 (truncCleanReadout P numP g N m bits t e) W v
            = if truncCleanReadout P numP g N m bits t e ≤ v.val
                  ∧ v.val < truncCleanReadout P numP g N m bits t e + W
                then (Real.sqrt (W : ℝ) : ℂ)⁻¹ else 0
            from by simp only [maskedApprox, unifSuper, Nat.zero_add, mem_winFin]]
    by_cases hv : truncCleanReadout P numP g N m bits t e ≤ v.val
        ∧ v.val < truncCleanReadout P numP g N m bits t e + W
    · rw [if_pos hv, if_pos hv]
    · rw [if_neg hv, if_neg hv, Complex.normSq_zero, mul_zero]

/-- **Uniform-exponent corollary**: with amplitude `1/√(2^m)` on every `e < 2^m`, the target-register
    measurement distribution is the AVERAGE `(1/2^m)·∑_e ‖maskedApprox_{f̃(e)}(v)‖²` of the per-exponent
    masked windows. -/
theorem selectTruncModexp_singleTable_allE_uniform_target_marginal (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (W : Nat)
    (hP : ∀ e, e < 2 ^ m → ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1)
    (hnw : ∀ e, e < 2 ^ m → truncCleanReadout P numP g N m bits t e + W ≤ N / 2 ^ t)
    (v : Fin (2 ^ (accBits + 1))) :
    targetMarginalProb (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
        (uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
              (selectTruncModexp P ainvss numP w bits numWin g N m accBits t))
          * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
              ((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹ * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                    (selectTruncSeedInput accBits w bits numWin numP m e s)))
        v.val
      = (1 / (2 ^ m : ℝ)) * ∑ e ∈ Finset.range (2 ^ m),
          Complex.normSq (maskedApprox (2 ^ (accBits + 1)) 0
              (truncCleanReadout P numP g N m bits t e) W v) := by
  rw [selectTruncModexp_singleTable_allE_masked_target_marginal P ainvss numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t hQfit (fun _ => (Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) W hP hnw v,
      Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [show Complex.normSq ((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) = 1 / (2 ^ m : ℝ) by
        rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity), one_div]]

/-! ## The target-register Born marginal theorems pass the VERIFIER gate (axiom-clean). -/

#verify_clean natTargetVal_funbool
#verify_clean targetMarginalProb_basis_sum_weighted
#verify_clean basis_sum_normSq_weighted
#verify_clean decoderMarginalProb_basis_sum
#verify_clean expMarginalProb_basis_sum
#verify_clean rawExpMarginalProb_basis_sum
#verify_clean targetMarginalProb_basis_sum
#verify_clean selectTruncModexp_maskedApprox_target_marginal
#verify_clean selectTruncModexp_target_marginal_value
#verify_clean natExpVal_funbool
#verify_clean selectTruncModexp_exp_preserved
#verify_clean selectTruncModexp_singleTable_allE_masked_target_marginal
#verify_clean selectTruncModexp_singleTable_allE_uniform_target_marginal

end FormalRV.CFS

#verify_clean FormalRV.CFS.funbool_to_nat_div_mod
#verify_clean FormalRV.CFS.bitMSB_funbool_to_nat
#verify_clean FormalRV.CFS.sum_range_ite_add_eq
#verify_clean FormalRV.CFS.target_idx_lt_selectModexpDim
#verify_clean FormalRV.CFS.rawExpVal_funbool
#verify_clean FormalRV.CFS.natExpVal_lt
#verify_clean FormalRV.CFS.expMarginalProb_total_eq_normSq
