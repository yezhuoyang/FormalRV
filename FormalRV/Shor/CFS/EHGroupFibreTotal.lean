/-
  FormalRV.Shor.CFS.EHGroupFibreTotal — the GROUP Born TOTAL normalization
  (`∑_{j,k} groupFibreSumPlus ≤ 1`, in fact `= 1`).

  This discharges the last scalar residual `hgroupTotal` used by
  `EHEmbeddedIdealPlus.ehEmbeddedIdealPlus_hφnorm` /
  `…_additive_instantiated`: the total two-register-QFT control Born
  marginal of the ACTUAL group oracle `ehCfsTarget g h N`, summed over
  ALL control outcomes `(j,k)`, is `≤ 1` (in fact `= 1`).

  The chain (all reuse):

  1. Per-outcome:  `groupFibreSumPlus ℓ m g h N bits j k`
       = `prob_partial_meas (basis (j,k)) (twoRegQFTMeasState …)`
     — `prob_partial_meas_twoRegQFTMeasState` (the fibre-sum), backwards.
  2. Completeness (`prob_partial_meas_control_total`, proved inline):
       `∑_{j,k} prob_partial_meas (basis (j,k)) ψ = ∑_I ‖ψ_I‖²`
     — the control outcomes `(j,k) ↦ kron_vec_combine j k` bijectively
       cover `Fin (2^(a+b))` (`kronEquiv`), each `prob_partial_meas`
       is the Born marginal `∑_y ‖ψ_{jointIdx …}‖²`
       (`prob_partial_meas_basis_eq`), and `sum_jointIdx_eq` re-packs
       the `(control, target)` double sum into the full register.
  3. Unitary:  `∑_I ‖twoRegQFTMeasState_I‖² = ∑_I ‖twoRegOracleState_I‖²`
     — `sum_normSq_uc_eval_preserved` on the well-typed `liftedTwoRegQFT`
       (`wellTyped_map_qubits_id_embed ∘ twoRegQFT_wellTyped`).
  4. Oracle norm (`twoRegOracleState_normSq_eq`, proved inline):
       `∑_I ‖twoRegOracleState c tgt _ I 0‖² = ∑_{x,y} ‖c x y‖²`
     — each control pair `|x⟩|y⟩` lands in a DISTINCT joint basis index
       `(x·2^b+y)·2^t + tgt x y` (needs `tgt x y < 2^t`), so the state is
       an orthogonal family of scaled basis vectors; Parseval collapses to
       `∑_{x,y} ‖c x y‖²`.  For `c = ehInput ℓ m` this is `1`.

  No `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.EHDirectPlusNoWrapReindex
import FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement
import FormalRV.QFT.TwoRegisterQFT.Circuit
import FormalRV.Shor.CFS.CoherentMaskedQPESuccess
import FormalRV.Shor.ApproxTransfer
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open scoped BigOperators Classical
open FormalRV.Framework (uc_eval kron_vec kron_vec_combine kron_vec_high kron_vec_low
  basis_vector kronEquiv)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.SQIRPort.ApproxTransfer (jointIdx prob_partial_meas_basis_eq sum_jointIdx_eq)
open FormalRV.QFT.TwoRegisterQFT (twoRegQFT twoRegQFT_wellTyped twoRegOracleState twoRegQFTMeasState
  liftedTwoRegQFT wellTyped_map_qubits_id_embed prob_partial_meas_twoRegQFTMeasState controlBasis)
open FormalRV.CFS.EHCfsTarget (ehCfsTarget ehCfsTarget_lt)
open FormalRV.Audit.Gidney2025.EkeraHastadCircuit (ehInput)

/-! ## §1. Control-register completeness of `prob_partial_meas`. -/

/-- **Control-register completeness.**  Summing the two-register control Born probability
    `prob_partial_meas (basis (j,k)) ψ` over ALL control outcomes `(j,k)` recovers the full-register
    squared norm of `ψ`.  Bijection `(j,k) ↦ kron_vec_combine j k` (`kronEquiv`) collapses the double
    control sum to a single `∑_s`; `prob_partial_meas_basis_eq` gives the Born marginal per `s`; and
    `sum_jointIdx_eq` re-packs `(control, target)` into the full register. -/
theorem prob_partial_meas_control_total (a b t : ℕ)
    (ψ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) :
    ∑ j : Fin (2 ^ a), ∑ k : Fin (2 ^ b),
        prob_partial_meas
          (basis_vector (2 ^ (a + b)) (kron_vec_combine j k).val) ψ
      = ∑ I : Fin (2 ^ ((a + b) + t)), Complex.normSq (ψ I 0) := by
  have h_dvd : (2 ^ (a + b) : ℕ) ∣ (2 ^ ((a + b) + t) : ℕ) :=
    pow_dvd_pow 2 (Nat.le_add_right (a + b) t)
  have h_div : (2 ^ ((a + b) + t)) / (2 ^ (a + b)) = 2 ^ t := by
    rw [pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos (a + b))]
  -- Collapse the (j,k) double sum into a single control index s via kronEquiv.
  rw [← Fintype.sum_prod_type']
  rw [show (∑ p : Fin (2 ^ a) × Fin (2 ^ b),
            prob_partial_meas (basis_vector (2 ^ (a + b)) (kron_vec_combine p.1 p.2).val) ψ)
        = ∑ s : Fin (2 ^ (a + b)),
            prob_partial_meas (basis_vector (2 ^ (a + b)) s.val) ψ from
      Equiv.sum_comp (kronEquiv a b)
        (fun s => prob_partial_meas (basis_vector (2 ^ (a + b)) s.val) ψ)]
  -- Now: ∑_s prob_partial_meas (basis s) ψ = ∑_I ‖ψ_I‖².
  -- Per s: the Born marginal over the target register.
  rw [show (∑ s : Fin (2 ^ (a + b)),
            prob_partial_meas (basis_vector (2 ^ (a + b)) s.val) ψ)
        = ∑ s : Fin (2 ^ (a + b)),
            ∑ y : Fin ((2 ^ ((a + b) + t)) / (2 ^ (a + b))),
              Complex.normSq (ψ (jointIdx h_dvd s y) 0) from
      Finset.sum_congr rfl (fun s _ => prob_partial_meas_basis_eq ψ s h_dvd)]
  -- Re-pack (control, target) into the full register.
  exact sum_jointIdx_eq h_dvd (fun I => Complex.normSq (ψ I 0))

/-! ## §2. The abstract post-oracle state squared norm. -/

/-- The joint basis index of a control pair `(x,y)` in the post-oracle state:
    `(x·2^b + y)·2^t + tgt x y`.  For domain pairs (`x<2^a`, `y<2^b`, `tgt x y<2^t`) these lie in
    `Fin (2^((a+b)+t))` and are pairwise distinct (the control block `⌊·/2^t⌋ = x·2^b+y` decodes `(x,y)`). -/
private def oracleIdx (b t : ℕ) (tgt : ℕ → ℕ → ℕ) (x y : ℕ) : ℕ :=
  (x * 2 ^ b + y) * 2 ^ t + tgt x y

/-- **The post-oracle state entry as an indicator double-sum.**  At full-register index `I`,
    `twoRegOracleState … I 0 = ∑_{x,y} c x y · [I = oracleIdx x y]` — each control pair contributes a
    single scaled basis vector at its joint index. -/
private theorem twoRegOracleState_entry (a b t : ℕ) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ)
    (htgt : ∀ x, x < 2 ^ a → ∀ y, y < 2 ^ b → tgt x y < 2 ^ t)
    (I : Fin (2 ^ ((a + b) + t))) :
    twoRegOracleState a b t c tgt I 0
      = ∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ Finset.range (2 ^ b),
          c x y * (if I.val = oracleIdx b t tgt x y then (1 : ℂ) else 0) := by
  unfold twoRegOracleState controlBasis
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  congr 1
  -- kron_vec (kron_vec |x⟩ |y⟩) |tgt x y⟩ at I = product of three basis indicators.
  rw [FormalRV.Framework.kron_vec_apply, FormalRV.Framework.kron_vec_apply,
      FormalRV.Framework.basis_vector_apply, FormalRV.Framework.basis_vector_apply,
      FormalRV.Framework.basis_vector_apply]
  -- Decode the three projections of I against (x, y, tgt x y).
  have hxlt : x < 2 ^ a := Finset.mem_range.mp hx
  have hylt : y < 2 ^ b := Finset.mem_range.mp hy
  have htlt : tgt x y < 2 ^ t := htgt x hxlt y hylt
  -- projection values.
  have hlow : (kron_vec_low I : Fin (2 ^ t)).val = I.val % 2 ^ t := rfl
  have hmid : (kron_vec_low (kron_vec_high I) : Fin (2 ^ b)).val = (I.val / 2 ^ t) % 2 ^ b := rfl
  have hhi : (kron_vec_high (kron_vec_high I) : Fin (2 ^ a)).val = I.val / 2 ^ t / 2 ^ b := rfl
  rw [hlow, hmid, hhi]
  unfold oracleIdx
  -- I = (x·2^b + y)·2^t + tgt x y  ↔  the three projections match (x, y, tgt x y).
  by_cases hI : I.val = (x * 2 ^ b + y) * 2 ^ t + tgt x y
  · rw [if_pos hI]
    have hq : I.val / 2 ^ t = x * 2 ^ b + y := by
      rw [hI, mul_comm, Nat.mul_add_div (Nat.two_pow_pos t), Nat.div_eq_of_lt htlt, add_zero]
    have hr : I.val % 2 ^ t = tgt x y := by
      rw [hI, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt htlt]
    have e1 : I.val % 2 ^ t = tgt x y := hr
    have e2 : (I.val / 2 ^ t) % 2 ^ b = y := by
      rw [hq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hylt]
    have e3 : I.val / 2 ^ t / 2 ^ b = x := by
      rw [hq, add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hylt, zero_add]
    rw [if_pos e3, if_pos e2, if_pos e1, mul_one, mul_one]
  · rw [if_neg hI]
    -- If any projection mismatches, I ≠ oracleIdx; contrapose.
    by_cases e3 : I.val / 2 ^ t / 2 ^ b = x
    · by_cases e2 : (I.val / 2 ^ t) % 2 ^ b = y
      · by_cases e1 : I.val % 2 ^ t = tgt x y
        · exfalso; apply hI
          -- reconstruct I from its projections
          have hrec : I.val = (I.val / 2 ^ t / 2 ^ b * 2 ^ b + (I.val / 2 ^ t) % 2 ^ b) * 2 ^ t
              + I.val % 2 ^ t := by
            rw [Nat.div_add_mod' (I.val / 2 ^ t) (2 ^ b), Nat.div_add_mod' I.val (2 ^ t)]
          rw [hrec, e1, e2, e3]
        · rw [if_neg e1, mul_zero]
      · rw [if_neg e2, mul_zero, zero_mul]
    · rw [if_neg e3, zero_mul, zero_mul]

/-- `oracleIdx` is injective on the domain (`x<2^a`, `y<2^b`, targets `<2^t`): the joint index
    `(x·2^b+y)·2^t + tgt x y` determines `(x,y)` via `⌊·/2^t/2^b⌋ = x`, `⌊·/2^t⌋%2^b = y`. -/
private theorem oracleIdx_inj (a b t : ℕ) (tgt : ℕ → ℕ → ℕ)
    (htgt : ∀ x, x < 2 ^ a → ∀ y, y < 2 ^ b → tgt x y < 2 ^ t)
    (x x' y y' : ℕ) (hx : x < 2 ^ a) (hy : y < 2 ^ b) (hx' : x' < 2 ^ a) (hy' : y' < 2 ^ b)
    (heq : oracleIdx b t tgt x y = oracleIdx b t tgt x' y') : x = x' ∧ y = y' := by
  unfold oracleIdx at heq
  have htlt := htgt x hx y hy
  have htlt' := htgt x' hx' y' hy'
  -- Extract y and x by the /,% decoding of the shared value.
  have hyv : y = y' := by
    have h1 : ((x * 2 ^ b + y) * 2 ^ t + tgt x y) / 2 ^ t % 2 ^ b = y := by
      rw [add_comm ((x * 2 ^ b + y) * 2 ^ t), Nat.add_mul_div_right _ _ (Nat.two_pow_pos t),
          Nat.div_eq_of_lt htlt, zero_add, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt hy]
    have h2 : ((x' * 2 ^ b + y') * 2 ^ t + tgt x' y') / 2 ^ t % 2 ^ b = y' := by
      rw [add_comm ((x' * 2 ^ b + y') * 2 ^ t), Nat.add_mul_div_right _ _ (Nat.two_pow_pos t),
          Nat.div_eq_of_lt htlt', zero_add, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt hy']
    rw [← h1, ← h2, heq]
  have hxv : x = x' := by
    have h1 : ((x * 2 ^ b + y) * 2 ^ t + tgt x y) / 2 ^ t / 2 ^ b = x := by
      rw [add_comm ((x * 2 ^ b + y) * 2 ^ t), Nat.add_mul_div_right _ _ (Nat.two_pow_pos t),
          Nat.div_eq_of_lt htlt, zero_add, add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b),
          Nat.div_eq_of_lt hy, zero_add]
    have h2 : ((x' * 2 ^ b + y') * 2 ^ t + tgt x' y') / 2 ^ t / 2 ^ b = x' := by
      rw [add_comm ((x' * 2 ^ b + y') * 2 ^ t), Nat.add_mul_div_right _ _ (Nat.two_pow_pos t),
          Nat.div_eq_of_lt htlt', zero_add, add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b),
          Nat.div_eq_of_lt hy', zero_add]
    rw [← h1, ← h2, heq]
  exact ⟨hxv, hyv⟩

/-- **The abstract post-oracle state squared norm.**  Since each control pair `(x,y)` lands in a
    DISTINCT joint basis index `oracleIdx x y` (`oracleIdx_inj`), the post-oracle state is an
    orthogonal family of scaled basis vectors and Parseval collapses its total squared norm to
    `∑_{x,y} ‖c x y‖²`.  Proof: pointwise `‖state_I‖² = ∑_{x,y} ‖c x y‖²·[I = oracleIdx x y]`
    (only one indicator can fire), then swap sums and count `∑_I [I = oracleIdx x y] = 1`. -/
theorem twoRegOracleState_normSq_eq (a b t : ℕ) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ)
    (htgt : ∀ x, x < 2 ^ a → ∀ y, y < 2 ^ b → tgt x y < 2 ^ t) :
    ∑ I : Fin (2 ^ ((a + b) + t)), Complex.normSq (twoRegOracleState a b t c tgt I 0)
      = ∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ Finset.range (2 ^ b), Complex.normSq (c x y) := by
  -- Pointwise: ‖state_I‖² = ∑_{x,y} ‖c x y‖² · [I = oracleIdx x y].
  have hpt : ∀ I : Fin (2 ^ ((a + b) + t)),
      Complex.normSq (twoRegOracleState a b t c tgt I 0)
        = ∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ Finset.range (2 ^ b),
            Complex.normSq (c x y) * (if I.val = oracleIdx b t tgt x y then (1 : ℝ) else 0) := by
    intro I
    rw [twoRegOracleState_entry a b t c tgt htgt I]
    by_cases hex : ∃ x ∈ Finset.range (2 ^ a), ∃ y ∈ Finset.range (2 ^ b),
        I.val = oracleIdx b t tgt x y
    · obtain ⟨x0, hx0, y0, hy0, hI0⟩ := hex
      -- The double sum selects the single (x0,y0) term on both sides.
      rw [Finset.sum_eq_single x0
            (fun x hx hxne => Finset.sum_eq_zero (fun y hy => ?_))
            (fun h => absurd hx0 h),
          Finset.sum_eq_single y0
            (fun y hy hyne => ?_) (fun h => absurd hy0 h)]
      · -- main (x0,y0): both sides pick c x0 y0 · 1.
        rw [if_pos hI0, mul_one]
        rw [Finset.sum_eq_single x0
              (fun x hx hxne => Finset.sum_eq_zero (fun y hy => ?_))
              (fun h => absurd hx0 h),
            Finset.sum_eq_single y0
              (fun y hy hyne => ?_) (fun h => absurd hy0 h)]
        · rw [if_pos hI0, mul_one]
        · rw [if_neg (fun hI => hyne ((oracleIdx_inj a b t tgt htgt x0 x0 y y0
              (Finset.mem_range.mp hx0) (Finset.mem_range.mp hy) (Finset.mem_range.mp hx0)
              (Finset.mem_range.mp hy0) (hI.symm.trans hI0)).2)), mul_zero]
        · rw [if_neg (fun hI => hxne ((oracleIdx_inj a b t tgt htgt x x0 y y0
              (Finset.mem_range.mp hx) (Finset.mem_range.mp hy) (Finset.mem_range.mp hx0)
              (Finset.mem_range.mp hy0) (hI.symm.trans hI0)).1)), mul_zero]
      · rw [if_neg (fun hI => hyne ((oracleIdx_inj a b t tgt htgt x0 x0 y y0
            (Finset.mem_range.mp hx0) (Finset.mem_range.mp hy) (Finset.mem_range.mp hx0)
            (Finset.mem_range.mp hy0) (hI.symm.trans hI0)).2)), mul_zero]
      · rw [if_neg (fun hI => hxne ((oracleIdx_inj a b t tgt htgt x x0 y y0
            (Finset.mem_range.mp hx) (Finset.mem_range.mp hy) (Finset.mem_range.mp hx0)
            (Finset.mem_range.mp hy0) (hI.symm.trans hI0)).1)), mul_zero]
    · -- No (x,y) matches I: both the amplitude sum and the RHS indicator sum are 0.
      simp only [not_exists] at hex
      replace hex : ∀ x, x ∈ Finset.range (2 ^ a) → ∀ y, y ∈ Finset.range (2 ^ b) →
          I.val ≠ oracleIdx b t tgt x y := by
        intro x hx y hy hI
        exact hex x ⟨hx, y, hy, hI⟩
      rw [show (∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ Finset.range (2 ^ b),
              c x y * (if I.val = oracleIdx b t tgt x y then (1 : ℂ) else 0)) = 0 from
          Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (fun y hy => by
            rw [if_neg (hex x hx y hy), mul_zero])), Complex.normSq_zero]
      exact (Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (fun y hy => by
        rw [if_neg (hex x hx y hy), mul_zero]))).symm
  rw [Finset.sum_congr rfl (fun I _ => hpt I)]
  -- Swap sums, then count ∑_I [I = oracleIdx x y] = 1 (the index is in range).
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [← Finset.mul_sum]
  have hone : ∑ I : Fin (2 ^ ((a + b) + t)),
      (if I.val = oracleIdx b t tgt x y then (1 : ℝ) else 0) = 1 := by
    have hlt : oracleIdx b t tgt x y < 2 ^ ((a + b) + t) := by
      unfold oracleIdx
      have hxlt := Finset.mem_range.mp hx
      have hylt := Finset.mem_range.mp hy
      have htlt := htgt x hxlt y hylt
      calc (x * 2 ^ b + y) * 2 ^ t + tgt x y
          < (x * 2 ^ b + y) * 2 ^ t + 2 ^ t := by omega
        _ = (x * 2 ^ b + y + 1) * 2 ^ t := by ring
        _ ≤ (2 ^ a * 2 ^ b) * 2 ^ t := by
            have : x * 2 ^ b + y + 1 ≤ 2 ^ a * 2 ^ b := by
              have : x * 2 ^ b + y < 2 ^ a * 2 ^ b := by
                calc x * 2 ^ b + y < x * 2 ^ b + 2 ^ b := by omega
                  _ = (x + 1) * 2 ^ b := by ring
                  _ ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_right _ hxlt
              omega
            exact Nat.mul_le_mul_right _ this
        _ = 2 ^ ((a + b) + t) := by rw [← pow_add, ← pow_add]
    rw [Finset.sum_eq_single (⟨oracleIdx b t tgt x y, hlt⟩ : Fin (2 ^ ((a + b) + t)))]
    · rw [if_pos rfl]
    · intro I _ hIne
      rw [if_neg (fun hIeq => hIne (Fin.ext hIeq))]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hone, mul_one]

/-! ## §3. The `ehInput` coefficient is normalized. -/

/-- **The EH uniform input coefficient is normalized over the two control registers.**
    `∑_{x<2^(ℓ+m)} ∑_{y<2^ℓ} ‖ehInput ℓ m x y‖² = 1` — `ehInput` is the constant `1/√(2^(2ℓ+m))` and there are
    `2^(ℓ+m)·2^ℓ = 2^(2ℓ+m)` control pairs. -/
theorem ehInput_normSq_range_sum (ℓ m : ℕ) :
    ∑ x ∈ Finset.range (2 ^ (ℓ + m)), ∑ y ∈ Finset.range (2 ^ ℓ),
        Complex.normSq (ehInput ℓ m x y) = 1 := by
  have hval : ∀ x y : ℕ, Complex.normSq (ehInput ℓ m x y) = ((2 : ℝ) ^ (2 * ℓ + m))⁻¹ := by
    intro x y; unfold ehInput
    rw [one_div, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]
  simp_rw [hval, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [show ((2 ^ (ℓ + m) : ℕ) : ℝ) = (2 : ℝ) ^ (ℓ + m) by push_cast; ring,
      show ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ by push_cast; ring,
      ← mul_assoc, ← pow_add, show ℓ + m + ℓ = 2 * ℓ + m by ring]
  exact mul_inv_cancel₀ (by positivity)

/-! ## §4. The GROUP Born TOTAL normalization (headline). -/

/-- **★★★ GROUP BORN TOTAL = 1.**  Summed over ALL control outcomes `(j,k)`, the two-register-QFT control
    Born marginal of the ACTUAL group oracle `ehCfsTarget g h N` is EXACTLY `1`.  Chain: per-outcome the
    marginal is `groupFibreSumPlus = prob_partial_meas (basis (j,k)) (twoRegQFTMeasState …)`
    (`prob_partial_meas_twoRegQFTMeasState`); control-register completeness
    (`prob_partial_meas_control_total`) collapses `∑_{j,k}` to the full-register squared norm of the
    measured state; unitary preservation of the well-typed `liftedTwoRegQFT`
    (`sum_normSq_uc_eval_preserved`) pulls it back to the pre-QFT oracle state; and the oracle-state norm
    is the input coefficient norm (`twoRegOracleState_normSq_eq`), `= 1` for `ehInput`
    (`ehInput_normSq_range_sum`).  Requires `0 < ℓ+m`, `0 < ℓ`, `N ≤ 2^bits`, `0 < N`. -/
theorem groupFibreSumPlus_total_eq_one (ℓ m g h N bits : ℕ)
    (hℓm : 0 < ℓ + m) (hℓ : 0 < ℓ) (hN : 0 < N) (hbits : N ≤ 2 ^ bits) :
    ∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
        EHDirectPlusNoWrapReindex.groupFibreSumPlus ℓ m g h N bits j.val k.val j.isLt k.isLt = 1 := by
  -- target-range bound: ehCfsTarget < N ≤ 2^bits.
  have htgt : ∀ x, x < 2 ^ (ℓ + m) → ∀ y, y < 2 ^ ℓ → ehCfsTarget g h N x y < 2 ^ bits :=
    fun x _ y _ => lt_of_lt_of_le (ehCfsTarget_lt g h N x y hN) hbits
  -- Step 1: per-outcome, groupFibreSumPlus = prob_partial_meas (basis (j,k)) (measured state).
  rw [show (∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
          EHDirectPlusNoWrapReindex.groupFibreSumPlus ℓ m g h N bits j.val k.val j.isLt k.isLt)
        = ∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
            prob_partial_meas
              (FormalRV.SQIRPort.basis_vector (2 ^ ((ℓ + m) + ℓ))
                (kron_vec_combine (⟨j.val, j.isLt⟩ : Fin (2 ^ (ℓ + m)))
                  (⟨k.val, k.isLt⟩ : Fin (2 ^ ℓ))).val)
              (twoRegQFTMeasState (ℓ + m) ℓ bits (ehInput ℓ m) (ehCfsTarget g h N)) from by
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
      unfold EHDirectPlusNoWrapReindex.groupFibreSumPlus
      rw [← prob_partial_meas_twoRegQFTMeasState (ℓ + m) ℓ bits hℓm hℓ
            (ehInput ℓ m) (ehCfsTarget g h N) j.val k.val j.isLt k.isLt]]
  -- normalize the ⟨j.val, j.isLt⟩ back to j (Fin.eta) and SQIRPort basis to Framework basis.
  simp only [Fin.eta, FormalRV.SQIRPort.basis_vector]
  -- Step 2: control-register completeness.
  rw [prob_partial_meas_control_total (ℓ + m) ℓ bits
        (twoRegQFTMeasState (ℓ + m) ℓ bits (ehInput ℓ m) (ehCfsTarget g h N))]
  -- Step 3: unitary preservation — pull the norm back through liftedTwoRegQFT.
  unfold twoRegQFTMeasState
  rw [sum_normSq_uc_eval_preserved (liftedTwoRegQFT (ℓ + m) ℓ bits)
        (wellTyped_map_qubits_id_embed (Nat.le_add_right ((ℓ + m) + ℓ) bits)
          (twoRegQFT (ℓ + m) ℓ) (twoRegQFT_wellTyped (ℓ + m) ℓ hℓm hℓ))
        (twoRegOracleState (ℓ + m) ℓ bits (ehInput ℓ m) (ehCfsTarget g h N))]
  -- Step 4: oracle-state norm = input coefficient norm = 1.
  rw [twoRegOracleState_normSq_eq (ℓ + m) ℓ bits (ehInput ℓ m) (ehCfsTarget g h N) htgt]
  exact ehInput_normSq_range_sum ℓ m

/-- **★★★ GROUP BORN TOTAL ≤ 1 (`hgroupTotal`).**  The scalar sub-normalization residual consumed by
    `EHEmbeddedIdealPlus.ehEmbeddedIdealPlus_hφnorm` / `…_additive_instantiated`: the ALL-pair group
    Born marginal is `≤ 1`.  Immediate from `groupFibreSumPlus_total_eq_one`. -/
theorem groupFibreSumPlus_total_le_one (ℓ m g h N bits : ℕ)
    (hℓm : 0 < ℓ + m) (hℓ : 0 < ℓ) (hN : 0 < N) (hbits : N ≤ 2 ^ bits) :
    ∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
        EHDirectPlusNoWrapReindex.groupFibreSumPlus ℓ m g h N bits j.val k.val j.isLt k.isLt ≤ 1 :=
  le_of_eq (groupFibreSumPlus_total_eq_one ℓ m g h N bits hℓm hℓ hN hbits)

/-! ## §5. Verifier gates. -/
#verify_clean FormalRV.CFS.prob_partial_meas_control_total
#verify_clean FormalRV.CFS.twoRegOracleState_normSq_eq
#verify_clean FormalRV.CFS.ehInput_normSq_range_sum
#verify_clean FormalRV.CFS.groupFibreSumPlus_total_eq_one
#verify_clean FormalRV.CFS.groupFibreSumPlus_total_le_one

end FormalRV.CFS
