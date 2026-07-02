/-
  FormalRV.QFT.TwoRegisterQFT — EncodedTargetMarginal: the ENCODED-TARGET generalization of the two-register
  QFT post-oracle state.  Instead of a computational basis target `|tgt x y⟩`, the oracle writes an arbitrary
  ENCODED target `enc (tgt x y)` into the data register (`enc : ℕ → data vector`).  This is the paper-faithful
  shape for GE2021's coset-encoded residues: the target family is `cosetState`-encoded residues, not raw basis
  states.  Under an orthonormality hypothesis on `enc`, the ideal-QFT control marginal is the SAME `fiberCtrl`
  fibre sum as the basis-target theorem `prob_partial_meas_twoRegQFTMeasState`.

  CLOSED here (all kernel-clean): the state + QFT action + regroup-by-fibre + Born marginal, in two flavours —
  (i) the `ℕ`-target version (`prob_partial_meas_twoRegEncodedQFTMeasState`, requires enc orthonormal over the
  whole register), and (ii) §2's FINITE-LABEL version (`prob_partial_meas_twoRegLabelEncodedQFTMeasState`,
  requires orthonormality over a finite label type `ι` ONLY — the correct interface for the coset encoding,
  which is orthonormal only on canonical residues `Fin N`, discharged downstream by `cosetState_inner`).

  Reuse-only.  No sorry / new axioms / native_decide.  Coherent ideal-QFT semantic layer.
-/
import FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.TwoRegisterQFT

open scoped BigOperators
open FormalRV.Framework (uc_eval kron_vec basis_vector kron_vec_smul_left kron_vec_apply)
open FormalRV.SQIRPort (map_qubits uc_eval_control_register_circuit_kron_vec kron_vec_sum_left
  prob_partial_meas prob_partial_meas_basis_sum_kron_orth)

/-- **`kron_vec` distributes over a Finset-range left sum.**  Finset version of `kron_vec_sum_left`
    (which is stated only for Fintype `∑`). -/
theorem kron_vec_finset_sum_left {a b : Nat} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin (2 ^ a)) (Fin 1) ℂ) (φ : Matrix (Fin (2 ^ b)) (Fin 1) ℂ) :
    kron_vec (∑ y ∈ s, f y) φ = ∑ y ∈ s, kron_vec (f y) φ := by
  ext i j
  rw [Matrix.sum_apply, kron_vec_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun y _ => (kron_vec_apply (f y) φ i j).symm)

/-- **Encoded-target post-oracle state.**  `∑_{x,y} c x y · |x⟩_A|y⟩_B ⊗ enc(tgt x y)`, with an arbitrary data
    encoding `enc : ℕ → (2^t)-dim vector` (e.g. `cosetState` for GE2021's coset residues), NOT a raw
    `basis_vector`. -/
noncomputable def twoRegEncodedOracleState (a b t : ℕ) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ)
    (enc : ℕ → Matrix (Fin (2 ^ t)) (Fin 1) ℂ) : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ :=
  ∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ Finset.range (2 ^ b),
    c x y • kron_vec (controlBasis a b x y) (enc (tgt x y))

/-- **★ QFT ⊗ I_target action on the ENCODED-target state.**  Each control pair `|x⟩|y⟩` is replaced by its
    two-register inverse-QFT image `qftCtrlAmp a b x y`, the encoded target factor `enc(tgt x y)` untouched.
    Verbatim generalization of `twoRegQFTMeasState_action` (`enc` for `basis_vector`); `uc_eval_control_register_
    circuit_kron_vec` acts on the control block and leaves the (arbitrary) data factor. -/
theorem twoRegEncodedQFTMeasState_action (a b t : ℕ) (ha : 0 < a) (hb : 0 < b)
    (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) (enc : ℕ → Matrix (Fin (2 ^ t)) (Fin 1) ℂ) :
    uc_eval (liftedTwoRegQFT a b t) * twoRegEncodedOracleState a b t c tgt enc
      = ∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ Finset.range (2 ^ b),
          c x y • kron_vec (qftCtrlAmp a b x y) (enc (tgt x y)) := by
  unfold twoRegEncodedOracleState liftedTwoRegQFT
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Matrix.mul_smul]
  congr 1
  rw [uc_eval_control_register_circuit_kron_vec (twoRegQFT a b) (twoRegQFT_wellTyped a b ha hb)
        (controlBasis a b x y) (enc (tgt x y))]
  unfold controlBasis qftCtrlAmp
  rw [uc_eval_twoRegQFT_kron a b ha hb (basis_vector (2 ^ a) x) (basis_vector (2 ^ b) y)]

/-- **★ Regroup the encoded-target measured state by target fibre.**  `= ∑_i (fiberCtrl i) ⊗ enc(i)`, where
    `fiberCtrl` is the SAME control-amplitude fibre sum as the basis-target case (`enc` only appears as the data
    factor).  Needs `tgt x y < 2^t` so every `(x,y)` lands in exactly one fibre.  Via `kron_vec_sum_left`/
    `kron_vec_smul_left` (distribute) + `Fin.sum_univ_eq_sum_range` + `Finset.sum_fiberwise_of_maps_to`. -/
theorem twoRegEncodedQFTMeasState_regroup (a b t : ℕ) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ)
    (enc : ℕ → Matrix (Fin (2 ^ t)) (Fin 1) ℂ)
    (htgt : ∀ x, x < 2 ^ a → ∀ y, y < 2 ^ b → tgt x y < 2 ^ t) :
    (∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ Finset.range (2 ^ b),
        c x y • kron_vec (qftCtrlAmp a b x y) (enc (tgt x y)))
      = ∑ i : Fin (2 ^ t), kron_vec (fiberCtrl a b t c tgt i) (enc i.val) := by
  symm
  rw [show (∑ i : Fin (2 ^ t), kron_vec (fiberCtrl a b t c tgt i) (enc i.val))
        = ∑ i : Fin (2 ^ t), ∑ x ∈ Finset.range (2 ^ a),
            ∑ y ∈ (Finset.range (2 ^ b)).filter (fun y => tgt x y = i.val),
              c x y • kron_vec (qftCtrlAmp a b x y) (enc (tgt x y)) from by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold fiberCtrl
      rw [kron_vec_finset_sum_left]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [kron_vec_finset_sum_left]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [Finset.mem_filter] at hy
      rw [← hy.2, kron_vec_smul_left]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Finset.mem_range] at hx
  rw [Fin.sum_univ_eq_sum_range (fun iv => ∑ y ∈ (Finset.range (2 ^ b)).filter (fun y => tgt x y = iv),
        c x y • kron_vec (qftCtrlAmp a b x y) (enc (tgt x y))) (2 ^ t)]
  exact Finset.sum_fiberwise_of_maps_to
    (fun y hy => Finset.mem_range.mpr (htgt x hx y (Finset.mem_range.mp hy))) _

/-- **★★ Encoded-target ideal-QFT control marginal.**  If the encoding `enc` is ORTHONORMAL on the target
    values, the two-register-QFT control Born probability of outcome `(j,k)` equals the SAME target-fibre sum
    `∑_i ‖fiberCtrl … i (j,k)‖²` as the basis-target theorem — no dependence on the encoding beyond
    orthonormality.  Reuses `prob_partial_meas_basis_sum_kron_orth`. -/
theorem prob_partial_meas_twoRegEncodedQFTMeasState (a b t : ℕ) (ha : 0 < a) (hb : 0 < b)
    (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) (enc : ℕ → Matrix (Fin (2 ^ t)) (Fin 1) ℂ)
    (htgt : ∀ x, x < 2 ^ a → ∀ y, y < 2 ^ b → tgt x y < 2 ^ t)
    (horth : ∀ i i' : Fin (2 ^ t),
      (∑ z : Fin (2 ^ t), starRingEnd ℂ (enc i'.val z 0) * enc i.val z 0) = if i = i' then (1 : ℂ) else 0)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b)) (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a))
          (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (liftedTwoRegQFT a b t) * twoRegEncodedOracleState a b t c tgt enc)
      = ∑ i : Fin (2 ^ t), Complex.normSq
          (fiberCtrl a b t c tgt i
            (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  rw [twoRegEncodedQFTMeasState_action a b t ha hb c tgt enc,
      twoRegEncodedQFTMeasState_regroup a b t c tgt enc htgt]
  exact prob_partial_meas_basis_sum_kron_orth
    (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val
    (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).isLt
    (fun i => fiberCtrl a b t c tgt i) (fun i => enc i.val) horth

/-- **Compatibility: encoded target = basis target.**  Instantiating `enc v := |v⟩` makes the encoded
    oracle state DEFINITIONALLY the basis-target `twoRegOracleState`. -/
theorem twoRegEncodedOracleState_basis (a b t : ℕ) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) :
    twoRegEncodedOracleState a b t c tgt (fun v => basis_vector (2 ^ t) v)
      = twoRegOracleState a b t c tgt := rfl

/-- **★ Compatibility corollary.**  With `enc v := |v⟩` (basis encoding), the encoded-target marginal is
    exactly the basis-target headline `prob_partial_meas_twoRegQFTMeasState` (same fibre sum).  Delegates to
    the existing basis theorem — no `htgt` needed, since basis orthonormality is total. -/
theorem prob_partial_meas_twoRegEncodedQFTMeasState_basis (a b t : ℕ) (ha : 0 < a) (hb : 0 < b)
    (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b)) (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a))
          (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (liftedTwoRegQFT a b t)
          * twoRegEncodedOracleState a b t c tgt (fun v => basis_vector (2 ^ t) v))
      = ∑ i : Fin (2 ^ t), Complex.normSq
          (fiberCtrl a b t c tgt i
            (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  have hfold : uc_eval (liftedTwoRegQFT a b t)
        * twoRegEncodedOracleState a b t c tgt (fun v => basis_vector (2 ^ t) v)
      = twoRegQFTMeasState a b t c tgt := rfl
  rw [hfold]
  exact prob_partial_meas_twoRegQFTMeasState a b t ha hb c tgt j k hj hk

/-- **A `fiberCtrl` fibre vanishes above the target range.**  If every `tgt x y < n` and `n ≤ i.val`, the
    fibre `i` is empty (no `(x,y)` maps to it), so `fiberCtrl … i = 0`.  Used to reindex a full-register fibre
    sum down to the (finite) target range. -/
theorem fiberCtrl_eq_zero_of_target_lt (a b t : ℕ) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) (n : ℕ)
    (i : Fin (2 ^ t)) (hbound : ∀ x y, tgt x y < n) (hi : n ≤ i.val) :
    fiberCtrl a b t c tgt i = 0 := by
  unfold fiberCtrl
  refine Finset.sum_eq_zero (fun x _ => ?_)
  rw [Finset.filter_false_of_mem (fun y _ => Nat.ne_of_lt (lt_of_lt_of_le (hbound x y) hi)),
      Finset.sum_empty]

/-! ## §2. The FINITE-LABEL encoded target — the correct interface for a partially-orthonormal encoding.

  The `ℕ`-indexed version above forces orthonormality over the whole register `Fin (2^t)`, which a genuine
  coset encoding never satisfies (windows for `r` and `r+N` overlap; gap B2).  The fix: index the target by a
  finite LABEL type `ι` via `label : ℕ → ℕ → ι`, require orthonormality only over `ι`, and sum fibres over
  `ι`.  For the coset instantiation `ι = Fin N` and `enc r = cosetState … r.val`, so the orthonormality
  hypothesis is exactly the canonical-residue statement `cosetState_inner` supplies. -/

/-- **Fintype generalization of the orthogonal-sum Born formula.**  Same as `prob_partial_meas_basis_sum_
    kron_orth` but indexed by an arbitrary `Fintype ι` rather than `Fin r` — obtained by transporting along
    `Fintype.equivFin`. -/
theorem prob_partial_meas_basis_sum_kron_orth_fintype {p q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Nat) (h_s_lt : s < 2 ^ p)
    (α : ι → Matrix (Fin (2 ^ p)) (Fin 1) ℂ) (β : ι → Matrix (Fin (2 ^ q)) (Fin 1) ℂ)
    (h_orth : ∀ i i' : ι,
      (∑ y : Fin (2 ^ q), starRingEnd ℂ (β i' y 0) * β i y 0) = if i = i' then (1 : ℂ) else 0) :
    prob_partial_meas (basis_vector (2 ^ p) s)
        ((∑ i : ι, kron_vec (α i) (β i)) : Matrix (Fin (2 ^ (p + q))) (Fin 1) ℂ)
      = ∑ i : ι, Complex.normSq (α i ⟨s, h_s_lt⟩ 0) := by
  let e := Fintype.equivFin ι
  rw [← Equiv.sum_comp e.symm (fun i => kron_vec (α i) (β i)),
      ← Equiv.sum_comp e.symm (fun i => Complex.normSq (α i ⟨s, h_s_lt⟩ 0))]
  exact prob_partial_meas_basis_sum_kron_orth s h_s_lt (fun j => α (e.symm j)) (fun j => β (e.symm j))
    (fun j j' => by rw [h_orth (e.symm j) (e.symm j')]; congr 1; simp only [e.symm.injective.eq_iff])

/-- **Finite-label encoded post-oracle state.**  `∑_{x,y} c x y · |x⟩_A|y⟩_B ⊗ enc(label x y)`, where the data
    target is addressed by a finite LABEL `label x y : ι` (e.g. `ι = Fin N`, the canonical residue). -/
noncomputable def twoRegLabelEncodedOracleState (a b t : ℕ) {ι : Type*} (label : ℕ → ℕ → ι)
    (c : ℕ → ℕ → ℂ) (enc : ι → Matrix (Fin (2 ^ t)) (Fin 1) ℂ) :
    Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ :=
  ∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ Finset.range (2 ^ b),
    c x y • kron_vec (controlBasis a b x y) (enc (label x y))

/-- The control-register amplitude on the LABEL fibre `label x y = i`. -/
noncomputable def fiberCtrlLabel (a b : ℕ) {ι : Type*} [DecidableEq ι] (label : ℕ → ℕ → ι)
    (c : ℕ → ℕ → ℂ) (i : ι) : Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ :=
  ∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ (Finset.range (2 ^ b)).filter (fun y => label x y = i),
    c x y • qftCtrlAmp a b x y

/-- **★ QFT ⊗ I_target action (finite-label).**  Verbatim generalization of the `ℕ`-target action. -/
theorem twoRegLabelEncodedQFTMeasState_action (a b t : ℕ) (ha : 0 < a) (hb : 0 < b) {ι : Type*}
    (label : ℕ → ℕ → ι) (c : ℕ → ℕ → ℂ) (enc : ι → Matrix (Fin (2 ^ t)) (Fin 1) ℂ) :
    uc_eval (liftedTwoRegQFT a b t) * twoRegLabelEncodedOracleState a b t label c enc
      = ∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ Finset.range (2 ^ b),
          c x y • kron_vec (qftCtrlAmp a b x y) (enc (label x y)) := by
  unfold twoRegLabelEncodedOracleState liftedTwoRegQFT
  rw [Matrix.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Matrix.mul_smul]; congr 1
  rw [uc_eval_control_register_circuit_kron_vec (twoRegQFT a b) (twoRegQFT_wellTyped a b ha hb)
        (controlBasis a b x y) (enc (label x y))]
  unfold controlBasis qftCtrlAmp
  rw [uc_eval_twoRegQFT_kron a b ha hb (basis_vector (2 ^ a) x) (basis_vector (2 ^ b) y)]

/-- **★ Regroup by LABEL fibre.**  `= ∑_{i:ι} (fiberCtrlLabel i) ⊗ enc(i)`.  No target-bound hypothesis needed:
    every `(x,y)` lands in exactly one label fibre by `Finset.sum_fiberwise` over the finite `ι`. -/
theorem twoRegLabelEncodedQFTMeasState_regroup (a b t : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (label : ℕ → ℕ → ι) (c : ℕ → ℕ → ℂ) (enc : ι → Matrix (Fin (2 ^ t)) (Fin 1) ℂ) :
    (∑ x ∈ Finset.range (2 ^ a), ∑ y ∈ Finset.range (2 ^ b),
        c x y • kron_vec (qftCtrlAmp a b x y) (enc (label x y)))
      = ∑ i : ι, kron_vec (fiberCtrlLabel a b label c i) (enc i) := by
  symm
  rw [show (∑ i : ι, kron_vec (fiberCtrlLabel a b label c i) (enc i))
        = ∑ i : ι, ∑ x ∈ Finset.range (2 ^ a),
            ∑ y ∈ (Finset.range (2 ^ b)).filter (fun y => label x y = i),
              c x y • kron_vec (qftCtrlAmp a b x y) (enc (label x y)) from by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold fiberCtrlLabel
      rw [kron_vec_finset_sum_left]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [kron_vec_finset_sum_left]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [Finset.mem_filter] at hy
      rw [← hy.2, kron_vec_smul_left]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact Finset.sum_fiberwise (Finset.range (2 ^ b)) (fun y => label x y)
    (fun y => c x y • kron_vec (qftCtrlAmp a b x y) (enc (label x y)))

/-- **★★ Finite-label encoded ideal-QFT control marginal.**  If `enc` is orthonormal over the LABEL type `ι`
    ONLY (not the whole register), the two-register-QFT control Born marginal is the label-fibre sum
    `∑_{i:ι} ‖fiberCtrlLabel … i‖²`.  This is the correct interface for a coset encoding: `ι = Fin N`,
    orthonormality supplied by `cosetState_inner` on canonical residues.  Reuses the Fintype Born formula. -/
theorem prob_partial_meas_twoRegLabelEncodedQFTMeasState (a b t : ℕ) (ha : 0 < a) (hb : 0 < b)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (label : ℕ → ℕ → ι) (c : ℕ → ℕ → ℂ)
    (enc : ι → Matrix (Fin (2 ^ t)) (Fin 1) ℂ)
    (horth : ∀ i i' : ι,
      (∑ z : Fin (2 ^ t), starRingEnd ℂ (enc i' z 0) * enc i z 0) = if i = i' then (1 : ℂ) else 0)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b)) (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a))
          (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (liftedTwoRegQFT a b t) * twoRegLabelEncodedOracleState a b t label c enc)
      = ∑ i : ι, Complex.normSq
          (fiberCtrlLabel a b label c i
            (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  rw [twoRegLabelEncodedQFTMeasState_action a b t ha hb label c enc,
      twoRegLabelEncodedQFTMeasState_regroup a b t label c enc]
  exact prob_partial_meas_basis_sum_kron_orth_fintype
    (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val
    (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).isLt
    (fun i => fiberCtrlLabel a b label c i) enc horth

#verify_clean FormalRV.QFT.TwoRegisterQFT.twoRegEncodedQFTMeasState_action
#verify_clean FormalRV.QFT.TwoRegisterQFT.twoRegEncodedQFTMeasState_regroup
#verify_clean FormalRV.QFT.TwoRegisterQFT.prob_partial_meas_twoRegEncodedQFTMeasState
#verify_clean FormalRV.QFT.TwoRegisterQFT.prob_partial_meas_twoRegEncodedQFTMeasState_basis
#verify_clean FormalRV.QFT.TwoRegisterQFT.fiberCtrl_eq_zero_of_target_lt
#verify_clean FormalRV.QFT.TwoRegisterQFT.prob_partial_meas_basis_sum_kron_orth_fintype
#verify_clean FormalRV.QFT.TwoRegisterQFT.twoRegLabelEncodedQFTMeasState_action
#verify_clean FormalRV.QFT.TwoRegisterQFT.twoRegLabelEncodedQFTMeasState_regroup
#verify_clean FormalRV.QFT.TwoRegisterQFT.prob_partial_meas_twoRegLabelEncodedQFTMeasState

end FormalRV.QFT.TwoRegisterQFT
