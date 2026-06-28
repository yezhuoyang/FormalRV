/-
  FormalRV.Shor.TwoRegFullMulInputMarginal — Task 4C step B: the control Born-marginal of the
  full-footprint QFT-measured state, via REDUCTION to the existing compact pipeline.

  Linchpin: `f_to_vec n f = basis_vector (2^n) (funbool_to_nat n f)` DEFINITIONALLY.  Hence the honest
  full-footprint state `twoRegFullMulInputState … tgt` IS the compact `twoRegOracleState a b foot c tgt'`
  at data width `foot = modNMulFoot …` with encoded target index `tgt' x y = funbool_to_nat foot
  (mulInputOf … (tgt x y))`.  So after `liftedTwoRegQFT a b foot` it IS `twoRegQFTMeasState a b foot c tgt'`,
  and its control Born marginal is the EXISTING `prob_partial_meas_twoRegQFTMeasState` fibre sum — no new
  regroup/orthogonality proof needed (maximal reuse).

  The numeric equivalence to the width-`bits` compact target is now ALSO CLOSED here
  (`prob_partial_meas_twoRegFullMulInput_eq_compact`): the `foot`-fibres are reindexed back to the `bits`-fibres
  via the injectivity of `footTargetIdx` on residues `< 2^bits` (`footTargetIdx_inj_of_lt`,
  `fiberCtrl_foot_reindex`), and a single composed circuit `ladderThenQFT` packages ladder ; lifted-QFT.
  STILL OPEN (separate, larger targets): the analytic `GoodGroupFibreSumBound` (mod-`r` Lemma 7) and the weld
  to the optimized GE2021 nested exponent-window/coset/runway resource circuit.

  Reuse only: `twoRegOracleState`/`twoRegQFTMeasState`/`fiberCtrl`/`prob_partial_meas_twoRegQFTMeasState`
  (QFT), `twoRegFullMulInputState` (Shor), `f_to_vec` def, `funbool_to_nat(_lt)`.  No sorry/axioms/native.
-/
import FormalRV.Shor.TwoRegFullMulInputState
import FormalRV.Shor.MulInputFootprintReadout
import FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.TwoRegFullMulInputMarginal

open FormalRV.Framework (uc_eval basis_vector kron_vec_combine funbool_to_nat funbool_to_nat_lt)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.BQAlgo (cuccaroAdder)
open FormalRV.Shor.WindowedCircuit (mulInputOf)
open FormalRV.Shor.WindowedModNMulFootprint (modNMulFoot)
open FormalRV.QFT.TwoRegisterQFT
  (twoRegOracleState twoRegQFTMeasState liftedTwoRegQFT fiberCtrl prob_partial_meas_twoRegQFTMeasState)
open FormalRV.Shor.TwoRegFullMulInputState
  (twoRegFullMulInputState twoRegWindowedModexpLadder_on_fullMulInputState)
open FormalRV.Shor.TwoRegWindowedModexpLadder (twoRegWindowedModexpLadder)
open FormalRV.BQAlgo (decodeReg)
open FormalRV.Shor.WindowedCircuit (decodeReg_eq_mod_of_testBit)
open FormalRV.Shor.MulInputFootprintReadout
  (yRegIdx mulInputOf_yReg_testBit mulInputOf_yReg_decode)
open FormalRV.Framework (funbool_to_nat_agree)

/-- The basis-vector index that `f_to_vec foot (mulInputOf … v)` occupies. -/
noncomputable def footTargetIdx (w bits numWin v : Nat) : Nat :=
  funbool_to_nat (modNMulFoot w bits numWin) (mulInputOf cuccaroAdder w bits numWin v)

theorem footTargetIdx_lt (w bits numWin v : Nat) :
    footTargetIdx w bits numWin v < 2 ^ modNMulFoot w bits numWin :=
  funbool_to_nat_lt _ _

/-- **The honest full-footprint state IS a compact `twoRegOracleState` at width `foot`** with encoded
    target `footTargetIdx ∘ tgt` — because `f_to_vec = basis_vector ∘ funbool_to_nat` definitionally. -/
theorem twoRegFullMulInputState_eq_oracleState
    (w bits N numWin a b : Nat) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) :
    twoRegFullMulInputState w bits N numWin a b c tgt
      = twoRegOracleState a b (modNMulFoot w bits numWin) c
          (fun x y => footTargetIdx w bits numWin (tgt x y)) := by
  rfl

/-- **Task 4C step B (full-footprint marginal in fibreCtrl form).**  The control Born probability of the
    QFT-measured full-footprint state equals the target-fibre sum — the SAME `fiberCtrl` formula the compact
    consumer `prob_partial_meas_twoRegQFTMeasState` produces, at data width `foot` with the encoded target. -/
theorem prob_partial_meas_twoRegFullMulInput
    (w bits N numWin a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (liftedTwoRegQFT a b (modNMulFoot w bits numWin))
          * twoRegFullMulInputState w bits N numWin a b c tgt)
      = ∑ i : Fin (2 ^ modNMulFoot w bits numWin),
          Complex.normSq
            (fiberCtrl a b (modNMulFoot w bits numWin) c
              (fun x y => footTargetIdx w bits numWin (tgt x y)) i
              (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  rw [twoRegFullMulInputState_eq_oracleState w bits N numWin a b c tgt,
      show uc_eval (liftedTwoRegQFT a b (modNMulFoot w bits numWin))
            * twoRegOracleState a b (modNMulFoot w bits numWin) c
                (fun x y => footTargetIdx w bits numWin (tgt x y))
          = twoRegQFTMeasState a b (modNMulFoot w bits numWin) c
                (fun x y => footTargetIdx w bits numWin (tgt x y)) from rfl]
  exact prob_partial_meas_twoRegQFTMeasState a b (modNMulFoot w bits numWin) ha hb c
    (fun x y => footTargetIdx w bits numWin (tgt x y)) j k hj hk

/-! ## Width-`bits` reindex: collapse the `foot`-fibres back to the compact `bits`-fibres. -/

/-- The y-register bit positions lie inside the footprint (`cuccaroAdder.span bits = 2·bits+1`). -/
theorem yRegIdx_lt_foot (w bits numWin i : Nat) (hbits : numWin * w = bits) (hi : i < bits) :
    yRegIdx cuccaroAdder w bits i < modNMulFoot w bits numWin := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  unfold yRegIdx modNMulFoot
  rw [hspan]; omega

/-- **`footTargetIdx` is injective on residues `< 2^bits`.**  Two footprint encodings with equal
    `funbool_to_nat` value agree on `[0,foot)` (`funbool_to_nat_agree`), in particular on the y-register
    (`yRegIdx_lt_foot`), so they decode to the same residue (`mulInputOf_yReg_testBit`/`decode`). -/
theorem footTargetIdx_inj_of_lt (w bits numWin v₁ v₂ : Nat) (hbits : numWin * w = bits)
    (h₁ : v₁ < 2 ^ bits) (h₂ : v₂ < 2 ^ bits)
    (heq : footTargetIdx w bits numWin v₁ = footTargetIdx w bits numWin v₂) : v₁ = v₂ := by
  unfold footTargetIdx at heq
  have hagree := funbool_to_nat_agree (modNMulFoot w bits numWin) _ _ heq
  have key : decodeReg (yRegIdx cuccaroAdder w bits) bits
      (mulInputOf cuccaroAdder w bits numWin v₂) = v₁ % 2 ^ bits := by
    apply decodeReg_eq_mod_of_testBit
    intro i hi
    rw [← mulInputOf_yReg_testBit cuccaroAdder w bits numWin v₁ hbits i hi]
    exact (hagree (yRegIdx cuccaroAdder w bits i) (yRegIdx_lt_foot w bits numWin i hbits hi)).symm
  rw [mulInputOf_yReg_decode cuccaroAdder w bits numWin v₂ hbits,
      Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt h₁] at key
  exact key.symm

/-- The injection of the compact `bits`-fibre indices into the full `foot`-fibre indices. -/
noncomputable def footTargetFin (w bits numWin : Nat) (i : Fin (2 ^ bits)) :
    Fin (2 ^ modNMulFoot w bits numWin) :=
  ⟨footTargetIdx w bits numWin i.val, footTargetIdx_lt w bits numWin i.val⟩

theorem footTargetFin_injective (w bits numWin : Nat) (hbits : numWin * w = bits) :
    Function.Injective (footTargetFin w bits numWin) := by
  intro i₁ i₂ h
  have hv : footTargetIdx w bits numWin i₁.val = footTargetIdx w bits numWin i₂.val := by
    have := congrArg Fin.val h; simpa [footTargetFin] using this
  exact Fin.ext (footTargetIdx_inj_of_lt w bits numWin i₁.val i₂.val hbits i₁.isLt i₂.isLt hv)

/-- A `foot`-fibre on the image index `footTargetFin i'` is exactly the compact `bits`-fibre `i'`
    (the filter `footTargetIdx (tgt x y) = footTargetIdx i'` collapses to `tgt x y = i'` by injectivity). -/
theorem fiberCtrl_foot_eq_bits (w bits numWin a b : Nat) (hbits : numWin * w = bits)
    (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) (htgt : ∀ x y, tgt x y < 2 ^ bits) (i' : Fin (2 ^ bits)) :
    fiberCtrl a b (modNMulFoot w bits numWin) c
        (fun x y => footTargetIdx w bits numWin (tgt x y)) (footTargetFin w bits numWin i')
      = fiberCtrl a b bits c tgt i' := by
  unfold fiberCtrl
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.sum_congr ?_ (fun y _ => rfl)
  apply Finset.filter_congr
  intro y hy
  rw [Finset.mem_range] at hy
  simp only [footTargetFin]
  constructor
  · intro he; exact footTargetIdx_inj_of_lt w bits numWin (tgt x y) i'.val hbits (htgt x y) i'.isLt he
  · intro he; rw [he]

/-- **Fibre reindex.**  The `foot`-fibre Born sum collapses to the compact `bits`-fibre Born sum: image
    fibres match (`fiberCtrl_foot_eq_bits`), off-image fibres are empty hence zero. -/
theorem fiberCtrl_foot_reindex (w bits numWin a b : Nat) (hbits : numWin * w = bits)
    (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) (htgt : ∀ x y, tgt x y < 2 ^ bits)
    (v0 : Fin (2 ^ (a + b))) :
    (∑ i : Fin (2 ^ modNMulFoot w bits numWin),
        Complex.normSq
          (fiberCtrl a b (modNMulFoot w bits numWin) c
            (fun x y => footTargetIdx w bits numWin (tgt x y)) i v0 0))
      = ∑ i : Fin (2 ^ bits), Complex.normSq (fiberCtrl a b bits c tgt i v0 0) := by
  symm
  have hinj : ∀ i₁ ∈ (Finset.univ : Finset (Fin (2 ^ bits))), ∀ i₂ ∈ Finset.univ,
      footTargetFin w bits numWin i₁ = footTargetFin w bits numWin i₂ → i₁ = i₂ :=
    fun i₁ _ i₂ _ h => footTargetFin_injective w bits numWin hbits h
  calc
    (∑ i' : Fin (2 ^ bits), Complex.normSq (fiberCtrl a b bits c tgt i' v0 0))
        = ∑ i' : Fin (2 ^ bits),
            Complex.normSq
              (fiberCtrl a b (modNMulFoot w bits numWin) c
                (fun x y => footTargetIdx w bits numWin (tgt x y))
                (footTargetFin w bits numWin i') v0 0) := by
          refine Finset.sum_congr rfl (fun i' _ => ?_)
          rw [fiberCtrl_foot_eq_bits w bits numWin a b hbits c tgt htgt i']
      _ = ∑ i ∈ (Finset.univ.image (footTargetFin w bits numWin)),
            Complex.normSq
              (fiberCtrl a b (modNMulFoot w bits numWin) c
                (fun x y => footTargetIdx w bits numWin (tgt x y)) i v0 0) := by
          rw [Finset.sum_image hinj]
      _ = ∑ i : Fin (2 ^ modNMulFoot w bits numWin),
            Complex.normSq
              (fiberCtrl a b (modNMulFoot w bits numWin) c
                (fun x y => footTargetIdx w bits numWin (tgt x y)) i v0 0) := by
          refine Finset.sum_subset (Finset.subset_univ _) ?_
          intro i _ hi
          -- off the image, the foot-fibre is the zero matrix ⇒ 0
          have hzero : fiberCtrl a b (modNMulFoot w bits numWin) c
              (fun x y => footTargetIdx w bits numWin (tgt x y)) i = 0 := by
            unfold fiberCtrl
            refine Finset.sum_eq_zero (fun x _ => ?_)
            rw [Finset.filter_false_of_mem ?_, Finset.sum_empty]
            intro y hy hcontra
            rw [Finset.mem_range] at hy
            exact hi (Finset.mem_image.mpr
              ⟨⟨tgt x y, htgt x y⟩, Finset.mem_univ _,
               Fin.ext (by simpa [footTargetFin] using hcontra)⟩)
          rw [hzero]; simp

/-- **Task 4C step B (width-`bits`): the full-footprint marginal equals the compact `twoRegQFTMeasState`
    control Born probability.**  Combines `prob_partial_meas_twoRegFullMulInput` (foot-fibre form) with the
    `fiberCtrl_foot_reindex` collapse and the existing compact headline (reversed). -/
theorem prob_partial_meas_twoRegFullMulInput_eq_compact
    (w bits N numWin a b : Nat) (ha : 0 < a) (hb : 0 < b) (hbits : numWin * w = bits)
    (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) (htgt : ∀ x y, tgt x y < 2 ^ bits)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (liftedTwoRegQFT a b (modNMulFoot w bits numWin))
          * twoRegFullMulInputState w bits N numWin a b c tgt)
      = prob_partial_meas
          (basis_vector (2 ^ (a + b))
            (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
          (twoRegQFTMeasState a b bits c tgt) := by
  rw [prob_partial_meas_twoRegFullMulInput w bits N numWin a b ha hb c tgt j k hj hk,
      fiberCtrl_foot_reindex w bits numWin a b hbits c tgt htgt
        (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b)))]
  exact (prob_partial_meas_twoRegQFTMeasState a b bits ha hb c tgt j k hj hk).symm

/-! ## A single named composed syntactic circuit: ladder followed by the lifted QFT. -/

/-- **The composed syntactic circuit** `(twoRegWindowedModexpLadder) ; (liftedTwoRegQFT)` as ONE
    `BaseUCom` object, via the standard `UCom.seq` composition. -/
noncomputable def ladderThenQFT (w bits N numWin g ginv y_inv y_inv_inv a b : Nat) :
    FormalRV.Framework.BaseUCom ((a + b) + modNMulFoot w bits numWin) :=
  FormalRV.Framework.UCom.seq
    (twoRegWindowedModexpLadder w bits N numWin g ginv y_inv y_inv_inv a b)
    (liftedTwoRegQFT a b (modNMulFoot w bits numWin))

/-- **Single-object form of the width-`bits` marginal.**  The control Born probability of the single
    composed circuit `ladderThenQFT` applied to the all-ones footprint equals the compact width-`bits`
    `twoRegQFTMeasState` marginal at the group target `(g^x · y_inv^y) % N`. -/
theorem prob_partial_meas_ladderThenQFT_eq_compact
    (w bits N numWin g ginv y_inv y_inv_inv a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hbits : numWin * w = bits) (c : ℕ → ℕ → ℂ)
    (hw : 0 < w) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (ladderThenQFT w bits N numWin g ginv y_inv y_inv_inv a b)
          * twoRegFullMulInputState w bits N numWin a b c (fun _ _ => 1))
      = prob_partial_meas
          (basis_vector (2 ^ (a + b))
            (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
          (twoRegQFTMeasState a b bits c (fun x y => (g ^ x * y_inv ^ y) % N)) := by
  rw [show uc_eval (ladderThenQFT w bits N numWin g ginv y_inv y_inv_inv a b)
        = uc_eval (liftedTwoRegQFT a b (modNMulFoot w bits numWin))
          * uc_eval (twoRegWindowedModexpLadder w bits N numWin g ginv y_inv y_inv_inv a b) from rfl,
      Matrix.mul_assoc,
      twoRegWindowedModexpLadder_on_fullMulInputState w bits N numWin g ginv y_inv y_inv_inv a b c
        hw hbits hN1 hN2 hg hyi]
  exact prob_partial_meas_twoRegFullMulInput_eq_compact w bits N numWin a b ha hb hbits c
    (fun x y => (g ^ x * y_inv ^ y) % N)
    (fun x y => lt_of_lt_of_le (Nat.mod_lt (g ^ x * y_inv ^ y) (show 0 < N by omega))
      (show N ≤ 2 ^ bits by omega))
    j k hj hk

#verify_clean FormalRV.Shor.TwoRegFullMulInputMarginal.twoRegFullMulInputState_eq_oracleState
#verify_clean FormalRV.Shor.TwoRegFullMulInputMarginal.prob_partial_meas_twoRegFullMulInput
#verify_clean FormalRV.Shor.TwoRegFullMulInputMarginal.footTargetIdx_inj_of_lt
#verify_clean FormalRV.Shor.TwoRegFullMulInputMarginal.fiberCtrl_foot_reindex
#verify_clean FormalRV.Shor.TwoRegFullMulInputMarginal.prob_partial_meas_twoRegFullMulInput_eq_compact
#verify_clean FormalRV.Shor.TwoRegFullMulInputMarginal.prob_partial_meas_ladderThenQFT_eq_compact

end FormalRV.Shor.TwoRegFullMulInputMarginal
