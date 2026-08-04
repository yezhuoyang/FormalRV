/-
  FormalRV.Shor.CFS.CoherentAllE — the PAPER-FAITHFUL coherent truncated SELECT with BRANCH-DEPENDENT
  inverse tables, and the all-`e` masked-output distribution on it.

  The single-table `selectTruncModexp` bakes ONE `ainvss` into every exponent branch; but the residue
  inverse `ainvss[j][k]` must invert `residueConst g N (P j) e k` — which DEPENDS on `e` — so a single
  fixed table is OVER-STRONG / not paper-faithful for the intended NONDEGENERATE Shor bases (it would
  have to be the inverse of the `e`-varying residue simultaneously for every `e`; degenerate cases like
  `g = 1` can still satisfy it, so it is not literally unsatisfiable).  `selectTruncModexpOf P ainvssOf
  …` fixes this: branch `e` uses its OWN table `ainvssOf e`, so the per-branch contract `hPOf e` is
  satisfiable.  `selectTruncModexp = selectTruncModexpOf P (fun _ => ainvss)` is the (special-case)
  single-table wrapper.

  This file ports the welded theorems to `selectTruncModexpOf` (wellTyped / uc_eval / tcount / seeded
  read-out / deviation / seed→window / fixed-`e` marginal / all-`e` marginal / uniform + normalized) —
  ALL on the ONE syntactic gate, with inverse tables varying by exponent branch.

  HONEST: still the `2^m`-branch brute-force SELECT (exponential resource); a per-branch precomputed
  table, NOT the paper's in-circuit per-`|e⟩`-bit reconstruction.  The all-`e` OUTPUT DISTRIBUTION is
  closed; masked-QPE success (the inverse-QFT peak / discrete-log recovery on it) remains open.
-/
import FormalRV.Shor.CFS.CoherentMaskedMeasure

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open scoped BigOperators

/-! ## §1. The branch-dependent gate. -/

/-- Branch `e`'s truncated modexp body, using the branch's OWN inverse table `ainvssOf e`. -/
noncomputable def selectTruncModexpBodyOf (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) : Nat → Gate :=
  fun e => gidney25ApproxModexp P (ainvssOf e) numP w bits numWin g N e m accBits
    (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0))

/-- The paper-faithful coherent truncated SELECT: branch `e` uses table `ainvssOf e`. -/
noncomputable def selectTruncModexpOf (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) : Gate :=
  selectGate (gidney25Dim accBits w bits numWin numP) (gidney25Dim accBits w bits numWin numP + m) m
    (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N m accBits t)

theorem selectTruncModexpBodyOf_wellTyped (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hQpos : 0 < N / 2 ^ t) :
    ∀ e, Gate.WellTyped (gidney25Dim accBits w bits numWin numP)
      (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N m accBits t e) := fun e =>
  gidney25ApproxModexp_wellTyped P (ainvssOf e) numP w bits numWin g N e m accBits
    (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0))
    hnumP hw hbits haccBits
    (fun s hs => ⟨(truncSteps_filter_valid P numP N bits t hQpos s hs).1,
                  (truncSteps_filter_valid P numP N bits t hQpos s hs).2.1⟩)

/-! ## §2. Collapse+frame, seeded read-out, deviation, wellTyped, uc_eval, tcount. -/

/-- Collapse the multiplexer to the `e₀` branch and frame to the clean seeded Gidney input. -/
theorem selectTruncModexpOf_target_eq (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (acc0 : Nat) (f : Nat → Bool)
    (hagree : ∀ p, p < gidney25Dim accBits w bits numWin numP →
      f p = gidney25Input accBits w bits numWin acc0 p)
    (hsc : ∀ k, k < m → f (gidney25Dim accBits w bits numWin numP + m + k) = false)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hdec : decodeExp (gidney25Dim accBits w bits numWin numP) m f = e₀) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t) f)
      = gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N m accBits t e₀)
          (gidney25Input accBits w bits numWin acc0)) := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hwt := selectTruncModexpBodyOf_wellTyped P ainvssOf numP w bits numWin g N m accBits t
    hnumP hw hbits haccBits hQpos
  have hbranch : Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t) f
      = Gate.applyNat (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N m accBits t e₀) f := by
    unfold selectTruncModexpOf
    exact selectGate_applyNat_eq_branch (gidney25Dim accBits w bits numWin numP)
      (gidney25Dim accBits w bits numWin numP + m) m (selectModexpDim accBits w bits numWin numP m)
      (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N m accBits t)
      (fun e => wellTyped_mono _ (by simp only [selectModexpDim]; omega) (hwt e))
      (fun e k => wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt e))
      (fun e k => wellTyped_avoids _ _ (by omega) _ (hwt e))
      (le_refl _) (by simp only [selectModexpDim]; omega) f hsc e₀ he₀ hdec
  rw [hbranch]
  refine gidney_target_val_congr (accBits + 1) _ _ (fun i hi => ?_)
  have hti : target_idx i < gidney25Dim accBits w bits numWin numP := by
    have hsp : accSpan accBits = 3 * accBits + 7 := by
      simp only [accSpan, loBase, adder_n_qubits]; omega
    have hge : accSpan accBits ≤ gidney25Dim accBits w bits numWin numP := by
      simp only [gidney25Dim]; exact Nat.le_add_right _ _
    have ht : target_idx i = 3 * i + 1 := rfl
    omega
  exact applyNat_congr_lt (gidney25Dim accBits w bits numWin numP) _ (hwt e₀) _ _ hagree
    (target_idx i) hti

/-- Seeded truncated read-out of the `e₀` branch (branch table `ainvssOf e₀`). -/
theorem selectTruncModexpOf_readout_seeded (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (acc0 : Nat) (hacc0 : acc0 < N / 2 ^ t)
    (f : Nat → Bool)
    (hagree : ∀ p, p < gidney25Dim accBits w bits numWin numP →
      f p = gidney25Input accBits w bits numWin acc0 p)
    (hsc : ∀ k, k < m → f (gidney25Dim accBits w bits numWin numP + m + k) = false)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hdec : decodeExp (gidney25Dim accBits w bits numWin numP) m f = e₀)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvssOf e₀ j k < P j ∧ residueConst g N (P j) e₀ k * ainvssOf e₀ j k % (P j) = 1) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t) f)
      = maskedDotVal (fun j k => (modexpProd g N m e₀ % P j).testBit k) (N / 2 ^ t) acc0
          (truncSteps P numP N bits t) := by
  rw [selectTruncModexpOf_target_eq P ainvssOf numP w bits numWin g N m accBits t hnumP hw hbits
        haccBits h2t acc0 f hagree hsc e₀ he₀ hdec]
  exact gidney25TruncModexp_readout_seeded P (ainvssOf e₀) numP w bits numWin g N e₀ m accBits t acc0
    hw hbits haccBits h2t hQfit hacc0 hP

/-- Deviation of the `e₀` branch's clean-seed output from `g^{e₀} mod N` (branch table `ainvssOf e₀`). -/
theorem selectTruncModexpOf_deviation (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hm : 1 ≤ m)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ m ≤ ∏ i : Fin numP, P i.val)
    (f : Nat → Bool)
    (hagree : ∀ p, p < gidney25Dim accBits w bits numWin numP →
      f p = gidney25Input accBits w bits numWin 0 p)
    (hsc : ∀ k, k < m → f (gidney25Dim accBits w bits numWin numP + m + k) = false)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hdec : decodeExp (gidney25Dim accBits w bits numWin numP) m f = e₀)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvssOf e₀ j k < P j ∧ residueConst g N (P j) e₀ k * ainvssOf e₀ j k % (P j) = 1) :
    modDev N (g ^ e₀ % N)
        (gidney_target_val (accBits + 1)
            (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t) f)
          * 2 ^ t)
      ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t := by
  rw [selectTruncModexpOf_target_eq P ainvssOf numP w bits numWin g N m accBits t hnumP hw hbits
        haccBits h2t 0 f hagree hsc e₀ he₀ hdec]
  exact gidney25TruncModexp_gexpN_deviation_of_modulus_dev P (ainvssOf e₀) numP w bits numWin g N e₀ m
    accBits t hw hbits haccBits h2t hQfit hNge hm he₀ hco hL hP

theorem selectTruncModexpOf_wellTyped (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) :
    Gate.WellTyped (selectModexpDim accBits w bits numWin numP m)
      (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t) := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hwt := selectTruncModexpBodyOf_wellTyped P ainvssOf numP w bits numWin g N m accBits t
    hnumP hw hbits haccBits hQpos
  unfold selectTruncModexpOf
  refine selectGate_wellTyped (gidney25Dim accBits w bits numWin numP)
    (gidney25Dim accBits w bits numWin numP + m) m (selectModexpDim accBits w bits numWin numP m)
    (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N m accBits t)
    (by simp only [selectModexpDim]; have := gidney25Dim_pos accBits w bits numWin numP; omega)
    (fun e _ => ?_)
  exact guardOn_wellTyped (gidney25Dim accBits w bits numWin numP) e
    (gidney25Dim accBits w bits numWin numP + m) (selectModexpDim accBits w bits numWin numP m)
    (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N m accBits t e)
    (wellTyped_mono _ (by simp only [selectModexpDim]; omega) (hwt e))
    (fun k => wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt e))
    (fun k => wellTyped_avoids _ _ (by omega) _ (hwt e))
    m (le_refl _) (by simp only [selectModexpDim]; omega)

theorem selectTruncModexpOf_uc_eval (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (f : Nat → Bool) :
    uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
          (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
        * f_to_vec (selectModexpDim accBits w bits numWin numP m) f
      = f_to_vec (selectModexpDim accBits w bits numWin numP m)
          (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t) f) :=
  uc_eval_toUCom_acts_on_basis _ _
    (selectTruncModexpOf_wellTyped P ainvssOf numP w bits numWin g N m accBits t
      hnumP hw hbits haccBits h2t) f

theorem selectTruncModexpOf_tcount (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) :
    Gate.tcount (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
      = ((List.range (2 ^ m)).map (fun e =>
          guardTcount (gidney25Dim accBits w bits numWin numP) e
            (gidney25Dim accBits w bits numWin numP + m) m
            (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N m accBits t e))).sum := by
  unfold selectTruncModexpOf
  exact selectGate_tcount (gidney25Dim accBits w bits numWin numP)
    (gidney25Dim accBits w bits numWin numP + m) m
    (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N m accBits t)

/-! ## §3. Seed→window map, exponent preservation, and the target Born marginals. -/

/-- Seed input `s` (exponent register `e₀`) ↦ output register decodes to `s + f̃(e₀)` (no-wrap). -/
theorem selectTruncModexpOf_seed_readout (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvssOf e₀ j k < P j ∧ residueConst g N (P j) e₀ k * ainvssOf e₀ j k % (P j) = 1)
    (W s : Nat) (hs : s < W) (hnw : truncCleanReadout P numP g N m bits t e₀ + W ≤ N / 2 ^ t) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
          (selectTruncSeedInput accBits w bits numWin numP m e₀ s))
      = s + truncCleanReadout P numP g N m bits t e₀ := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hsQ : s < N / 2 ^ t := by
    have : truncCleanReadout P numP g N m bits t e₀ + W ≤ N / 2 ^ t := hnw
    omega
  rw [selectTruncModexpOf_readout_seeded P ainvssOf numP w bits numWin g N m accBits t hnumP hw hbits
        haccBits h2t hQfit s hsQ (selectTruncSeedInput accBits w bits numWin numP m e₀ s)
        (selectTruncSeedInput_agree accBits w bits numWin numP m e₀ s)
        (selectTruncSeedInput_scratch accBits w bits numWin numP m e₀ s) e₀ he₀
        (selectTruncSeedInput_decode accBits w bits numWin numP m e₀ s he₀) hP]
  exact maskedDotVal_seed_shift (fun j k => (modexpProd g N m e₀ % P j).testBit k) (N / 2 ^ t) hQpos
    (truncSteps P numP N bits t) s (by
      have : truncCleanReadout P numP g N m bits t e₀ + W ≤ N / 2 ^ t := hnw
      simp only [truncCleanReadout] at this ⊢; omega)

/-- Exponent register PRESERVED by `selectTruncModexpOf` (branch bodies avoid it). -/
theorem selectTruncModexpOf_exp_preserved (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (e s : Nat) (he : e < 2 ^ m) :
    decodeExp (gidney25Dim accBits w bits numWin numP) m
        (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
          (selectTruncSeedInput accBits w bits numWin numP m e s)) = e := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hwt := selectTruncModexpBodyOf_wellTyped P ainvssOf numP w bits numWin g N m accBits t
    hnumP hw hbits haccBits hQpos
  have hbranch : Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
        (selectTruncSeedInput accBits w bits numWin numP m e s)
      = Gate.applyNat (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N m accBits t e)
        (selectTruncSeedInput accBits w bits numWin numP m e s) := by
    unfold selectTruncModexpOf
    exact selectGate_applyNat_eq_branch (gidney25Dim accBits w bits numWin numP)
      (gidney25Dim accBits w bits numWin numP + m) m (selectModexpDim accBits w bits numWin numP m)
      (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N m accBits t)
      (fun e' => wellTyped_mono _ (by simp only [selectModexpDim]; omega) (hwt e'))
      (fun e' k => wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt e'))
      (fun e' k => wellTyped_avoids _ _ (by omega) _ (hwt e'))
      (le_refl _) (by simp only [selectModexpDim]; omega)
      (selectTruncSeedInput accBits w bits numWin numP m e s)
      (selectTruncSeedInput_scratch accBits w bits numWin numP m e s) e he
      (selectTruncSeedInput_decode accBits w bits numWin numP m e s he)
  rw [hbranch, decodeExp_congr (gidney25Dim accBits w bits numWin numP)
        (Gate.applyNat (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N m accBits t e)
          (selectTruncSeedInput accBits w bits numWin numP m e s))
        (selectTruncSeedInput accBits w bits numWin numP m e s) m
        (fun k _ => applyNat_avoids (gidney25Dim accBits w bits numWin numP + k)
          (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N m accBits t e)
          (selectTruncSeedInput accBits w bits numWin numP m e s)
          (wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt e)))]
  exact selectTruncSeedInput_decode accBits w bits numWin numP m e s he

/-- **★★ ALL-`e` MASKED-OUTPUT DISTRIBUTION on the branch-dependent SELECT gate ★★.**  Measuring the
    target register of `uc_eval (toUCom C)` (`C = selectTruncModexpOf`, inverse tables VARYING per
    exponent branch) on the superposition over all `e < 2^m` and seeds `s < W` yields the mixture
    `∑_e ‖amp e‖²·‖maskedApprox_{f̃(e)}(v)‖²`.  Per-`e` table contract `hPOf` (satisfiable — each branch
    inverts residues for ITS OWN exponent) + per-`e` no-wrap. -/
theorem selectTruncModexpOf_allE_masked_target_marginal (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (amp : Nat → ℂ) (W : Nat)
    (hPOf : ∀ e, e < 2 ^ m → ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvssOf e j k < P j ∧ residueConst g N (P j) e k * ainvssOf e j k % (P j) = 1)
    (hnw : ∀ e, e < 2 ^ m → truncCleanReadout P numP g N m bits t e + W ≤ N / 2 ^ t)
    (v : Fin (2 ^ (accBits + 1))) :
    targetMarginalProb (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
        (uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
              (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
          * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
              (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                    (selectTruncSeedInput accBits w bits numWin numP m e s)))
        v.val
      = ∑ e ∈ Finset.range (2 ^ m), Complex.normSq (amp e)
          * Complex.normSq (maskedApprox (2 ^ (accBits + 1)) 0
              (truncCleanReadout P numP g N m bits t e) W v) := by
  have hwtC := selectTruncModexpOf_wellTyped P ainvssOf numP w bits numWin g N m accBits t
    hnumP hw hbits haccBits h2t
  have htarg : ∀ e, e < 2 ^ m → ∀ s, s < W →
      natTargetVal (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
        (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
          (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
            (selectTruncSeedInput accBits w bits numWin numP m e s)))
        = s + truncCleanReadout P numP g N m bits t e := by
    intro e he s hs
    rw [natTargetVal_funbool _ _ (accBits + 1)
          (target_idx_lt_selectModexpDim accBits w bits numWin numP m)]
    exact selectTruncModexpOf_seed_readout P ainvssOf numP w bits numWin g N m accBits t hnumP hw
      hbits haccBits h2t hQfit e he (hPOf e he) W s hs (hnw e he)
  have hstate : uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
          (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
        * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
            (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
              • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                  (selectTruncSeedInput accBits w bits numWin numP m e s))
      = ∑ p ∈ (Finset.range (2 ^ m)) ×ˢ (Finset.range W),
          (amp p.1 * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
            • basis_vector (2 ^ (selectModexpDim accBits w bits numWin numP m))
                (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                  (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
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
          (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
            (selectTruncSeedInput accBits w bits numWin numP m p.1 p.2)))
        (fun p _ => funbool_to_nat_lt _ _)
        (fun p hp q hq heq => by
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp hq
          have hep : natExpVal (selectModexpDim accBits w bits numWin numP m)
              (gidney25Dim accBits w bits numWin numP) m
              (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP m p.1 p.2))) = p.1 := by
            rw [natExpVal_funbool _ _ _ m (fun j _ => by simp only [selectModexpDim]; omega)]
            exact selectTruncModexpOf_exp_preserved P ainvssOf numP w bits numWin g N m accBits t
              hnumP hw hbits haccBits h2t p.1 p.2 hp.1
          have hqq : natExpVal (selectModexpDim accBits w bits numWin numP m)
              (gidney25Dim accBits w bits numWin numP) m
              (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP m q.1 q.2))) = q.1 := by
            rw [natExpVal_funbool _ _ _ m (fun j _ => by simp only [selectModexpDim]; omega)]
            exact selectTruncModexpOf_exp_preserved P ainvssOf numP w bits numWin g N m accBits t
              hnumP hw hbits haccBits h2t q.1 q.2 hq.1
          have heq_e : p.1 = q.1 := by
            rw [← hep, ← hqq]
            exact congrArg (natExpVal (selectModexpDim accBits w bits numWin numP m)
              (gidney25Dim accBits w bits numWin numP) m) heq
          have h1 := htarg p.1 hp.1 p.2 hp.2
          have h2 := htarg q.1 hq.1 q.2 hq.2
          have h3 : natTargetVal (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
              (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP m p.1 p.2)))
              = natTargetVal (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
                (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                  (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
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

/-- **Uniform-exponent, `0<W` PROBABILITY DISTRIBUTION**: with amplitude `1/√(2^m)` on every `e`, the
    target-register measurement distribution is the AVERAGE `(1/2^m)·∑_e ‖maskedApprox_{f̃(e)}(v)‖²`. -/
theorem selectTruncModexpOf_allE_uniform_target_marginal (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (W : Nat)
    (hPOf : ∀ e, e < 2 ^ m → ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvssOf e j k < P j ∧ residueConst g N (P j) e k * ainvssOf e j k % (P j) = 1)
    (hnw : ∀ e, e < 2 ^ m → truncCleanReadout P numP g N m bits t e + W ≤ N / 2 ^ t)
    (v : Fin (2 ^ (accBits + 1))) :
    targetMarginalProb (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
        (uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
              (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
          * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
              ((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹ * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                    (selectTruncSeedInput accBits w bits numWin numP m e s)))
        v.val
      = (1 / (2 ^ m : ℝ)) * ∑ e ∈ Finset.range (2 ^ m),
          Complex.normSq (maskedApprox (2 ^ (accBits + 1)) 0
              (truncCleanReadout P numP g N m bits t e) W v) := by
  rw [selectTruncModexpOf_allE_masked_target_marginal P ainvssOf numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t hQfit (fun _ => (Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) W hPOf hnw v,
      Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [show Complex.normSq ((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) = 1 / (2 ^ m : ℝ) by
        rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity), one_div]]

/-- **Normalized probability distribution**: for amplitudes with `∑_e ‖amp e‖² = 1` (a normalized
    exponent superposition), `0 < W`, AND the window-fit `hfit` (each per-`e` output window
    `[f̃(e), f̃(e)+W)` fits inside the `2^(accBits+1)` target register — load-bearing, so each window
    carries mass exactly `1`), the all-`e` target-register marginal is a genuine probability
    distribution: it sums to `1` over the output values.  (Also needs the per-`e` table contract `hPOf`
    and no-wrap `hnw`, as everywhere.) -/
theorem selectTruncModexpOf_allE_target_marginal_total (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (amp : Nat → ℂ) (W : Nat) (hW : 0 < W)
    (hfit : ∀ e, e < 2 ^ m → truncCleanReadout P numP g N m bits t e + W ≤ 2 ^ (accBits + 1))
    (hnorm : ∑ e ∈ Finset.range (2 ^ m), Complex.normSq (amp e) = 1)
    (hPOf : ∀ e, e < 2 ^ m → ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvssOf e j k < P j ∧ residueConst g N (P j) e k * ainvssOf e j k % (P j) = 1)
    (hnw : ∀ e, e < 2 ^ m → truncCleanReadout P numP g N m bits t e + W ≤ N / 2 ^ t) :
    (∑ v : Fin (2 ^ (accBits + 1)),
        targetMarginalProb (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
          (uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
                (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
            * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
                (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                  • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                      (selectTruncSeedInput accBits w bits numWin numP m e s)))
          v.val) = 1 := by
  -- each v-marginal is the mixture; swap the v and e sums; per e the window sums to ‖amp e‖².
  have hval : ∀ v : Fin (2 ^ (accBits + 1)),
      targetMarginalProb (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
          (uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
                (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
            * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
                (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                  • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                      (selectTruncSeedInput accBits w bits numWin numP m e s)))
          v.val
        = ∑ e ∈ Finset.range (2 ^ m), Complex.normSq (amp e)
            * Complex.normSq (maskedApprox (2 ^ (accBits + 1)) 0
                (truncCleanReadout P numP g N m bits t e) W v) :=
    fun v => selectTruncModexpOf_allE_masked_target_marginal P ainvssOf numP w bits numWin g N m
      accBits t hnumP hw hbits haccBits h2t hQfit amp W hPOf hnw v
  rw [Finset.sum_congr rfl (fun v _ => hval v), Finset.sum_comm]
  rw [← hnorm]
  apply Finset.sum_congr rfl; intro e he
  rw [Finset.mem_range] at he
  rw [← Finset.mul_sum]
  -- ∑_v ‖maskedApprox_{f̃(e)}(v)‖² = 1 (unit vector: window fits, W>0).
  rw [show (∑ v : Fin (2 ^ (accBits + 1)),
        Complex.normSq (maskedApprox (2 ^ (accBits + 1)) 0
          (truncCleanReadout P numP g N m bits t e) W v)) = 1 from ?_, mul_one]
  have hfit_e := hfit e he
  have hcard : (winFin (2 ^ (accBits + 1)) (truncCleanReadout P numP g N m bits t e) W).card = W :=
    winFin_card (by omega)
  calc (∑ v : Fin (2 ^ (accBits + 1)),
          Complex.normSq (maskedApprox (2 ^ (accBits + 1)) 0
            (truncCleanReadout P numP g N m bits t e) W v))
      = ∑ v : Fin (2 ^ (accBits + 1)),
          (if v ∈ winFin (2 ^ (accBits + 1)) (truncCleanReadout P numP g N m bits t e) W
           then (1 / W : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro v _
        simp only [maskedApprox, unifSuper, Nat.zero_add]
        by_cases hv : v ∈ winFin (2 ^ (accBits + 1)) (truncCleanReadout P numP g N m bits t e) W
        · rw [if_pos hv, if_pos hv, Complex.normSq_inv, Complex.normSq_ofReal,
              Real.mul_self_sqrt (by positivity), one_div]
        · rw [if_neg hv, if_neg hv, Complex.normSq_zero]
    _ = ((winFin (2 ^ (accBits + 1)) (truncCleanReadout P numP g N m bits t e) W).card : ℝ)
          * (1 / W : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ = 1 := by rw [hcard]; field_simp

/-! ## The branch-dependent all-`e` theorems pass the VERIFIER gate (axiom-clean). -/

#verify_clean selectTruncModexpOf_wellTyped
#verify_clean selectTruncModexpOf_uc_eval
#verify_clean selectTruncModexpOf_tcount
#verify_clean selectTruncModexpOf_readout_seeded
#verify_clean selectTruncModexpOf_deviation
#verify_clean selectTruncModexpOf_seed_readout
#verify_clean selectTruncModexpOf_exp_preserved
#verify_clean selectTruncModexpOf_allE_masked_target_marginal
#verify_clean selectTruncModexpOf_allE_uniform_target_marginal
#verify_clean selectTruncModexpOf_allE_target_marginal_total

end FormalRV.CFS

#verify_clean FormalRV.CFS.selectTruncModexpBodyOf_wellTyped
#verify_clean FormalRV.CFS.selectTruncModexpOf_target_eq
