/-
  FormalRV.Shor.WindowedCircuit — WindowedExpTwoBaseAsym: the ASYMMETRIC two-base selected-coset composition
  (`Gate.applyNat` basis level).  The first exponent register has `nE1` grouped windows, the second `nE2`
  (paper-faithful EH: `x` over `ℓ+m` qubits, `y` over `ℓ`), so the second (shorter) gate's slack index
  `expTopIdx₂ = eBaseDefault + nE2·wE` falls INSIDE the first (longer) exponent block.  This is exactly why the
  STRICT framed theorem (`windowedExpInPlaceQ_correct_framed_cuccaro_strict`, preservation `≥ expTopIdx`) is
  required — the top wire of block 1 must be PRESERVED by the second gate, not merely bounded.

  Mirrors `windowedExpInPlaceQ_twoBase_cuccaro` (symmetric) with `nE1`/`nE2` split + the strict framed theorem
  for BOTH gates.  Reuse-only: strict framed, `windowedExpInPlaceQ_correct_cuccaro`, the ExpReady bridges,
  `windowedExpInPlaceQAt_transport`, the block-swap helpers, the coset lemma.  No sorry / axioms / native_decide.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpAt
import FormalRV.Arithmetic.Windowed.WindowedExpCoset
import FormalRV.Arithmetic.Windowed.WindowedExpTwoBase
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCoset (IsCosetRep cosetRep_of_modProduct)

/-- `expMulInputOf` below the exponent register (`< eBase`) does not depend on `numExpWin` (nor the exponent):
    both branches (control / y-register) are `numExpWin`-free. -/
theorem expMulInputOf_irrel_numExpWin_below_eBase (A : Adder) (wE wM bits numWin nE1 nE2 y e e' p : Nat)
    (hp : p < 1 + 2 * (wE + wM) + A.span bits + numWin * wM) :
    expMulInputOf A wE wM bits numWin nE1 y e p
      = expMulInputOf A wE wM bits numWin nE2 y e' p := by
  unfold expMulInputOf
  by_cases hc : p = ulookup_ctrl_idx
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, if_pos hp, if_pos hp]

/-- **Asymmetric two-base footprint dimension** (top of the second exponent block). -/
def twoBaseExpDimAsym (wE wM bits numWin nE1 nE2 eBase2 : Nat) : Nat := eBase2 + nE2 * wE

/-- **Asymmetric canonical two-base basis state.**  Shared footprint + first exponent block (`nE1` windows,
    `= e₁`, over `[0, expTopIdx₁)`), second exponent block at `eBase2` (`nE2` windows, `= e₂`), gap/external
    `false`. -/
def twoBaseExpInputOfAsym (wE wM bits numWin nE1 nE2 y e1 e2 eBase2 : Nat) : Nat → Bool := fun p =>
  if p < expTopIdx wE wM bits numWin nE1 then
    expMulInputOf cuccaroAdder wE wM bits numWin nE1 y e1 p
  else if eBase2 ≤ p ∧ p < eBase2 + nE2 * wE then
    expMulInputOf cuccaroAdder wE wM bits numWin nE2 y e2
      (eBaseDefault wE wM bits numWin + (p - eBase2))
  else false

/-- The asymmetric composed gate. -/
noncomputable def twoBaseWindowedExpGateAsym (wE wM bits numWin g ginv y_inv y_inv_inv nE1 nE2 eBase2 : Nat) :
    Gate :=
  Gate.seq (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv nE1)
    (windowedExpInPlaceQAt wE wM bits numWin y_inv y_inv_inv nE2 eBase2)

/-- **★★ ASYMMETRIC TWO-BASE EH selected-coset composition (Cuccaro, `Gate.applyNat` basis level) — FULL
    POINTWISE.**  First exponent `e₁` over `nE1` windows in the default block, second `e₂` over `nE2` windows in
    a block at `eBase2 ≥ expTopIdx₁`.  Maps `twoBaseExpInputOfAsym y e₁ e₂` to `twoBaseExpInputOfAsym finalY
    e₁ e₂` on every wire `< twoBaseExpDimAsym`, `finalY = (y_inv^e₂·(g^e₁·y % 2^bits)) % 2^bits`, and `finalY`
    coset-reps `g^e₁·y_inv^e₂·x`.  Through the ACTUAL composed gates; uses the STRICT framed theorem. -/
theorem windowedExpInPlaceQ_twoBaseAsym_cuccaro
    (wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv y e1 e2 N x eBase2 : Nat)
    (hwE : 0 < wE) (hwM : 0 < wM) (hnE1 : 0 < nE1) (hnE2 : 0 < nE2) (hnE12 : nE2 ≤ nE1)
    (hbits : numWin * wM = bits) (hb1 : 1 ≤ bits)
    (hy : y < 2 ^ bits) (he1 : e1 < (2 ^ wE) ^ nE1) (he2 : e2 < (2 ^ wE) ^ nE2)
    (hg : g * ginv % 2 ^ bits = 1) (hyi : y_inv * y_inv_inv % 2 ^ bits = 1)
    (hcoset : IsCosetRep bits N y x)
    (hnowrap1 : g ^ e1 * y < 2 ^ bits)
    (hnowrap2 : y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) < 2 ^ bits)
    (heB2 : expTopIdx wE wM bits numWin nE1 ≤ eBase2)
    (F0 : Nat → Bool)
    (hF0_below : ∀ p, p < expTopIdx wE wM bits numWin nE1 →
      F0 p = expMulInputOf cuccaroAdder wE wM bits numWin nE1 y e1 p)
    (hF0_e2 : ∀ i, i < nE2 * wE →
      F0 (eBase2 + i) = expMulInputOf cuccaroAdder wE wM bits numWin nE2 y e2
        (eBaseDefault wE wM bits numWin + i))
    (hF0_gap : ∀ p, expTopIdx wE wM bits numWin nE1 ≤ p → p < eBase2 → F0 p = false) :
    (∀ p, p < twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2 →
        Gate.applyNat (twoBaseWindowedExpGateAsym wE wM bits numWin g ginv y_inv y_inv_inv nE1 nE2 eBase2) F0 p
          = twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2
              (y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) % 2 ^ bits) e1 e2 eBase2 p)
      ∧ IsCosetRep bits N (y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) % 2 ^ bits)
          (g ^ e1 * y_inv ^ e2 * x) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hwEM : 1 ≤ wE + wM := by omega
  have heDef : eBaseDefault wE wM bits numWin = 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM := by
    unfold eBaseDefault; rw [hspan]
  have heTop1 : expTopIdx wE wM bits numWin nE1 = eBaseDefault wE wM bits numWin + nE1 * wE := by
    unfold expTopIdx; rw [heDef]
  have heTop2 : expTopIdx wE wM bits numWin nE2 = eBaseDefault wE wM bits numWin + nE2 * wE := by
    unfold expTopIdx; rw [heDef]
  have hnE2wE : 1 ≤ nE2 * wE := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnE1wE : 1 ≤ nE1 * wE := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnEwEle : nE2 * wE ≤ nE1 * wE := Nat.mul_le_mul hnE12 (le_refl wE)
  set σ := blockSwap (eBaseDefault wE wM bits numWin) eBase2 (nE2 * wE) with hσ
  set V1 := g ^ e1 * y % 2 ^ bits with hV1
  have hV1lt : V1 < 2 ^ bits := by rw [hV1]; exact Nat.mod_lt _ (by positivity)
  have hdisj : eBaseDefault wE wM bits numWin + nE2 * wE ≤ eBase2 := by
    rw [heTop1] at heB2; omega
  -- Step A: strict framed gate1 (nE1) + its ExpReady
  have hframed1 := windowedExpInPlaceQ_correct_framed_cuccaro_strict wE wM bits numWin nE1 g ginv y e1
    hwE hnE1 hwEM hb1 hbits F0 hF0_below
  have hER1 : ExpReady cuccaroAdder wE wM bits numWin nE1 V1 e1
      (Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv nE1)
        (expMulInputOf cuccaroAdder wE wM bits numWin nE1 y e1)) :=
    windowedExpInPlaceQ_correct_cuccaro wE wM bits numWin nE1 g ginv y e1 hwM hbits hy he1 hg
  -- Step C: F1 ∘ σ agrees with canon2 = expMulInputOf … nE2 V1 e2 on the gate2 footprint [0, expTopIdx₂)
  have hagree2 : ∀ q, q < expTopIdx wE wM bits numWin nE2 →
      Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv nE1) F0 (σ q)
        = expMulInputOf cuccaroAdder wE wM bits numWin nE2 V1 e2 q := by
    intro q hq
    by_cases hqlt : q < eBaseDefault wE wM bits numWin
    · have hσq : σ q = q := by rw [hσ]; exact blockSwap_fix_lt _ _ _ _ (by omega) hqlt
      rw [hσq, hframed1.1 q (by omega)]
      have hb := expReady_cuccaro_eq_expMulInputOf_lt_eBase wE wM bits numWin nE1 V1 e1 e2 _ hER1 q hqlt
      rw [hb]
      exact expMulInputOf_irrel_numExpWin_below_eBase cuccaroAdder wE wM bits numWin nE1 nE2 V1 e2 e2 q
        (by omega)
    · -- default block for gate2: q = eBaseDefault + i, i < nE2·wE
      have hqe : eBaseDefault wE wM bits numWin ≤ q := by omega
      have hil : q - eBaseDefault wE wM bits numWin < nE2 * wE := by omega
      have hσq : σ q = eBase2 + (q - eBaseDefault wE wM bits numWin) := by
        rw [hσ]
        have := blockSwap_default (eBaseDefault wE wM bits numWin) eBase2 (nE2 * wE)
          (q - eBaseDefault wE wM bits numWin) hil
        rwa [Nat.add_sub_cancel' hqe] at this
      rw [hσq, hframed1.2 _ (by omega), hF0_e2 _ hil,
          expMulInputOf_e cuccaroAdder wE wM bits numWin nE2 y e2 _ (by omega),
          expMulInputOf_e cuccaroAdder wE wM bits numWin nE2 V1 e2 _ (by omega)]
      congr 1; omega
  -- Step D+E: strict framed gate2_inner (nE2) + its ExpReady
  have hframed2 := windowedExpInPlaceQ_correct_framed_cuccaro_strict wE wM bits numWin nE2
    y_inv y_inv_inv V1 e2 hwE hnE2 hwEM hb1 hbits
    (fun q => Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv nE1) F0 (σ q))
    hagree2
  have hER2 : ExpReady cuccaroAdder wE wM bits numWin nE2 (y_inv ^ e2 * V1 % 2 ^ bits) e2
      (Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin y_inv y_inv_inv nE2)
        (expMulInputOf cuccaroAdder wE wM bits numWin nE2 V1 e2)) :=
    windowedExpInPlaceQ_correct_cuccaro wE wM bits numWin nE2 y_inv y_inv_inv V1 e2
      hwM hbits hV1lt he2 hyi
  have hinv : Function.Involutive σ := by rw [hσ]; exact blockSwap_involutive _ _ _ hdisj
  have hGred : ∀ p, Gate.applyNat (twoBaseWindowedExpGateAsym wE wM bits numWin g ginv y_inv y_inv_inv
        nE1 nE2 eBase2) F0 p
      = Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin y_inv y_inv_inv nE2)
          (fun q => Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv nE1) F0 (σ q))
          (σ p) := by
    intro p
    have htr := windowedExpInPlaceQAt_transport wE wM bits numWin y_inv y_inv_inv nE2 eBase2
      hdisj (Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv nE1) F0) (σ p)
    rw [← hσ] at htr
    rw [hinv p] at htr
    exact htr
  refine ⟨fun p hp => ?_, ?_⟩
  · by_cases hA : p < eBaseDefault wE wM bits numWin
    · -- shared region
      have hσp : σ p = p := by rw [hσ]; exact blockSwap_fix_lt _ _ _ _ (by omega) hA
      rw [hGred, hσp, hframed2.1 p (by omega),
          expReady_cuccaro_eq_expMulInputOf_lt_eBase wE wM bits numWin nE2
            (y_inv ^ e2 * V1 % 2 ^ bits) e2 e1 _ hER2 p hA]
      unfold twoBaseExpInputOfAsym; rw [if_pos (by omega)]
      exact expMulInputOf_irrel_numExpWin_below_eBase cuccaroAdder wE wM bits numWin nE2 nE1
        (y_inv ^ e2 * V1 % 2 ^ bits) e1 e1 p (by omega)
    · by_cases hB : p < expTopIdx wE wM bits numWin nE1
      · -- first exponent block [eBaseDefault, expTopIdx₁): gate2 preserves (strict), gate1 restores e1
        rw [hGred]
        have hpge : expTopIdx wE wM bits numWin nE2 ≤ σ p := by
          by_cases hs : p < eBaseDefault wE wM bits numWin + nE2 * wE
          · have hσp : σ p = eBase2 + (p - eBaseDefault wE wM bits numWin) := by
              rw [hσ]
              have := blockSwap_default (eBaseDefault wE wM bits numWin) eBase2 (nE2 * wE)
                (p - eBaseDefault wE wM bits numWin) (by omega)
              rwa [Nat.add_sub_cancel' (by omega)] at this
            rw [hσp]; omega
          · have hσp : σ p = p := by
              rw [hσ]; exact blockSwap_fix_outside _ _ _ _ (by omega) (by omega)
            rw [hσp]; omega
        rw [hframed2.2 (σ p) hpge]
        show Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv nE1) F0
            (σ (σ p)) = _
        rw [hinv p, hframed1.1 p hB, hER1.1 p (by unfold inBlock; omega),
            expMulInputOf_e cuccaroAdder wE wM bits numWin nE1 V1 e1 p (by omega)]
        unfold twoBaseExpInputOfAsym
        rw [if_pos hB,
            expMulInputOf_e cuccaroAdder wE wM bits numWin nE1 (y_inv ^ e2 * V1 % 2 ^ bits) e1 p
              (by omega)]
      · by_cases hD : p < eBase2
        · -- gap [expTopIdx₁, eBase2): both gates preserve; input false
          have hσp : σ p = p := by
            rw [hσ]; exact blockSwap_fix_outside _ _ _ _ (by omega) (by omega)
          rw [hGred, hframed2.2 (σ p) (by rw [hσp]; omega)]
          show Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv nE1) F0
              (σ (σ p)) = _
          rw [hinv p, hframed1.2 p (by omega), hF0_gap p (by omega) hD]
          unfold twoBaseExpInputOfAsym; rw [if_neg (by omega), if_neg (by omega)]
        · -- second exponent block [eBase2, eBase2+nE2·wE): gate2 restores e2
          have hi : p - eBase2 < nE2 * wE := by
            have hlt : p < eBase2 + nE2 * wE := by unfold twoBaseExpDimAsym at hp; exact hp
            omega
          have hqe : eBase2 ≤ p := by omega
          have hσp : σ p = eBaseDefault wE wM bits numWin + (p - eBase2) := by
            rw [hσ]
            have := blockSwap_second (eBaseDefault wE wM bits numWin) eBase2 (nE2 * wE)
              (p - eBase2) hdisj hi
            rwa [Nat.add_sub_cancel' hqe] at this
          rw [hGred, hσp, hframed2.1 _ (by omega),
              hER2.1 _ (by unfold inBlock; omega),
              expMulInputOf_e cuccaroAdder wE wM bits numWin nE2 (y_inv ^ e2 * V1 % 2 ^ bits) e2 _
                (by omega)]
          unfold twoBaseExpInputOfAsym
          rw [if_neg (by omega), if_pos (by omega),
              expMulInputOf_e cuccaroAdder wE wM bits numWin nE2 (y_inv ^ e2 * V1 % 2 ^ bits) e2 _
                (by omega)]
  · -- coset
    have hV1cr : IsCosetRep bits N V1 (g ^ e1 * x) := by
      refine ⟨?_, hV1lt⟩
      rw [hV1, Nat.mod_eq_of_lt hnowrap1, Nat.mul_mod (g ^ e1) y N, hcoset.1, ← Nat.mul_mod]
    have hfin := cosetRep_of_modProduct bits N (y_inv ^ e2) V1 hnowrap2
    refine ⟨?_, hfin.2⟩
    rw [Nat.mod_eq_of_lt hnowrap2, Nat.mul_mod (y_inv ^ e2) V1 N, hV1cr.1, ← Nat.mul_mod]
    congr 1; ring

#verify_clean FormalRV.Shor.WindowedCircuit.expMulInputOf_irrel_numExpWin_below_eBase
#verify_clean FormalRV.Shor.WindowedCircuit.windowedExpInPlaceQ_twoBaseAsym_cuccaro

end FormalRV.Shor.WindowedCircuit
