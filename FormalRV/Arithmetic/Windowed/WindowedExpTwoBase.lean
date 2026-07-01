/-
  FormalRV.Shor.WindowedCircuit — WindowedExpTwoBase: the two-base EH selected-coset composition at the
  `Gate.applyNat` basis level.  Runs the selected windowed modexp with base `g` (exponent block 1), then the
  RELABEL ADAPTER `windowedExpInPlaceQAt` with base `y_inv` reading a SECOND exponent block, and computes the
  y-register value `(y_inv^e₂ · (g^e₁·y % 2^bits)) % 2^bits`, a coset representative of `g^e₁·y_inv^e₂·x`.

  Reuse-only: the framed theorem (`windowedExpInPlaceQ_correct_framed_cuccaro`), the adapter transport
  (`windowedExpInPlaceQAt_transport`), the block-swap helpers, `windowedExpInPlaceQ_correct_cuccaro`, and the
  coset lemma.  `Gate.applyNat` basis level only — NOT `uc_eval`/superposition, NOT QFT scheduling, runway
  deviation, or resource weld.  No sorry / new axioms / native_decide.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpAt
import FormalRV.Arithmetic.Windowed.WindowedExpCoset
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCoset (IsCosetRep cosetRep_of_modProduct)

/-- `expMulInputOf` does not depend on the exponent below the exponent register (`< eBase`). -/
theorem expMulInputOf_irrel_below_eBase (A : Adder) (wE wM bits numWin numExpWin y e e' p : Nat)
    (hp : p < 1 + 2 * (wE + wM) + A.span bits + numWin * wM) :
    expMulInputOf A wE wM bits numWin numExpWin y e p
      = expMulInputOf A wE wM bits numWin numExpWin y e' p := by
  unfold expMulInputOf
  split_ifs <;> rfl

/-- **★ Cuccaro `ExpReady` → `expMulInputOf` bridge (below `eBase`).**  An `ExpReady` state equals the clean
    input encoding `expMulInputOf … V e'` (for ANY exponent `e'`) on the shared region `< eBaseDefault`:
    off the adder block by the frame + exponent-irrelevance; on the adder block both are `false` (the
    `ExpReady` clean conjuncts vs `expMulInputOf_low`), via the carry/augend/addend parity split. -/
theorem expReady_cuccaro_eq_expMulInputOf_lt_eBase
    (wE wM bits numWin numExpWin V e e' : Nat) (F : Nat → Bool)
    (hER : ExpReady cuccaroAdder wE wM bits numWin numExpWin V e F)
    (p : Nat) (hp : p < eBaseDefault wE wM bits numWin) :
    F p = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin V e' p := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hp' : p < 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := by
    unfold eBaseDefault at hp; exact hp
  by_cases hblk : inBlock (1 + 2 * (wE + wM)) (cuccaroAdder.span bits) p
  · -- adder block: both sides are `false`
    obtain ⟨hlo, hhi⟩ : 1 + 2 * (wE + wM) ≤ p ∧ p < 1 + 2 * (wE + wM) + (2 * bits + 1) := by
      unfold inBlock at hblk; omega
    have hFp : F p = false := by
      by_cases h0 : p = 1 + 2 * (wE + wM)
      · rw [h0]; exact hER.2.2.1
      · by_cases hpar : (p - (1 + 2 * (wE + wM))) % 2 = 1
        · have hi : p = 1 + 2 * (wE + wM) + 2 * ((p - (1 + 2 * (wE + wM)) - 1) / 2) + 1 := by omega
          have hib : (p - (1 + 2 * (wE + wM)) - 1) / 2 < bits := by omega
          rw [hi]; exact hER.2.2.2 _ hib
        · have hi : p = 1 + 2 * (wE + wM) + 2 * ((p - (1 + 2 * (wE + wM)) - 2) / 2) + 2 := by omega
          have hib : (p - (1 + 2 * (wE + wM)) - 2) / 2 < bits := by omega
          rw [hi]; exact hER.2.1 _ hib
    rw [hFp]
    exact (expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin V e' p
      (by unfold ulookup_ctrl_idx; omega) (by omega)).symm
  · rw [hER.1 p hblk]
    exact expMulInputOf_irrel_below_eBase cuccaroAdder wE wM bits numWin numExpWin V e e' p hp'

/-- **Slack index.**  At `expTopIdx` (one past the exponent register) an `ExpReady` state equals
    `expMulInputOf … V e'` — both are `false` (above the exponent register). -/
theorem expReady_cuccaro_eq_expMulInputOf_at_expEnd
    (wE wM bits numWin numExpWin V e e' : Nat) (F : Nat → Bool)
    (hER : ExpReady cuccaroAdder wE wM bits numWin numExpWin V e F) :
    F (expTopIdx wE wM bits numWin numExpWin)
      = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin V e'
          (expTopIdx wE wM bits numWin numExpWin) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hnotblk : ¬ inBlock (1 + 2 * (wE + wM)) (cuccaroAdder.span bits)
      (expTopIdx wE wM bits numWin numExpWin) := by
    unfold inBlock expTopIdx; omega
  rw [hER.1 _ hnotblk,
      expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin V e _ (by unfold expTopIdx; omega),
      expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin V e' _ (by unfold expTopIdx; omega),
      encodeReg_high _ _ _ _ (by unfold expTopIdx; omega),
      encodeReg_high _ _ _ _ (by unfold expTopIdx; omega)]

/-- **Two-base footprint dimension.**  Everything through the second exponent block: `eBase2 + nE·wE`. -/
def twoBaseExpDim (wE wM bits numWin numExpWin eBase2 : Nat) : Nat := eBase2 + numExpWin * wE

/-- **Canonical two-base basis state.**  Encodes the shared selected-exp footprint (`< expTopIdx+1`,
    y-register `= y`, default exponent block `= e₁`, slack `false`) and the SECOND exponent block at
    `eBase2` (`= e₂`), with the gap/external wires `false`.  Both the clean input (`y`) and the clean output
    (`finalY`) of the two-base gate have this exact shape — only the y-register value differs. -/
def twoBaseExpInputOf (wE wM bits numWin numExpWin y e1 e2 eBase2 : Nat) : Nat → Bool := fun p =>
  if p < expTopIdx wE wM bits numWin numExpWin + 1 then
    expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e1 p
  else if eBase2 ≤ p ∧ p < eBase2 + numExpWin * wE then
    expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e2
      (eBaseDefault wE wM bits numWin + (p - eBase2))
  else false

/-- **★ TWO-BASE EH selected-coset composition (Cuccaro, `Gate.applyNat` basis level) — FULL POINTWISE.**
    Running the selected windowed modexp with base `g` (exponent `e₁` in the default block) then the relabel
    adapter with base `y_inv` (exponent `e₂` in a SECOND block at `eBase2 ≥ expTopIdx+1`), on a clean input
    that coset-represents `x`, maps the canonical input `twoBaseExpInputOf … y e₁ e₂` to the canonical output
    `twoBaseExpInputOf … finalY e₁ e₂` on EVERY wire `< twoBaseExpDim` — shared region gets the y-value
    `finalY = (y_inv^e₂ · (g^e₁·y % 2^bits)) % 2^bits`; the default block preserves `e₁`; the second block
    preserves `e₂`; slack/gap wires stay `false` — and `finalY` is a coset representative (mod `N`) of
    `g^e₁·y_inv^e₂·x`.  Through the ACTUAL composed gates. -/
theorem windowedExpInPlaceQ_twoBase_cuccaro
    (wE wM bits numWin numExpWin g ginv y_inv y_inv_inv y e1 e2 N x eBase2 : Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hb1 : 1 ≤ bits)
    (hy : y < 2 ^ bits) (he1 : e1 < (2 ^ wE) ^ numExpWin) (he2 : e2 < (2 ^ wE) ^ numExpWin)
    (hg : g * ginv % 2 ^ bits = 1) (hyi : y_inv * y_inv_inv % 2 ^ bits = 1)
    (hcoset : IsCosetRep bits N y x)
    (hnowrap1 : g ^ e1 * y < 2 ^ bits)
    (hnowrap2 : y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) < 2 ^ bits)
    (heB2 : expTopIdx wE wM bits numWin numExpWin + 1 ≤ eBase2)
    (F0 : Nat → Bool)
    (hF0_below : ∀ p, p < expTopIdx wE wM bits numWin numExpWin + 1 →
      F0 p = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e1 p)
    (hF0_e2 : ∀ i, i < numExpWin * wE →
      F0 (eBase2 + i) = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e2
        (eBaseDefault wE wM bits numWin + i))
    (hF0_gap : ∀ p, expTopIdx wE wM bits numWin numExpWin + 1 ≤ p → p < eBase2 → F0 p = false) :
    (∀ p, p < twoBaseExpDim wE wM bits numWin numExpWin eBase2 →
        Gate.applyNat (Gate.seq (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
            (windowedExpInPlaceQAt wE wM bits numWin y_inv y_inv_inv numExpWin eBase2)) F0 p
          = twoBaseExpInputOf wE wM bits numWin numExpWin
              (y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) % 2 ^ bits) e1 e2 eBase2 p)
      ∧ IsCosetRep bits N (y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) % 2 ^ bits)
          (g ^ e1 * y_inv ^ e2 * x) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hwEM : 1 ≤ wE + wM := by omega
  have heDef : eBaseDefault wE wM bits numWin = 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM := by
    unfold eBaseDefault; rw [hspan]
  have heTop : expTopIdx wE wM bits numWin numExpWin
      = eBaseDefault wE wM bits numWin + numExpWin * wE := by
    unfold expTopIdx; rw [heDef]
  set σ := blockSwap (eBaseDefault wE wM bits numWin) eBase2 (numExpWin * wE) with hσ
  set V1 := g ^ e1 * y % 2 ^ bits with hV1
  have hV1lt : V1 < 2 ^ bits := by rw [hV1]; exact Nat.mod_lt _ (by positivity)
  -- Step A: framed gate1 + its ExpReady characterisation
  have hframed1 := windowedExpInPlaceQ_correct_framed_cuccaro wE wM bits numWin numExpWin g ginv y e1
    hwEM hb1 hbits F0 hF0_below
  have hER1 : ExpReady cuccaroAdder wE wM bits numWin numExpWin V1 e1
      (Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
        (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e1)) :=
    windowedExpInPlaceQ_correct_cuccaro wE wM bits numWin numExpWin g ginv y e1 hwM hbits hy he1 hg
  -- Step C: F1 ∘ σ agrees with canon2 = expMulInputOf … V1 e2 on the footprint
  have hagree2 : ∀ q, q < expTopIdx wE wM bits numWin numExpWin + 1 →
      Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) F0 (σ q)
        = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin V1 e2 q := by
    intro q hq
    by_cases hqlt : q < eBaseDefault wE wM bits numWin
    · have hσq : σ q = q := by rw [hσ]; exact blockSwap_fix_lt _ _ _ _ (by omega) hqlt
      rw [hσq, hframed1.1 q hq]
      exact expReady_cuccaro_eq_expMulInputOf_lt_eBase wE wM bits numWin numExpWin V1 e1 e2 _ hER1 q hqlt
    · by_cases hqtop : q = expTopIdx wE wM bits numWin numExpWin
      · subst hqtop
        have hσq : σ (expTopIdx wE wM bits numWin numExpWin) = expTopIdx wE wM bits numWin numExpWin := by
          rw [hσ]; exact blockSwap_fix_outside _ _ _ _ (by omega) (by omega)
        rw [hσq, hframed1.1 _ hq]
        exact expReady_cuccaro_eq_expMulInputOf_at_expEnd wE wM bits numWin numExpWin V1 e1 e2 _ hER1
      · -- default block: q = eBaseDefault + i, i < numExpWin·wE
        have hil : q - eBaseDefault wE wM bits numWin < numExpWin * wE := by omega
        have hqe : eBaseDefault wE wM bits numWin ≤ q := by omega
        have hσq : σ q = eBase2 + (q - eBaseDefault wE wM bits numWin) := by
          rw [hσ]
          have := blockSwap_default (eBaseDefault wE wM bits numWin) eBase2 (numExpWin * wE)
            (q - eBaseDefault wE wM bits numWin) hil
          rwa [Nat.add_sub_cancel' hqe] at this
        rw [hσq, hframed1.2 _ (by omega), hF0_e2 _ hil,
            expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin y e2 _ (by omega),
            expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin V1 e2 _ (by omega)]
        congr 1; omega
  -- Step D+E: apply framed gate2_inner, extract the final y-value
  have hframed2 := windowedExpInPlaceQ_correct_framed_cuccaro wE wM bits numWin numExpWin
    y_inv y_inv_inv V1 e2 hwEM hb1 hbits
    (fun q => Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) F0 (σ q))
    hagree2
  have hER2 : ExpReady cuccaroAdder wE wM bits numWin numExpWin (y_inv ^ e2 * V1 % 2 ^ bits) e2
      (Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin y_inv y_inv_inv numExpWin)
        (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin V1 e2)) :=
    windowedExpInPlaceQ_correct_cuccaro wE wM bits numWin numExpWin y_inv y_inv_inv V1 e2
      hwM hbits hV1lt he2 hyi
  -- σ is an involution (disjoint blocks), so `applyNat (seq g1 g2) F0 p` factors through the pull-back
  have hinv : Function.Involutive σ := by rw [hσ]; exact blockSwap_involutive _ _ _ (by omega)
  -- The transport reduction, valid at EVERY wire `p` (not just the shared region)
  have hGred : ∀ p, Gate.applyNat (Gate.seq (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
        (windowedExpInPlaceQAt wE wM bits numWin y_inv y_inv_inv numExpWin eBase2)) F0 p
      = Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin y_inv y_inv_inv numExpWin)
          (fun q => Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) F0 (σ q))
          (σ p) := by
    intro p
    have htr := windowedExpInPlaceQAt_transport wE wM bits numWin y_inv y_inv_inv numExpWin eBase2
      (by omega)
      (Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) F0) (σ p)
    rw [← hσ] at htr
    rw [hinv p] at htr
    exact htr
  refine ⟨fun p hp => ?_, ?_⟩
  · -- FULL pointwise: case-split on the position `p < twoBaseExpDim = eBase2 + nE·wE`
    by_cases hA : p < eBaseDefault wE wM bits numWin
    · -- shared region: transported gate2 acts as the ExpReady(finalY) state
      have hσp : σ p = p := by rw [hσ]; exact blockSwap_fix_lt _ _ _ _ (by omega) hA
      rw [hGred, hσp, hframed2.1 p (by omega),
          expReady_cuccaro_eq_expMulInputOf_lt_eBase wE wM bits numWin numExpWin
            (y_inv ^ e2 * V1 % 2 ^ bits) e2 e1 _ hER2 p hA]
      unfold twoBaseExpInputOf; rw [if_pos (by omega)]
    · by_cases hB : p < expTopIdx wE wM bits numWin numExpWin
      · -- default exponent block `[eBaseDefault, expTopIdx)`: gate2 does not touch it (σ maps it away),
        -- gate1 restores it to `e1`
        have hi : p - eBaseDefault wE wM bits numWin < numExpWin * wE := by omega
        have hqe : eBaseDefault wE wM bits numWin ≤ p := by omega
        have hσp : σ p = eBase2 + (p - eBaseDefault wE wM bits numWin) := by
          rw [hσ]
          have := blockSwap_default (eBaseDefault wE wM bits numWin) eBase2 (numExpWin * wE)
            (p - eBaseDefault wE wM bits numWin) hi
          rwa [Nat.add_sub_cancel' hqe] at this
        rw [hGred, hframed2.2 (σ p) (by rw [hσp]; omega)]
        show Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) F0
            (σ (σ p)) = _
        rw [hinv p, hframed1.1 p (by omega), hER1.1 p (by unfold inBlock; omega),
            expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin V1 e1 p (by omega)]
        unfold twoBaseExpInputOf
        rw [if_pos (by omega),
            expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin (y_inv ^ e2 * V1 % 2 ^ bits) e1 p (by omega)]
      · by_cases hC : p = expTopIdx wE wM bits numWin numExpWin
        · -- slack index: both sides `false` (above the exponent register)
          subst hC
          have hσp : σ (expTopIdx wE wM bits numWin numExpWin)
              = expTopIdx wE wM bits numWin numExpWin := by
            rw [hσ]; exact blockSwap_fix_outside _ _ _ _ (by omega) (by omega)
          rw [hGred, hσp, hframed2.1 _ (by omega),
              expReady_cuccaro_eq_expMulInputOf_at_expEnd wE wM bits numWin numExpWin
                (y_inv ^ e2 * V1 % 2 ^ bits) e2 e1 _ hER2]
          unfold twoBaseExpInputOf; rw [if_pos (by omega)]
        · by_cases hD : p < eBase2
          · -- gap `[expTopIdx+1, eBase2)`: neither gate touches it; input is `false`
            have hσp : σ p = p := by
              rw [hσ]; exact blockSwap_fix_outside _ _ _ _ (by omega) (by omega)
            rw [hGred, hframed2.2 (σ p) (by rw [hσp]; omega)]
            show Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) F0
                (σ (σ p)) = _
            rw [hinv p, hframed1.2 p (by omega), hF0_gap p (by omega) hD]
            unfold twoBaseExpInputOf; rw [if_neg (by omega), if_neg (by omega)]
          · -- second exponent block `[eBase2, eBase2+nE·wE)`: transported into the default slot, gate2
            -- restores it to `e2`
            have hi : p - eBase2 < numExpWin * wE := by
              have hlt : p < eBase2 + numExpWin * wE := by unfold twoBaseExpDim at hp; exact hp
              omega
            have hqe : eBase2 ≤ p := by omega
            have hσp : σ p = eBaseDefault wE wM bits numWin + (p - eBase2) := by
              rw [hσ]
              have := blockSwap_second (eBaseDefault wE wM bits numWin) eBase2 (numExpWin * wE)
                (p - eBase2) (by omega) hi
              rwa [Nat.add_sub_cancel' hqe] at this
            rw [hGred, hσp, hframed2.1 _ (by omega), hER2.1 _ (by unfold inBlock; omega),
                expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin (y_inv ^ e2 * V1 % 2 ^ bits) e2 _
                  (by omega)]
            unfold twoBaseExpInputOf
            rw [if_neg (by omega), if_pos (by omega),
                expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin (y_inv ^ e2 * V1 % 2 ^ bits) e2 _
                  (by omega)]
  · -- Step F: coset
    have hV1cr : IsCosetRep bits N V1 (g ^ e1 * x) := by
      refine ⟨?_, hV1lt⟩
      rw [hV1, Nat.mod_eq_of_lt hnowrap1, Nat.mul_mod (g ^ e1) y N, hcoset.1, ← Nat.mul_mod]
    have hfin := cosetRep_of_modProduct bits N (y_inv ^ e2) V1 hnowrap2
    refine ⟨?_, hfin.2⟩
    rw [Nat.mod_eq_of_lt hnowrap2, Nat.mul_mod (y_inv ^ e2) V1 N, hV1cr.1, ← Nat.mul_mod]
    congr 1; ring

#verify_clean FormalRV.Shor.WindowedCircuit.expMulInputOf_irrel_below_eBase
#verify_clean FormalRV.Shor.WindowedCircuit.expReady_cuccaro_eq_expMulInputOf_lt_eBase
#verify_clean FormalRV.Shor.WindowedCircuit.expReady_cuccaro_eq_expMulInputOf_at_expEnd
#verify_clean FormalRV.Shor.WindowedCircuit.windowedExpInPlaceQ_twoBase_cuccaro

end FormalRV.Shor.WindowedCircuit
