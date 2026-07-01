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
  split_ifs <;> first | rfl | omega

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

/-- **★ TWO-BASE EH selected-coset composition (Cuccaro, `Gate.applyNat` basis level).**  Running the
    selected windowed modexp with base `g` (exponent `e₁` in the default block) then the relabel adapter
    with base `y_inv` (exponent `e₂` in a SECOND block at `eBase2 ≥ expTopIdx+1`), on a clean input that
    coset-represents `x`, leaves the shared region encoding y-value
    `(y_inv^e₂ · (g^e₁·y % 2^bits)) % 2^bits`, which is a coset representative (mod `N`) of
    `g^e₁·y_inv^e₂·x` — under explicit off-wrap hypotheses.  Through the ACTUAL composed gates. -/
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
        (eBaseDefault wE wM bits numWin + i)) :
    (∀ p, p < eBaseDefault wE wM bits numWin →
        Gate.applyNat (Gate.seq (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
            (windowedExpInPlaceQAt wE wM bits numWin y_inv y_inv_inv numExpWin eBase2)) F0 p
          = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin
              (y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) % 2 ^ bits) e2 p)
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
  refine ⟨fun p hp => ?_, ?_⟩
  · -- Step B: seq unfolds; adapter transport at the σ-fixed shared position
    have hσp : σ p = p := by rw [hσ]; exact blockSwap_fix_lt _ _ _ _ (by omega) hp
    have htr := windowedExpInPlaceQAt_transport wE wM bits numWin y_inv y_inv_inv numExpWin eBase2
      (by omega)
      (Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) F0) p
    rw [← hσ] at htr
    calc Gate.applyNat (Gate.seq (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
            (windowedExpInPlaceQAt wE wM bits numWin y_inv y_inv_inv numExpWin eBase2)) F0 p
        = Gate.applyNat (windowedExpInPlaceQAt wE wM bits numWin y_inv y_inv_inv numExpWin eBase2)
            (Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) F0)
            (σ p) := by rw [hσp]; rfl
      _ = Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin y_inv y_inv_inv numExpWin)
            (fun q => Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
              F0 (σ q)) p := htr
      _ = Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin y_inv y_inv_inv numExpWin)
            (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin V1 e2) p := hframed2.1 p (by omega)
      _ = _ := expReady_cuccaro_eq_expMulInputOf_lt_eBase wE wM bits numWin numExpWin
            (y_inv ^ e2 * V1 % 2 ^ bits) e2 e2 _ hER2 p hp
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
