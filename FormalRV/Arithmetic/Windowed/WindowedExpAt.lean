/-
  FormalRV.Shor.WindowedCircuit — WindowedExpAt: the EXPONENT-BLOCK RELABEL ADAPTER for the selected
  windowed modexp gate, so a SECOND exponent block (above the default footprint) can be read.  Reuse-only:
  `ContiguousTransport.relabelGate` / `applyNat_relabelGate` + the framed theorem `windowedExpInPlaceQ_
  correct_framed_cuccaro`.  No new gate model.  `Gate.applyNat` basis level (not `uc_eval`).
-/
import FormalRV.Arithmetic.Windowed.WindowedExpBounded
import FormalRV.Arithmetic.Adder.ContiguousTransport
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo

/-- **Block swap.**  Swaps `[B1, B1+L)` with `[B2, B2+L)` and fixes everything else. -/
def blockSwap (B1 B2 L : Nat) : Nat → Nat := fun p =>
  if B1 ≤ p ∧ p < B1 + L then p - B1 + B2
  else if B2 ≤ p ∧ p < B2 + L then p - B2 + B1
  else p

/-- `blockSwap` is an involution when the two blocks are disjoint (`B1+L ≤ B2`). -/
theorem blockSwap_involutive (B1 B2 L : Nat) (hd : B1 + L ≤ B2) :
    Function.Involutive (blockSwap B1 B2 L) := by
  intro p
  by_cases hp1 : B1 ≤ p ∧ p < B1 + L
  · have hinner : blockSwap B1 B2 L p = p - B1 + B2 := by unfold blockSwap; rw [if_pos hp1]
    rw [hinner]; unfold blockSwap; split_ifs <;> omega
  · by_cases hp2 : B2 ≤ p ∧ p < B2 + L
    · have hinner : blockSwap B1 B2 L p = p - B2 + B1 := by
        unfold blockSwap; rw [if_neg hp1, if_pos hp2]
      rw [hinner]; unfold blockSwap; split_ifs <;> omega
    · have hinner : blockSwap B1 B2 L p = p := by unfold blockSwap; rw [if_neg hp1, if_neg hp2]
      rw [hinner]; exact hinner

/-- `blockSwap` is injective (from involutivity). -/
theorem blockSwap_injective (B1 B2 L : Nat) (hd : B1 + L ≤ B2) :
    Function.Injective (blockSwap B1 B2 L) :=
  (blockSwap_involutive B1 B2 L hd).injective

/-- `blockSwap` fixes everything strictly below `B1` (when `B1 ≤ B2`). -/
theorem blockSwap_fix_lt (B1 B2 L p : Nat) (hd : B1 ≤ B2) (hp : p < B1) :
    blockSwap B1 B2 L p = p := by
  unfold blockSwap; rw [if_neg (by omega), if_neg (by omega)]

/-- `blockSwap` sends the default block `B1 + i` (`i < L`) to the second block `B2 + i`. -/
theorem blockSwap_default (B1 B2 L i : Nat) (hi : i < L) :
    blockSwap B1 B2 L (B1 + i) = B2 + i := by
  unfold blockSwap; rw [if_pos (by omega)]; omega

/-- `blockSwap` sends the second block `B2 + i` (`i < L`) back to the default block `B1 + i`. -/
theorem blockSwap_second (B1 B2 L i : Nat) (hd : B1 + L ≤ B2) (hi : i < L) :
    blockSwap B1 B2 L (B2 + i) = B1 + i := by
  unfold blockSwap; rw [if_neg (by omega), if_pos (by omega)]; omega

/-- `blockSwap` fixes every index outside BOTH blocks. -/
theorem blockSwap_fix_outside (B1 B2 L p : Nat)
    (h1 : ¬ (B1 ≤ p ∧ p < B1 + L)) (h2 : ¬ (B2 ≤ p ∧ p < B2 + L)) :
    blockSwap B1 B2 L p = p := by
  unfold blockSwap; rw [if_neg h1, if_neg h2]

/-- The default exponent-block base of the selected windowed modexp (Cuccaro). -/
def eBaseDefault (wE wM bits numWin : Nat) : Nat :=
  1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM

/-- **The exponent-block relabel adapter.**  `windowedExpInPlaceQ` with its exponent block swapped to
    start at `eBase2` (the second block), so it READS the exponent from `[eBase2, eBase2 + nE·wE)` and
    leaves the default block untouched. -/
noncomputable def windowedExpInPlaceQAt (wE wM bits numWin g ginv nE eBase2 : Nat) : Gate :=
  relabelGate (blockSwap (eBaseDefault wE wM bits numWin) eBase2 (nE * wE))
    (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv nE)

/-- **Relabel transport for the adapter.**  `applyNat` of the adapter at a swapped position equals
    `applyNat` of the base gate on the pull-back state — the direct `applyNat_relabelGate` bridge.  On the
    σ-fixed shared region (accumulator/y/address, all `< eBaseDefault`) this reads off the adapter's action
    from the base gate's framed action on `F ∘ σ` (which carries the SECOND exponent block into the default
    slot). -/
theorem windowedExpInPlaceQAt_transport (wE wM bits numWin g ginv nE eBase2 : Nat)
    (hd : eBaseDefault wE wM bits numWin + nE * wE ≤ eBase2) (F : Nat → Bool) (p : Nat) :
    Gate.applyNat (windowedExpInPlaceQAt wE wM bits numWin g ginv nE eBase2) F
        (blockSwap (eBaseDefault wE wM bits numWin) eBase2 (nE * wE) p)
      = Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv nE)
          (fun q => F (blockSwap (eBaseDefault wE wM bits numWin) eBase2 (nE * wE) q)) p := by
  unfold windowedExpInPlaceQAt
  exact applyNat_relabelGate _
    (blockSwap_injective (eBaseDefault wE wM bits numWin) eBase2 (nE * wE) hd)
    (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv nE) F p

#verify_clean FormalRV.Shor.WindowedCircuit.blockSwap_involutive
#verify_clean FormalRV.Shor.WindowedCircuit.blockSwap_injective
#verify_clean FormalRV.Shor.WindowedCircuit.blockSwap_default
#verify_clean FormalRV.Shor.WindowedCircuit.blockSwap_fix_lt
#verify_clean FormalRV.Shor.WindowedCircuit.blockSwap_second
#verify_clean FormalRV.Shor.WindowedCircuit.blockSwap_fix_outside
#verify_clean FormalRV.Shor.WindowedCircuit.windowedExpInPlaceQAt_transport

end FormalRV.Shor.WindowedCircuit
