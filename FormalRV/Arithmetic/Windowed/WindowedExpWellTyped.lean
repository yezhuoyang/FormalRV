/-
  FormalRV.Shor.WindowedCircuit — WindowedExpWellTyped: the `Gate.WellTyped` stack for the selected windowed
  modexp gate and its two-base composition, the prerequisite for the `uc_eval` lift
  (`uc_eval_toUCom_acts_on_basis` needs `Gate.WellTyped`).  Reuse-only: the WindowedModNShor well-typed
  primitives (`copyWindow_wellTyped`, `lookupReadAt_wellTyped`, `accYSwap_cuccaro_wellTyped`,
  `wellTyped_foldl_seq_range`), `cuccaro_adder_correct_full`, `wellTyped_relabelGate`, `Gate.wellTyped_le`.
  No sorry / new axioms / native_decide.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpAt
import FormalRV.Shor.WindowedModNShor
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderCorrectness
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open FormalRV.Framework (Gate uc_eval f_to_vec)
open FormalRV.BQAlgo
open FormalRV.BQAlgo.WindowedModNShor (copyWindow_wellTyped lookupReadAt_wellTyped
  accYSwap_cuccaro_wellTyped wellTyped_foldl_seq_range)

/-- **`copyWindowAt` well-typed.**  The exp-window copy (source `srcBase + j·w + i`, address
    `1 + 2·(aOff+i)`) is well-typed when every source wire is `< dim` and every address wire is `< srcBase`
    (so control ≠ target and both in range).  Mirrors `copyWindow_wellTyped` with the address offset. -/
theorem copyWindowAt_wellTyped (w srcBase j aOff dim : Nat) (h0 : 0 < dim)
    (hctrl : ∀ i, i < w → srcBase + j * w + i < dim)
    (haddr : ∀ i, i < w → 1 + 2 * (aOff + i) < srcBase) :
    Gate.WellTyped dim (copyWindowAt w srcBase j aOff) := by
  unfold copyWindowAt
  apply wellTyped_foldl_seq_range _ w dim h0
  intro i hi
  have h1 := hctrl i hi
  have h2 := haddr i hi
  unfold ulookup_address_idx
  exact ⟨h1, by omega, by omega⟩

/-- **`lookupAddAtOf cuccaroAdder` well-typed** (read · add · read).  Reuses `lookupReadAt_wellTyped` (×2)
    and the Cuccaro adder's well-typedness (`cuccaro_adder_correct_full`, lifted by `Gate.wellTyped_le`). -/
theorem lookupAddAtOf_cuccaro_wellTyped (w bits : Nat) (T : Nat → Nat) (q_start dim : Nat)
    (hw : 0 < w) (hb1 : 1 ≤ bits)
    (hq : 2 * w ≤ q_start) (hdim : q_start + (2 * bits + 1) ≤ dim) :
    Gate.WellTyped dim (lookupAddAtOf cuccaroAdder w bits T bits q_start) := by
  have hread : Gate.WellTyped dim (lookupReadAt w (cuccaroAdder.addendIdx q_start) bits T) := by
    refine lookupReadAt_wellTyped w bits (cuccaroAdder.addendIdx q_start) T dim hw (by omega)
      (fun jj hjj => ⟨?_, ?_⟩)
    · show q_start + 2 * jj + 2 < dim; omega
    · show ulookup_and_idx (w - 1) ≠ q_start + 2 * jj + 2
      unfold ulookup_and_idx; omega
  have hadd : Gate.WellTyped dim (cuccaroAdder.circuit bits q_start) :=
    Gate.wellTyped_le
      (cuccaro_adder_correct_full bits q_start 0 0 (by positivity) (by positivity)).1 hdim
  exact ⟨⟨hread, hadd⟩, hread⟩

/-- One exponent-window step is well-typed (Cuccaro, actual layout). -/
theorem expWindowStepOf_cuccaro_wellTyped (wE wM bits numWin numExpWin : Nat) (T : Nat → Nat)
    (k j dim : Nat) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hk : k < numExpWin) (hj : j < numWin)
    (hdim : expTopIdx wE wM bits numWin numExpWin ≤ dim) :
    Gate.WellTyped dim (expWindowStepOf cuccaroAdder wE wM T bits (1 + 2 * (wE + wM))
      (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
      (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k j) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hjm : (j + 1) * wM ≤ numWin * wM := Nat.mul_le_mul (by omega) (le_refl wM)
  have hje : j * wM + wM = (j + 1) * wM := by ring
  have hkm : (k + 1) * wE ≤ numExpWin * wE := Nat.mul_le_mul (by omega) (le_refl wE)
  have hke : k * wE + wE = (k + 1) * wE := by ring
  unfold expTopIdx at hdim
  have hMul : Gate.WellTyped dim (copyWindowAt wM (1 + 2 * (wE + wM) + cuccaroAdder.span bits) j 0) :=
    copyWindowAt_wellTyped wM _ j 0 dim (by omega) (fun i hi => by omega) (fun i hi => by omega)
  have hExp : Gate.WellTyped dim
      (copyWindowAt wE (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k wM) :=
    copyWindowAt_wellTyped wE _ k wM dim (by omega) (fun i hi => by omega) (fun i hi => by omega)
  have hLa : Gate.WellTyped dim (lookupAddAtOf cuccaroAdder (wE + wM) bits T bits (1 + 2 * (wE + wM))) :=
    lookupAddAtOf_cuccaro_wellTyped (wE + wM) bits T (1 + 2 * (wE + wM)) dim hwEM hb1 (by omega) (by omega)
  exact ⟨⟨⟨⟨hMul, hExp⟩, hLa⟩, hExp⟩, hMul⟩

/-- One exponent-window pass is well-typed (fold over mul-windows). -/
theorem expWindowPassOf_cuccaro_wellTyped (wE wM bits numWin numExpWin : Nat) (Tfam : Nat → Nat → Nat)
    (k dim : Nat) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hk : k < numExpWin)
    (hdim : expTopIdx wE wM bits numWin numExpWin ≤ dim) :
    Gate.WellTyped dim (expWindowPassOf cuccaroAdder wE wM Tfam bits (1 + 2 * (wE + wM))
      (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
      (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin) := by
  unfold expWindowPassOf
  exact wellTyped_foldl_seq_range _ numWin dim (by unfold expTopIdx at hdim; omega)
    (fun j hj => expWindowStepOf_cuccaro_wellTyped wE wM bits numWin numExpWin (Tfam j) k j dim
      hwEM hb1 hk hj hdim)

/-- One in-place round is well-typed (pass ; accYSwap ; inverse pass). -/
theorem expWindowInPlaceOf_cuccaro_wellTyped (wE wM bits numWin numExpWin g_k g_kinv : Nat)
    (k dim : Nat) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hk : k < numExpWin) (hdim : expTopIdx wE wM bits numWin numExpWin ≤ dim) :
    Gate.WellTyped dim (expWindowInPlaceOf cuccaroAdder wE wM bits numWin g_k g_kinv k) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  unfold expWindowInPlaceOf
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact expWindowPassOf_cuccaro_wellTyped wE wM bits numWin numExpWin _ k dim hwEM hb1 hk hdim
  · exact accYSwap_cuccaro_wellTyped (wE + wM) bits dim (by unfold expTopIdx at hdim; omega)
  · exact expWindowPassOf_cuccaro_wellTyped wE wM bits numWin numExpWin _ k dim hwEM hb1 hk hdim

/-- **★ The selected windowed modexp gate is well-typed** (Cuccaro). -/
theorem windowedExpInPlaceQ_cuccaro_wellTyped (wE wM bits numWin numExpWin g ginv dim : Nat)
    (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hdim : expTopIdx wE wM bits numWin numExpWin ≤ dim) :
    Gate.WellTyped dim (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) := by
  unfold windowedExpInPlaceQ
  exact wellTyped_foldl_seq_range _ numExpWin dim (by unfold expTopIdx at hdim; omega)
    (fun k hk => expWindowInPlaceOf_cuccaro_wellTyped wE wM bits numWin numExpWin _ _ k dim
      hwEM hb1 hbits hk hdim)

/-- **★ The exponent-block relabel adapter is well-typed.**  Via `wellTyped_relabelGate` +
    `blockSwap_injective` (the swap maps `[0,dim)` into itself when `eBase2 + numExpWin·wE ≤ dim`). -/
theorem windowedExpInPlaceQAt_wellTyped (wE wM bits numWin numExpWin g ginv eBase2 dim : Nat)
    (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hswap : eBaseDefault wE wM bits numWin + numExpWin * wE ≤ eBase2)
    (hdim : eBase2 + numExpWin * wE ≤ dim) :
    Gate.WellTyped dim (windowedExpInPlaceQAt wE wM bits numWin g ginv numExpWin eBase2) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have heDef : eBaseDefault wE wM bits numWin = 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM := by
    unfold eBaseDefault; rw [hspan]
  have hbase : Gate.WellTyped dim (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) :=
    windowedExpInPlaceQ_cuccaro_wellTyped wE wM bits numWin numExpWin g ginv dim hwEM hb1 hbits
      (by unfold expTopIdx; omega)
  unfold windowedExpInPlaceQAt
  refine wellTyped_relabelGate _
    (blockSwap_injective (eBaseDefault wE wM bits numWin) eBase2 (numExpWin * wE) hswap) dim
    (fun x hx => ?_) _ hbase
  unfold blockSwap; split_ifs <;> omega

/-- **★ The two-base composed gate is well-typed.** -/
theorem twoBaseWindowedExpGate_wellTyped (wE wM bits numWin numExpWin g ginv y_inv y_inv_inv
    eBase2 dim : Nat) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hswap : eBaseDefault wE wM bits numWin + numExpWin * wE ≤ eBase2)
    (hdim : eBase2 + numExpWin * wE ≤ dim) :
    Gate.WellTyped dim (Gate.seq (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
      (windowedExpInPlaceQAt wE wM bits numWin y_inv y_inv_inv numExpWin eBase2)) := by
  have heDef : eBaseDefault wE wM bits numWin = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := rfl
  refine ⟨windowedExpInPlaceQ_cuccaro_wellTyped wE wM bits numWin numExpWin g ginv dim hwEM hb1 hbits ?_,
    windowedExpInPlaceQAt_wellTyped wE wM bits numWin numExpWin y_inv y_inv_inv eBase2 dim
      hwEM hb1 hbits hswap hdim⟩
  unfold expTopIdx
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  rw [heDef] at hswap; omega

/-- **★ `uc_eval` lift of the two-base composed gate.**  The verified two-base selected-coset gate, lifted
    to a unitary via `Gate.toUCom`, acts on any basis input `f_to_vec dim f` exactly as its classical
    `Gate.applyNat` action — through the ACTUAL composed `Gate.seq` object.  Direct
    `uc_eval_toUCom_acts_on_basis` + `twoBaseWindowedExpGate_wellTyped`. -/
theorem twoBaseWindowedExpGate_uc_eval (wE wM bits numWin numExpWin g ginv y_inv y_inv_inv
    eBase2 dim : Nat) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hswap : eBaseDefault wE wM bits numWin + numExpWin * wE ≤ eBase2)
    (hdim : eBase2 + numExpWin * wE ≤ dim) (f : Nat → Bool) :
    uc_eval (Gate.toUCom dim
        (Gate.seq (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
          (windowedExpInPlaceQAt wE wM bits numWin y_inv y_inv_inv numExpWin eBase2)))
        * f_to_vec dim f
      = f_to_vec dim (Gate.applyNat
          (Gate.seq (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
            (windowedExpInPlaceQAt wE wM bits numWin y_inv y_inv_inv numExpWin eBase2)) f) :=
  uc_eval_toUCom_acts_on_basis dim _
    (twoBaseWindowedExpGate_wellTyped wE wM bits numWin numExpWin g ginv y_inv y_inv_inv eBase2 dim
      hwEM hb1 hbits hswap hdim) f

#verify_clean FormalRV.Shor.WindowedCircuit.copyWindowAt_wellTyped
#verify_clean FormalRV.Shor.WindowedCircuit.lookupAddAtOf_cuccaro_wellTyped
#verify_clean FormalRV.Shor.WindowedCircuit.windowedExpInPlaceQ_cuccaro_wellTyped
#verify_clean FormalRV.Shor.WindowedCircuit.windowedExpInPlaceQAt_wellTyped
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseWindowedExpGate_wellTyped
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseWindowedExpGate_uc_eval

end FormalRV.Shor.WindowedCircuit
