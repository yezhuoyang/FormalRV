/-
  FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset — the ONE-PASS VARIABLE-MULTIPLICATION-WINDOW (partial
  final window) TWO-COSET STATE / off-bad / pmDist stack of the actual hbits-FREE in-place multiply gate
  `ehWindowInPlaceReducedAtMul` (Deliverables A + B + C).

  This ports the Rounds 64–66 two-coset stack of `EHWindowInPlaceTwoCosetAt` (over the OLD footprint
  `expMulInputAccOfV`, y-register width `numWin*wM`) onto the NEW hbits-free footprint
  `expMulInputAccOfVMul` (y-register width `bits`) and the NEW gate `ehWindowInPlaceReducedAtMul`.  NO
  hypothesis `hbits : numWin*wM = bits` appears in ANY theorem here — the multiplication register is tiled
  by the variable-width windows `mulWidths bits wMmax` (`mulNumWin bits wMmax` windows summing to EXACTLY
  `bits`), and the forward/inverse running sums are the reduced per-mul-window sums
  `∑_{l<mulNumWin} (base·2^(prefixW mulWidths l)·windowV mulWidths · l) % N`.

    • [A] `cosetBandStateTwoAtMul` (two-coset EH band over `expMulInputAccOfVMul`), `bandEmbed2AtMul`
      (+ `_injective`, `_val`), the amplitude classifiers, the HEADLINE
      `ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo` (genuine `uc_eval`, via
      `uc_eval_toUCom_acts_on_basis` + `ehWindowInPlaceReducedAtMul_per_term`).
    • [B] `ehWindowInPlaceReducedAtMul_onePass_twoCoset_offBad_univ`, `_total_mass_eq`,
      `_phys_badMass_univ`, ideal mass lemmas.
    • [C] `..._pre_qft_DataRelabelAgreeOff_R`, `..._pre_qft_{phys,ideal}_badMass_R`, and the KEY BAR
      `ehWindowInPlaceReducedAtMul_onePass_twoCoset_pmDist_le_R` — a pmDist bound on the ACTUAL new gate's
      uc_eval state, NO hbits.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulInPlace
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulPass
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulFootprint
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulPartialWindow
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceTwoCosetAt
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldPmDist
import FormalRV.Core.UComUnitary
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (writeReg writeReg_at writeReg_frame
  cuccaroAdder_augendIdx_inj encodeReg_at accYSwap lookupAddAtOf_cuccaro_wellTyped)
open FormalRV.BQAlgo.WindowedModNShor (accYSwap_cuccaro_wellTyped wellTyped_foldl_seq_range)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow mem_cosetWindow)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState cosetState_normSq cosetState_normalized permState)
open FormalRV.Shor.CosetBornWeight (bornWeightOn bornWeightOn_union_le)
open FormalRV.Shor.SelectedCosetAccumulatorBridge (accTopWrapBad cosetState_bornWeightOn_accTopWrapBad_le)
open FormalRV.Shor.GidneyInPlace.PhaseMarginalLift (DataRelabelAgreeOff)
open FormalRV.Shor.Approx (pmDist)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist (pmDist_le_of_dataRelabel_masses
  pmDist_permState_invariant)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (expBasis kron_sum_left
  expBasis_at_bitRev digitSwapFun digitSwapFun_lt digitSwapFun_involutive expBasis_sum_collapse
  sum_normSq_bitReverse)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset (sub_mem_cosetWindow off_bad_ge jointWrapBad2
  bornWeightOn_univ_uc_eval_preserved)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced (pow_inv_pairing)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW windowV windowV_lt prefixW_succ prefixW_mono
  widthsOf_pos_le)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulWidths mulNumWin prefixW_mulWidths mulDigit_lt
  expTableModNMul)
open FormalRV.Audit.GidneyEkera2021.EHMulPass (mulReducedSum_residue constReducedSum_residue
  ehWindowPassReducedAtMul ehWindowPassReducedAtMul_wellTyped expWindowPassOfAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFootprint
  (expMulInputOfVMul expMulInputOfVMul_ctrl expMulInputOfVMul_low expMulInputOfVMul_y expMulInputOfVMul_e
   expMulInputAccOfVMul expMulInputAccOfVMul_acc expMulInputAccOfVMul_y expMulInputAccOfVMul_e
   expMulInputAccOfVMul_offAugend expWindowStepOfAtMul expWindowStepOfAtMul_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace
  (ehWindowInPlaceReducedAtMul ehWindowInPlaceReducedAtMul_per_term expTableInvModNMul)

/-! ### Layout constants for the bits-wide multiplication footprint. -/

/-- Top qubit index of the bits-wide footprint: ctrl + address/AND (`2·(wEmax+wMmax)`) + adder block
    (`2·bits+1`) + y-register (`bits`) + exponent register (`Le`). -/
def expTopIdxVMul (wEmax wMmax bits Le : Nat) : Nat :=
  1 + 2 * (wEmax + wMmax) + (2 * bits + 1) + bits + Le

/-- The exponent BASE of the bits-wide footprint (below the `Le`-bit exponent register). -/
def eBaseDefaultVMul (wEmax wMmax bits : Nat) : Nat :=
  1 + 2 * (wEmax + wMmax) + (2 * bits + 1) + bits

theorem expTopIdxVMul_eq (wEmax wMmax bits Le : Nat) :
    expTopIdxVMul wEmax wMmax bits Le = eBaseDefaultVMul wEmax wMmax bits + Le := rfl

/-! ### Prerequisite: well-typedness of the bits-wide in-place multiply gate. -/

/-- Each variable-multiplication step (`window j`) is well-typed on the bits-wide footprint dimension.
    Mirror of `expWindowStepOfAt_cuccaro_wellTyped`, with the variable window width `mulWidths j ≤ wMmax`. -/
theorem expWindowStepOfAtMul_cuccaro_wellTyped (wEmax wMmax bits Le : Nat) (w : Nat → Nat) (T : Nat → Nat)
    (k j dim : Nat) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax) (hj : j < mulNumWin bits wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim) :
    Gate.WellTyped dim (expWindowStepOfAtMul cuccaroAdder wEmax wMmax (w k) ((mulWidths bits wMmax) j) T bits
      (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
      (prefixW (mulWidths bits wMmax) j)) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hwj : 0 < (mulWidths bits wMmax) j ∧ (mulWidths bits wMmax) j ≤ wMmax :=
    widthsOf_pos_le bits wMmax hwMmax j hj
  have hpref : prefixW (mulWidths bits wMmax) j + (mulWidths bits wMmax) j ≤ bits := by
    rw [← prefixW_succ]
    calc prefixW (mulWidths bits wMmax) (j + 1) ≤ prefixW (mulWidths bits wMmax) (mulNumWin bits wMmax) :=
          prefixW_mono _ hj
      _ = bits := prefixW_mulWidths bits wMmax hwMmax
  refine expWindowStepOfAtMul_wellTyped cuccaroAdder wEmax wMmax (w k) ((mulWidths bits wMmax) j) T bits
    (1 + 2 * (wEmax + wMmax))
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
    (prefixW (mulWidths bits wMmax) j) dim (by omega)
    (fun i hi => by omega) (fun i hi => by omega)
    (fun i hi => by omega) (fun i hi => by omega) ?_
  exact lookupAddAtOf_cuccaro_wellTyped (wEmax + wMmax) bits T (1 + 2 * (wEmax + wMmax)) dim hwEM hb1
    (by omega) (by omega)

/-- The reduced forward pass (`ehWindowPassReducedAtMul`) is well-typed on the bits-wide footprint dim. -/
theorem ehWindowPassReducedAtMul_cuccaro_wellTyped (wEmax wMmax bits g_k N Le : Nat) (w : Nat → Nat)
    (k dim : Nat) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim) :
    Gate.WellTyped dim (ehWindowPassReducedAtMul cuccaroAdder wEmax wMmax (w k) g_k N bits (prefixW w k)) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  exact ehWindowPassReducedAtMul_wellTyped cuccaroAdder wEmax wMmax (w k) g_k N bits (prefixW w k) dim
    (by omega)
    (fun j hj => expWindowStepOfAtMul_cuccaro_wellTyped wEmax wMmax bits Le w
      (expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
      k j dim hwEM hb1 hwk hkfit hwMmax hj hdim)

/-- The inverse pass (raw `expWindowPassOfAtMul` at the inverse table) is well-typed on the bits-wide dim. -/
theorem ehWindowInvPassOfAtMul_cuccaro_wellTyped (wEmax wMmax bits g_kinv N Le : Nat) (w : Nat → Nat)
    (k dim : Nat) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim) :
    Gate.WellTyped dim (FormalRV.Audit.GidneyEkera2021.EHMulPass.expWindowPassOfAtMul cuccaroAdder wEmax wMmax
      (w k) bits (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j)
        (prefixW (mulWidths bits wMmax) j) (w k)) (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  unfold FormalRV.Audit.GidneyEkera2021.EHMulPass.expWindowPassOfAtMul
  exact wellTyped_foldl_seq_range _ (mulNumWin bits wMmax) dim (by omega)
    (fun j hj => expWindowStepOfAtMul_cuccaro_wellTyped wEmax wMmax bits Le w
      (fun addr => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j)
        (prefixW (mulWidths bits wMmax) j) (w k) addr) k j dim hwEM hb1 hwk hkfit hwMmax hj hdim)

/-- **★★ The bits-wide in-place multiply gate is WELL-TYPED** (both reduced passes + the layout swap),
    fully discharged.  NO `hbits`. -/
theorem ehWindowInPlaceReducedAtMul_wellTyped (wEmax wMmax bits g_k g_kinv N Le dim : Nat)
    (w : Nat → Nat) (k : Nat) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim) :
    Gate.WellTyped dim (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ehWindowPassReducedAtMul_cuccaro_wellTyped wEmax wMmax bits g_k N Le w k dim hwEM hb1 hwk hkfit
      hwMmax hdim
  · exact accYSwap_cuccaro_wellTyped (wEmax + wMmax) bits dim (by omega)
  · exact ehWindowInvPassOfAtMul_cuccaro_wellTyped wEmax wMmax bits g_kinv N Le w k dim hwEM hb1 hwk hkfit
      hwMmax hdim

/-! ### Prerequisite: the clearing residue collapse for the bits-wide inverse running sum. -/

/-- **★ The bits-wide inverse running-sum clears the accumulator mod N.**  If `V ≡ (g_k^(windowV w e k))·y
    (mod N)` and `g_k·g_kinv ≡ 1`, then `(y + ∑_{l<mulNumWin} ((N − g_kinv^(windowV w e k) % N)·
    2^(prefixW mulWidths l)·windowV mulWidths V l) % N) % N = 0`.  The variable-mul analogue of
    `EHWindowInPlaceReduced.ehWindowInPlaceReducedAt_clearing_residue_modY`: the reduced running sum collapses
    mod N to `(N − aInv)·V` via `constReducedSum_residue`, then `mod_inv_cancel_identity`.  NO `hbits`. -/
theorem ehWindowInPlaceReducedAtMul_clearing_residue_modY
    (bits wMmax N g_k g_kinv y V e : Nat) (w : Nat → Nat) (k : Nat)
    (hwMmax : 0 < wMmax) (hN : 0 < N) (hV_lt : V < 2 ^ bits)
    (hVmod : V % N = g_k ^ windowV w e k % N * y % N)
    (hinv : g_k ^ windowV w e k % N * (g_kinv ^ windowV w e k % N) % N = 1) :
    (y + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
        ((N - g_kinv ^ windowV w e k % N) * 2 ^ prefixW (mulWidths bits wMmax) l
          * windowV (mulWidths bits wMmax) V l) % N) % N = 0 := by
  set a := g_k ^ windowV w e k % N with ha
  set aInv := g_kinv ^ windowV w e k % N with haInv
  have hy' : y % N < N := Nat.mod_lt _ hN
  have hainv : aInv < N := Nat.mod_lt _ hN
  have hVmod' : V % N = a * (y % N) % N :=
    hVmod.trans (Nat.ModEq.mul_left _ (Nat.mod_modEq y N).symm)
  have hsum : (∑ l ∈ Finset.range (mulNumWin bits wMmax),
      ((N - aInv) * 2 ^ prefixW (mulWidths bits wMmax) l
        * windowV (mulWidths bits wMmax) V l) % N) % N = ((N - aInv) * V) % N :=
    constReducedSum_residue (N - aInv) N bits wMmax V hwMmax hV_lt
  have hVe : V ≡ a * (y % N) [MOD N] := hVmod'
  have hchain : (y % N + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
        ((N - aInv) * 2 ^ prefixW (mulWidths bits wMmax) l
          * windowV (mulWidths bits wMmax) V l) % N)
      ≡ (y % N + (N - aInv) * (a * (y % N) % N)) [MOD N] :=
    Nat.ModEq.add_left (y % N)
      (hsum.trans ((Nat.ModEq.mul_left _ hVe).trans
        (Nat.ModEq.mul_left _ (Nat.mod_modEq (a * (y % N)) N).symm)))
  have hcong : (y + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
        ((N - aInv) * 2 ^ prefixW (mulWidths bits wMmax) l
          * windowV (mulWidths bits wMmax) V l) % N) % N
      = (y % N + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
          ((N - aInv) * 2 ^ prefixW (mulWidths bits wMmax) l
            * windowV (mulWidths bits wMmax) V l) % N) % N :=
    Nat.ModEq.add_right _ (Nat.mod_modEq y N).symm
  rw [hcong, show (y % N + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
        ((N - aInv) * 2 ^ prefixW (mulWidths bits wMmax) l
          * windowV (mulWidths bits wMmax) V l) % N) % N
      = (y % N + (N - aInv) * (a * (y % N) % N)) % N from hchain]
  exact FormalRV.BQAlgo.mod_inv_cancel_identity a aInv N (y % N) hN hy' hainv hinv

/-! ### Coupled-map helpers over the bits-wide reduced running sums. -/

/-- Forward reduced running sum on the multiplicand (variable multiplication windows). -/
noncomputable def SfwdAtMul (bits wMmax g_k N : Nat) (w : Nat → Nat) (e k vy : Nat) : Nat :=
  ∑ m ∈ Finset.range (mulNumWin bits wMmax),
    (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) m
      * windowV (mulWidths bits wMmax) vy m) % N

/-- The forward output (RESULT / y register). -/
noncomputable def VoutAtMul (bits wMmax g_k N : Nat) (w : Nat → Nat) (e k va vy : Nat) : Nat :=
  (va + SfwdAtMul bits wMmax g_k N w e k vy) % 2 ^ bits

/-- Inverse reduced running sum. -/
noncomputable def SinvAtMul (bits wMmax g_kinv N : Nat) (w : Nat → Nat) (e k V : Nat) : Nat :=
  ∑ l ∈ Finset.range (mulNumWin bits wMmax),
    ((N - g_kinv ^ windowV w e k % N) * 2 ^ prefixW (mulWidths bits wMmax) l
      * windowV (mulWidths bits wMmax) V l) % N

/-- The cleared accumulator. -/
noncomputable def CoutAtMul (bits wMmax g_k g_kinv N : Nat) (w : Nat → Nat) (e k va vy : Nat) : Nat :=
  (vy + SinvAtMul bits wMmax g_kinv N w e k (VoutAtMul bits wMmax g_k N w e k va vy)) % 2 ^ bits

/-- The multiplicand's ideal residue `(g_k^(windowV w e k)·rY) % N`. -/
def targetResidueAtMul (g_k N : Nat) (w : Nat → Nat) (e k rY : Nat) : Nat := g_k ^ windowV w e k * rY % N

/-- Each reduced running-sum term is `< N`, so `SfwdAtMul < mulNumWin · N` (`0 < mulNumWin`, `0 < N`). -/
theorem SfwdAtMul_lt (bits wMmax g_k N : Nat) (w : Nat → Nat) (e k vy : Nat) (hN : 0 < N)
    (hnw : 0 < mulNumWin bits wMmax) :
    SfwdAtMul bits wMmax g_k N w e k vy < mulNumWin bits wMmax * N := by
  unfold SfwdAtMul
  calc (∑ m ∈ Finset.range (mulNumWin bits wMmax),
          (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) m
            * windowV (mulWidths bits wMmax) vy m) % N)
      < ∑ _m ∈ Finset.range (mulNumWin bits wMmax), N := by
        apply Finset.sum_lt_sum_of_nonempty
        · rw [Finset.nonempty_range_iff]; omega
        · intro m _; exact Nat.mod_lt _ hN
    _ = mulNumWin bits wMmax * N := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Same bound for the inverse running sum. -/
theorem SinvAtMul_lt (bits wMmax g_kinv N : Nat) (w : Nat → Nat) (e k V : Nat) (hN : 0 < N)
    (hnw : 0 < mulNumWin bits wMmax) :
    SinvAtMul bits wMmax g_kinv N w e k V < mulNumWin bits wMmax * N := by
  unfold SinvAtMul
  calc (∑ l ∈ Finset.range (mulNumWin bits wMmax),
          ((N - g_kinv ^ windowV w e k % N) * 2 ^ prefixW (mulWidths bits wMmax) l
            * windowV (mulWidths bits wMmax) V l) % N)
      < ∑ _l ∈ Finset.range (mulNumWin bits wMmax), N := by
        apply Finset.sum_lt_sum_of_nonempty
        · rw [Finset.nonempty_range_iff]; omega
        · intro l _; exact Nat.mod_lt _ hN
    _ = mulNumWin bits wMmax * N := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ### Deliverable A — the two-coset band state + the genuine `uc_eval` action. -/

/-- **★★ The BITS-WIDE TWO-COSET EH band input.**  BOTH registers of the actual footprint
    `expMulInputAccOfVMul` in coset representation (accumulator residue `rAcc`, multiplicand residue `rY`, at
    fixed exponent `e`), on the `Le`-bit exponent register.  Bits-wide analogue of `cosetBandStateTwoAt`. -/
noncomputable def cosetBandStateTwoAtMul (wEmax wMmax bits Le N cm rAcc rY e : Nat) :
    Matrix (Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le)) (Fin 1) ℂ :=
  ∑ va ∈ cosetWindow (2 ^ bits) N cm rAcc, ∑ vy ∈ cosetWindow (2 ^ bits) N cm rY,
    ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      f_to_vec (expTopIdxVMul wEmax wMmax bits Le)
        (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (va : Nat) (vy : Nat) e)

/-- **★★★ Deliverable A — the genuine `uc_eval` STATE ACTION of the actual bits-wide in-place gate on the
    TWO-COSET input.**  Each footprint carries the per-term transformed values of
    `ehWindowInPlaceReducedAtMul_per_term` (accumulator ← CLEARED, multiplicand ← forward output `V`, exponent
    `e` preserved).  A genuine `uc_eval` state theorem on the ACTUAL syntactic gate: ONE
    `uc_eval_toUCom_acts_on_basis` distributed over the double sum, `% 2^bits` numerators kept literal.  NO
    `hbits`. -/
theorem ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo
    (wEmax wMmax bits g_k g_kinv N Le cm rAcc rY e : Nat) (w : Nat → Nat) (k : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) :
    uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
        (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
      * cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e
    = ∑ va ∈ cosetWindow (2 ^ bits) N cm rAcc, ∑ vy ∈ cosetWindow (2 ^ bits) N cm rY,
        ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
          f_to_vec (expTopIdxVMul wEmax wMmax bits Le)
            (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le
              (CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat))
              (VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat)) e) := by
  have hwt : Gate.WellTyped (expTopIdxVMul wEmax wMmax bits Le)
      (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k) := by
    have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
    exact ehWindowInPlaceReducedAtMul_wellTyped wEmax wMmax bits g_k g_kinv N Le
      (expTopIdxVMul wEmax wMmax bits Le) w k hwEM hb1 hwk hkfit hwMmax
      (by rw [expTopIdxVMul]; omega)
  unfold cosetBandStateTwoAtMul
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun va hva => ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun vy hvy => ?_)
  rw [Matrix.mul_smul, Matrix.mul_smul,
      FormalRV.BQAlgo.uc_eval_toUCom_acts_on_basis _ _ hwt _,
      ehWindowInPlaceReducedAtMul_per_term wEmax wMmax bits g_k g_kinv N Le (va : Nat) (vy : Nat)
        e w k hwMmax hwk hkfit]
  rfl

/-- **★★ The PAIRED embedding** of an `(accumulator, multiplicand)` value pair into a bits-wide footprint
    basis index (writes `p.1` into the augend band, `p.2` into the y-register band, exponent `e` fixed). -/
noncomputable def bandEmbed2AtMul (wEmax wMmax bits Le e : Nat)
    (p : Fin (2 ^ bits) × Fin (2 ^ bits)) : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le) :=
  ⟨funbool_to_nat (expTopIdxVMul wEmax wMmax bits Le)
      (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (p.1 : Nat) (p.2 : Nat) e),
   funbool_to_nat_lt _ _⟩

/-- **★★ The paired embedding is INJECTIVE.**  BOTH registers recovered: augend band via
    `expMulInputAccOfVMul_acc`, multiplicand band via `expMulInputAccOfVMul_y` (`i < bits` DIRECTLY, no
    `hbits`). -/
theorem bandEmbed2AtMul_injective (wEmax wMmax bits Le e : Nat) :
    Function.Injective (bandEmbed2AtMul wEmax wMmax bits Le e) := by
  intro p p' hpp
  have htop : expTopIdxVMul wEmax wMmax bits Le
      = 1 + 2 * (wEmax + wMmax) + (2 * bits + 1) + bits + Le := rfl
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hidx : ∀ i, cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) i
      = 1 + 2 * (wEmax + wMmax) + 2 * i + 1 := fun _ => rfl
  have hval := congrArg Fin.val hpp
  have hFG : ∀ q, q < expTopIdxVMul wEmax wMmax bits Le →
      expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (p.1 : Nat) (p.2 : Nat) e q
        = expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (p'.1 : Nat) (p'.2 : Nat) e q := by
    intro q hq
    have h1 := FormalRV.Framework.funbool_to_nat_testBit (expTopIdxVMul wEmax wMmax bits Le)
      (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (p.1 : Nat) (p.2 : Nat) e)
      (expTopIdxVMul wEmax wMmax bits Le - 1 - q) (by omega)
    have h2 := FormalRV.Framework.funbool_to_nat_testBit (expTopIdxVMul wEmax wMmax bits Le)
      (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (p'.1 : Nat) (p'.2 : Nat) e)
      (expTopIdxVMul wEmax wMmax bits Le - 1 - q) (by omega)
    have harg : expTopIdxVMul wEmax wMmax bits Le - 1
        - (expTopIdxVMul wEmax wMmax bits Le - 1 - q) = q := by omega
    rw [harg] at h1 h2
    rw [← h1, ← h2]
    exact congrArg (fun t => t.testBit (expTopIdxVMul wEmax wMmax bits Le - 1 - q)) hval
  have hfst : (p.1 : Nat) = (p'.1 : Nat) := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < bits
    · have hp : cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) i
          < expTopIdxVMul wEmax wMmax bits Le := by rw [hidx i, htop]; omega
      have h := hFG _ hp
      rw [expMulInputAccOfVMul_acc wEmax wMmax bits Le _ _ e i hi,
          expMulInputAccOfVMul_acc wEmax wMmax bits Le _ _ e i hi] at h
      exact h
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le p.1.isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le p'.1.isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  have hsnd : (p.2 : Nat) = (p'.2 : Nat) := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < bits
    · have hp : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + i
          < expTopIdxVMul wEmax wMmax bits Le := by rw [hspan, htop]; omega
      have h := hFG _ hp
      rw [expMulInputAccOfVMul_y wEmax wMmax bits Le _ _ e i hi,
          expMulInputAccOfVMul_y wEmax wMmax bits Le _ _ e i hi] at h
      exact h
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le p.2.isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le p'.2.isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  exact Prod.ext (Fin.ext hfst) (Fin.ext hsnd)

/-- **★★ The two-coset amplitude classifier (embedded index).**  Product uniform amplitude iff both
    coordinates lie in their coset windows, `0` otherwise.  Reuses `bandEmbed2AtMul_injective`. -/
theorem cosetBandStateTwoAtMul_apply_embed2 (wEmax wMmax bits Le N cm rAcc rY e : Nat)
    (za zy : Fin (2 ^ bits)) :
    cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e
        (bandEmbed2AtMul wEmax wMmax bits Le e (za, zy)) 0
      = (if za ∈ cosetWindow (2 ^ bits) N cm rAcc ∧ zy ∈ cosetWindow (2 ^ bits) N cm rY
          then ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) * ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) else 0) := by
  unfold cosetBandStateTwoAtMul
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have key : ∀ (va vy : Fin (2 ^ bits)),
      f_to_vec (expTopIdxVMul wEmax wMmax bits Le)
          (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (va : Nat) (vy : Nat) e)
          (bandEmbed2AtMul wEmax wMmax bits Le e (za, zy)) 0
        = (if va = za ∧ vy = zy then (1 : ℂ) else 0) := by
    intro va vy
    unfold f_to_vec
    rw [basis_vector_apply]
    congr 1
    apply propext
    constructor
    · intro h
      have hbe : bandEmbed2AtMul wEmax wMmax bits Le e (za, zy)
          = bandEmbed2AtMul wEmax wMmax bits Le e (va, vy) := Fin.ext h
      have := bandEmbed2AtMul_injective wEmax wMmax bits Le e hbe
      exact ⟨(Prod.ext_iff.mp this).1.symm, (Prod.ext_iff.mp this).2.symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [key, mul_ite, mul_one, mul_zero]
  by_cases hcond : za ∈ cosetWindow (2 ^ bits) N cm rAcc ∧ zy ∈ cosetWindow (2 ^ bits) N cm rY
  · obtain ⟨hza, hzy⟩ := hcond
    rw [if_pos ⟨hza, hzy⟩, Finset.sum_eq_single za]
    · rw [Finset.sum_eq_single zy]
      · rw [if_pos ⟨rfl, rfl⟩]
      · intro vy _ hvyne; rw [if_neg]; rintro ⟨_, h⟩; exact hvyne h
      · intro h; exact absurd hzy h
    · intro va _ hvane
      apply Finset.sum_eq_zero; intro vy _; rw [if_neg]; rintro ⟨h, _⟩; exact hvane h
    · intro h; exact absurd hza h
  · rw [if_neg hcond]
    apply Finset.sum_eq_zero; intro va hva
    apply Finset.sum_eq_zero; intro vy hvy
    rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hcond ⟨hva, hvy⟩

/-- **★★ The two-coset band state VANISHES off the paired embedding.** -/
theorem cosetBandStateTwoAtMul_apply_offEmbed2 (wEmax wMmax bits Le N cm rAcc rY e : Nat)
    (i : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le))
    (hi : ∀ va vy : Fin (2 ^ bits), i ≠ bandEmbed2AtMul wEmax wMmax bits Le e (va, vy)) :
    cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e i 0 = 0 := by
  unfold cosetBandStateTwoAtMul
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero; intro va _
  apply Finset.sum_eq_zero; intro vy _
  rw [show f_to_vec (expTopIdxVMul wEmax wMmax bits Le)
        (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (va : Nat) (vy : Nat) e) i 0 = 0 from
      basis_vector_apply_ne _ _ i 0 (fun habs => hi va vy (Fin.ext habs)), mul_zero, mul_zero]

/-! ### Deliverable B/C — coupled-inverse bijection + off-bad agreement. -/

/-- The state action, restated in the named helper functions `CoutAtMul`/`VoutAtMul` (definitionally the
    RHS of `ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo`). -/
theorem ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo_helpers
    (wEmax wMmax bits g_k g_kinv N Le cm rAcc rY e : Nat) (w : Nat → Nat) (k : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) :
    uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
        (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
      * cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e
    = ∑ va ∈ cosetWindow (2 ^ bits) N cm rAcc, ∑ vy ∈ cosetWindow (2 ^ bits) N cm rY,
        ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
          f_to_vec (expTopIdxVMul wEmax wMmax bits Le)
            (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le
              (CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat))
              (VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat)) e) :=
  ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo wEmax wMmax bits g_k g_kinv N Le cm rAcc rY e w k
    hwMmax hwk hkfit hwEM hb1

/-- **★★★ The coupled-inverse EXISTENCE (⟸).**  For a GOOD output pair `(za, zy)` there IS a good input
    `(va ∈ W₀, vy ∈ W_rY)` with `CoutAtMul = za`, `VoutAtMul = zy`.  Reuses the generic `sub_mem_cosetWindow`
    + the bits-wide `ehWindowInPlaceReducedAtMul_clearing_residue_modY` + `mulReducedSum_residue` +
    `pow_inv_pairing`.  NO `hbits`. -/
theorem twoCoset_good_output_preimageAtMul
    (wMmax bits g_k g_kinv N cm rY e : Nat) (w : Nat → Nat) (k : Nat)
    (za zy : Fin (2 ^ bits))
    (hwMmax : 0 < wMmax) (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hrY : rY < N)
    (hgg : g_k * g_kinv % N = 1)
    (hza : za ∈ cosetWindow (2 ^ bits) N cm 0)
    (hzy : zy ∈ cosetWindow (2 ^ bits) N cm (targetResidueAtMul g_k N w e k rY))
    (hzabad : za ∉ accTopWrapBad bits N cm (mulNumWin bits wMmax))
    (hzybad : zy ∉ accTopWrapBad bits N cm (mulNumWin bits wMmax)) :
    ∃ va ∈ cosetWindow (2 ^ bits) N cm 0, ∃ vy ∈ cosetWindow (2 ^ bits) N cm rY,
      CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat) = (za : Nat)
      ∧ VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat) = (zy : Nat) := by
  have htlt : targetResidueAtMul g_k N w e k rY < N := Nat.mod_lt _ hN
  have hinv := pow_inv_pairing g_k g_kinv N (windowV w e k) hgg
  have hzyres : (zy : Nat) % N = targetResidueAtMul g_k N w e k rY := by
    obtain ⟨j, _, hval⟩ := (mem_cosetWindow (2 ^ bits) N cm _ hN zy).mp hzy
    rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htlt]
  have hzyVmod : (zy : Nat) % N = g_k ^ windowV w e k % N * rY % N := by
    rw [hzyres]; unfold targetResidueAtMul
    exact Nat.ModEq.mul_right rY (Nat.mod_modEq _ N).symm
  have hSinvlt : SinvAtMul bits wMmax g_kinv N w e k (zy : Nat) < mulNumWin bits wMmax * N :=
    SinvAtMul_lt bits wMmax g_kinv N w e k _ hN hnw
  have hzage : mulNumWin bits wMmax * N ≤ (za : Nat) :=
    off_bad_ge bits N cm (mulNumWin bits wMmax) 0 za hN hN hza hzabad
  have hclear : (rY + SinvAtMul bits wMmax g_kinv N w e k (zy : Nat)) % N = 0 :=
    ehWindowInPlaceReducedAtMul_clearing_residue_modY bits wMmax N g_k g_kinv rY (zy : Nat) e w k
      hwMmax hN zy.isLt hzyVmod hinv
  have hvy_lt : (za : Nat) - SinvAtMul bits wMmax g_kinv N w e k (zy : Nat) < 2 ^ bits := by
    have := za.isLt; omega
  set vy : Fin (2 ^ bits) := ⟨(za : Nat) - SinvAtMul bits wMmax g_kinv N w e k (zy : Nat), hvy_lt⟩ with hvydef
  have hvy_mem : vy ∈ cosetWindow (2 ^ bits) N cm rY :=
    sub_mem_cosetWindow bits N cm (mulNumWin bits wMmax) 0 rY
      (SinvAtMul bits wMmax g_kinv N w e k (zy : Nat)) za vy
      hN hN hrY hza hzabad hSinvlt hclear rfl
  have hvyres : (vy : Nat) % N = rY := by
    obtain ⟨j, _, hval⟩ := (mem_cosetWindow (2 ^ bits) N cm rY hN vy).mp hvy_mem
    rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrY]
  have hSfwdres : SfwdAtMul bits wMmax g_k N w e k (vy : Nat) % N = targetResidueAtMul g_k N w e k rY := by
    have h1 : SfwdAtMul bits wMmax g_k N w e k (vy : Nat) % N = g_k ^ windowV w e k * (vy : Nat) % N :=
      mulReducedSum_residue g_k N bits wMmax w (vy : Nat) e k hwMmax vy.isLt
    rw [h1]; unfold targetResidueAtMul
    exact (Nat.ModEq.mul_left (g_k ^ windowV w e k)
      (show (vy : Nat) % N = rY % N by rw [hvyres, Nat.mod_eq_of_lt hrY]))
  have hSfwdlt : SfwdAtMul bits wMmax g_k N w e k (vy : Nat) < mulNumWin bits wMmax * N :=
    SfwdAtMul_lt bits wMmax g_k N w e k _ hN hnw
  have hzyge : mulNumWin bits wMmax * N ≤ (zy : Nat) :=
    off_bad_ge bits N cm (mulNumWin bits wMmax) _ zy hN htlt hzy hzybad
  have hva_lt : (zy : Nat) - SfwdAtMul bits wMmax g_k N w e k (vy : Nat) < 2 ^ bits := by
    have := zy.isLt; omega
  set va : Fin (2 ^ bits) := ⟨(zy : Nat) - SfwdAtMul bits wMmax g_k N w e k (vy : Nat), hva_lt⟩ with hvadef
  have hva_mem : va ∈ cosetWindow (2 ^ bits) N cm 0 :=
    sub_mem_cosetWindow bits N cm (mulNumWin bits wMmax) (targetResidueAtMul g_k N w e k rY) 0
      (SfwdAtMul bits wMmax g_k N w e k (vy : Nat)) zy va hN htlt hN hzy hzybad hSfwdlt
      (by rw [Nat.zero_add]; exact hSfwdres) rfl
  have hVout : VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat) = (zy : Nat) := by
    unfold VoutAtMul
    rw [show (va : Nat) + SfwdAtMul bits wMmax g_k N w e k (vy : Nat) = (zy : Nat) by
          simp only [hvadef]; omega, Nat.mod_eq_of_lt zy.isLt]
  have hCout : CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat) = (za : Nat) := by
    unfold CoutAtMul
    rw [hVout, show (vy : Nat) + SinvAtMul bits wMmax g_kinv N w e k (zy : Nat) = (za : Nat) by
          simp only [hvydef]; omega, Nat.mod_eq_of_lt za.isLt]
  exact ⟨va, hva_mem, vy, hvy_mem, hCout, hVout⟩

/-- **★★★ The coupled-inverse UNIQUENESS (⟹, forward wrap analysis).**  Any input `(va ∈ W₀, vy ∈ W_rY)`
    mapping to a GOOD output `(za, zy)` FORCES the ideal windows AND the explicit inverse.  NO `hbits`. -/
theorem twoCoset_good_output_preimage_forcedAtMul
    (wMmax bits g_k g_kinv N cm rY e : Nat) (w : Nat → Nat) (k : Nat)
    (za zy va vy : Fin (2 ^ bits))
    (hwMmax : 0 < wMmax) (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hrY : rY < N)
    (hfit : mulNumWin bits wMmax * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1)
    (hva : va ∈ cosetWindow (2 ^ bits) N cm 0) (hvy : vy ∈ cosetWindow (2 ^ bits) N cm rY)
    (hzabad : za ∉ accTopWrapBad bits N cm (mulNumWin bits wMmax))
    (hzybad : zy ∉ accTopWrapBad bits N cm (mulNumWin bits wMmax))
    (hCout : CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat) = (za : Nat))
    (hVout : VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat) = (zy : Nat)) :
    za ∈ cosetWindow (2 ^ bits) N cm 0
    ∧ zy ∈ cosetWindow (2 ^ bits) N cm (targetResidueAtMul g_k N w e k rY)
    ∧ (vy : Nat) = (za : Nat) - SinvAtMul bits wMmax g_kinv N w e k (zy : Nat)
    ∧ (va : Nat) = (zy : Nat) - SfwdAtMul bits wMmax g_k N w e k (vy : Nat) := by
  have htlt : targetResidueAtMul g_k N w e k rY < N := Nat.mod_lt _ hN
  have hinv := pow_inv_pairing g_k g_kinv N (windowV w e k) hgg
  obtain ⟨ja, hja, hvaval⟩ := (mem_cosetWindow (2 ^ bits) N cm 0 hN va).mp hva
  obtain ⟨jy, hjy, hvyval⟩ := (mem_cosetWindow (2 ^ bits) N cm rY hN vy).mp hvy
  have hva0 : (va : Nat) % N = 0 := by rw [hvaval, Nat.zero_add, Nat.mul_mod_left]
  have hvyres : (vy : Nat) % N = rY := by rw [hvyval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrY]
  have hvalt : (va : Nat) < 2 ^ cm * N := by
    rw [hvaval, Nat.zero_add]; exact mul_lt_mul_of_pos_right hja hN
  have hvylt : (vy : Nat) < 2 ^ cm * N := by
    rw [hvyval]; have h : (jy + 1) * N ≤ 2 ^ cm * N := Nat.mul_le_mul (by omega) (le_refl N)
    rw [Nat.add_mul, one_mul] at h; omega
  have hSfwdlt : SfwdAtMul bits wMmax g_k N w e k (vy : Nat) < mulNumWin bits wMmax * N :=
    SfwdAtMul_lt bits wMmax g_k N w e k _ hN hnw
  have hSinvlt : SinvAtMul bits wMmax g_kinv N w e k (zy : Nat) < mulNumWin bits wMmax * N :=
    SinvAtMul_lt bits wMmax g_kinv N w e k _ hN hnw
  have hSfwdres : SfwdAtMul bits wMmax g_k N w e k (vy : Nat) % N = targetResidueAtMul g_k N w e k rY := by
    have h1 : SfwdAtMul bits wMmax g_k N w e k (vy : Nat) % N = g_k ^ windowV w e k * (vy : Nat) % N :=
      mulReducedSum_residue g_k N bits wMmax w (vy : Nat) e k hwMmax vy.isLt
    rw [h1]; unfold targetResidueAtMul
    exact (Nat.ModEq.mul_left (g_k ^ windowV w e k)
      (show (vy : Nat) % N = rY % N by rw [hvyres, Nat.mod_eq_of_lt hrY]))
  have hVd : VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat)
      = ((va : Nat) + SfwdAtMul bits wMmax g_k N w e k (vy : Nat)) % 2 ^ bits := rfl
  have hnowrapV : (va : Nat) + SfwdAtMul bits wMmax g_k N w e k (vy : Nat) < 2 ^ bits := by
    by_contra h
    have hzysmall : (zy : Nat) < mulNumWin bits wMmax * N := by
      rw [← hVout, hVd, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := va.isLt; omega)]
      have := va.isLt; omega
    exact hzybad (by
      rw [accTopWrapBad, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hzysmall))⟩)
  have hVeq : (va : Nat) + SfwdAtMul bits wMmax g_k N w e k (vy : Nat) = (zy : Nat) := by
    rw [hVd, Nat.mod_eq_of_lt hnowrapV] at hVout; exact hVout
  have hCval : CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat)
      = ((vy : Nat) + SinvAtMul bits wMmax g_kinv N w e k (zy : Nat)) % 2 ^ bits := by
    have hd : CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat)
        = ((vy : Nat) + SinvAtMul bits wMmax g_kinv N w e k
            (VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat))) % 2 ^ bits := rfl
    rw [hd, hVout]
  have hnowrapC : (vy : Nat) + SinvAtMul bits wMmax g_kinv N w e k (zy : Nat) < 2 ^ bits := by
    by_contra h
    have hzasmall : (za : Nat) < mulNumWin bits wMmax * N := by
      rw [← hCout, hCval, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := vy.isLt; omega)]
      have := vy.isLt; omega
    exact hzabad (by
      rw [accTopWrapBad, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hzasmall))⟩)
  have hCeq : (vy : Nat) + SinvAtMul bits wMmax g_kinv N w e k (zy : Nat) = (za : Nat) := by
    rw [← hCout, hCval, Nat.mod_eq_of_lt hnowrapC]
  have hzyres : (zy : Nat) % N = targetResidueAtMul g_k N w e k rY := by
    rw [← hVeq, Nat.add_mod, hva0, Nat.zero_add, Nat.mod_mod, hSfwdres]
  have hzy_mem : zy ∈ cosetWindow (2 ^ bits) N cm (targetResidueAtMul g_k N w e k rY) := by
    have hb : (zy : Nat) < (2 ^ cm + mulNumWin bits wMmax) * N := by rw [← hVeq, Nat.add_mul]; omega
    have h1 : (zy : Nat) / N < 2 ^ cm + mulNumWin bits wMmax :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb)
    have hzydiv : (zy : Nat) / N < 2 ^ cm := by
      by_contra hge
      exact hzybad (by
        rw [accTopWrapBad, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inr ⟨Nat.not_lt.mp hge, h1⟩⟩)
    rw [mem_cosetWindow (2 ^ bits) N cm _ hN zy]
    refine ⟨(zy : Nat) / N, hzydiv, ?_⟩
    conv_lhs => rw [← Nat.div_add_mod (zy : Nat) N, hzyres]
    rw [Nat.mul_comm]; omega
  have hclear : (rY + SinvAtMul bits wMmax g_kinv N w e k (zy : Nat)) % N = 0 := by
    have hzyVmod : (zy : Nat) % N = g_k ^ windowV w e k % N * rY % N := by
      rw [hzyres]; unfold targetResidueAtMul; exact Nat.ModEq.mul_right rY (Nat.mod_modEq _ N).symm
    exact ehWindowInPlaceReducedAtMul_clearing_residue_modY bits wMmax N g_k g_kinv rY (zy : Nat) e w k
      hwMmax hN zy.isLt hzyVmod hinv
  have hzares : (za : Nat) % N = 0 := by
    have hvyme : (vy : Nat) ≡ rY [MOD N] := by
      show (vy : Nat) % N = rY % N; rw [hvyres, Nat.mod_eq_of_lt hrY]
    rw [← hCeq]
    calc ((vy : Nat) + SinvAtMul bits wMmax g_kinv N w e k (zy : Nat)) % N
        = (rY + SinvAtMul bits wMmax g_kinv N w e k (zy : Nat)) % N := hvyme.add_right _
      _ = 0 := hclear
  have hza_mem : za ∈ cosetWindow (2 ^ bits) N cm 0 := by
    have hb : (za : Nat) < (2 ^ cm + mulNumWin bits wMmax) * N := by rw [← hCeq, Nat.add_mul]; omega
    have h1 : (za : Nat) / N < 2 ^ cm + mulNumWin bits wMmax :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb)
    have hzadiv : (za : Nat) / N < 2 ^ cm := by
      by_contra hge
      exact hzabad (by
        rw [accTopWrapBad, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inr ⟨Nat.not_lt.mp hge, h1⟩⟩)
    rw [mem_cosetWindow (2 ^ bits) N cm _ hN za]
    refine ⟨(za : Nat) / N, hzadiv, ?_⟩
    conv_lhs => rw [← Nat.div_add_mod (za : Nat) N, hzares]
    rw [Nat.mul_comm]; omega
  exact ⟨hza_mem, hzy_mem, by omega, by omega⟩

/-- **★★★ Deliverable B — THE ONE-PASS TWO-COSET OFF-BAD AGREEMENT, on the actual bits-wide gate.**  OFF
    `jointWrapBad2.image (bandEmbed2AtMul …)`, the physical post-state AGREES entrywise with the ideal
    two-coset state at `targetResidueAtMul`.  NO `hbits`. -/
theorem ehWindowInPlaceReducedAtMul_onePass_twoCoset_offBad_univ
    (wEmax wMmax bits g_k g_kinv N Le cm rY e : Nat) (w : Nat → Nat) (k : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax)
    (hrY : rY < N) (hfit : mulNumWin bits wMmax * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1) :
    ∀ i, i ∉ (jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image
        (bandEmbed2AtMul wEmax wMmax bits Le e) →
      (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
            (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
          * cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 rY e) i 0
        = cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0
            (targetResidueAtMul g_k N w e k rY) e i 0 := by
  intro i hi
  by_cases hex : ∃ p : Fin (2 ^ bits) × Fin (2 ^ bits), i = bandEmbed2AtMul wEmax wMmax bits Le e p
  · obtain ⟨p, rfl⟩ := hex
    have hbad : p ∉ jointWrapBad2 bits N cm (mulNumWin bits wMmax) := fun h =>
      hi (Finset.mem_image_of_mem _ h)
    have hzabad : p.1 ∉ accTopWrapBad bits N cm (mulNumWin bits wMmax) := fun h =>
      hbad (by rw [jointWrapBad2, Finset.mem_union]
               exact Or.inl (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩))
    have hzybad : p.2 ∉ accTopWrapBad bits N cm (mulNumWin bits wMmax) := fun h =>
      hbad (by rw [jointWrapBad2, Finset.mem_union]
               exact Or.inr (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩))
    rw [cosetBandStateTwoAtMul_apply_embed2 wEmax wMmax bits Le N cm 0
          (targetResidueAtMul g_k N w e k rY) e p.1 p.2,
        ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo_helpers wEmax wMmax bits g_k g_kinv N Le cm 0
          rY e w k hwMmax hwk hkfit hwEM hb1]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hkey : ∀ (va vy : Fin (2 ^ bits)),
        f_to_vec (expTopIdxVMul wEmax wMmax bits Le)
            (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le
              (CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat))
              (VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat)) e)
            (bandEmbed2AtMul wEmax wMmax bits Le e (p.1, p.2)) 0
          = if (CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat) = (p.1 : Nat)
                ∧ VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat) = (p.2 : Nat))
              then (1 : ℂ) else 0 := by
      intro va vy
      have hClt : CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat) < 2 ^ bits :=
        Nat.mod_lt _ (by positivity)
      have hVlt : VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat) < 2 ^ bits :=
        Nat.mod_lt _ (by positivity)
      unfold f_to_vec
      rw [basis_vector_apply]
      congr 1
      apply propext
      constructor
      · intro h
        have hbe : bandEmbed2AtMul wEmax wMmax bits Le e (p.1, p.2)
            = bandEmbed2AtMul wEmax wMmax bits Le e (⟨_, hClt⟩, ⟨_, hVlt⟩) := Fin.ext h
        have heq := bandEmbed2AtMul_injective wEmax wMmax bits Le e hbe
        exact ⟨(congrArg (fun q => (q.1 : Nat)) heq).symm, (congrArg (fun q => (q.2 : Nat)) heq).symm⟩
      · rintro ⟨h1, h2⟩
        show funbool_to_nat (expTopIdxVMul wEmax wMmax bits Le)
            (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (p.1 : Nat) (p.2 : Nat) e)
          = funbool_to_nat (expTopIdxVMul wEmax wMmax bits Le)
            (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le
              (CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat))
              (VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat)) e)
        rw [h1, h2]
    simp only [hkey, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_product']
    by_cases hc : p.1 ∈ cosetWindow (2 ^ bits) N cm 0
        ∧ p.2 ∈ cosetWindow (2 ^ bits) N cm (targetResidueAtMul g_k N w e k rY)
    · rw [if_pos hc]
      obtain ⟨hzaW, hzyW⟩ := hc
      obtain ⟨va₀, hva₀, vy₀, hvy₀, hC₀, hV₀⟩ := twoCoset_good_output_preimageAtMul wMmax bits g_k g_kinv N
        cm rY e w k p.1 p.2 hwMmax hN hnw hrY hgg hzaW hzyW hzabad hzybad
      rw [Finset.sum_eq_single_of_mem (va₀, vy₀) (Finset.mem_product.mpr ⟨hva₀, hvy₀⟩)]
      · rw [if_pos ⟨hC₀, hV₀⟩]
      · rintro ⟨va, vy⟩ hmem hne
        rw [if_neg]
        rintro ⟨hC, hV⟩
        obtain ⟨hva_mem, hvy_mem⟩ := Finset.mem_product.mp hmem
        obtain ⟨_, _, hvyeq, hvaeq⟩ := twoCoset_good_output_preimage_forcedAtMul wMmax bits g_k g_kinv N
          cm rY e w k p.1 p.2 va vy hwMmax hN hnw hrY hfit hgg hva_mem hvy_mem hzabad hzybad hC hV
        obtain ⟨_, _, hvyeq0, hvaeq0⟩ := twoCoset_good_output_preimage_forcedAtMul wMmax bits g_k g_kinv N
          cm rY e w k p.1 p.2 va₀ vy₀ hwMmax hN hnw hrY hfit hgg hva₀ hvy₀ hzabad hzybad hC₀ hV₀
        apply hne
        have hvyeq' : (vy : Nat) = (vy₀ : Nat) := by rw [hvyeq, hvyeq0]
        have hvaeq' : (va : Nat) = (va₀ : Nat) := by rw [hvaeq, hvaeq0, hvyeq']
        exact Prod.ext (Fin.ext hvaeq') (Fin.ext hvyeq')
    · rw [if_neg hc]
      apply Finset.sum_eq_zero
      rintro ⟨va, vy⟩ hmem
      rw [if_neg]
      rintro ⟨hC, hV⟩
      obtain ⟨hva_mem, hvy_mem⟩ := Finset.mem_product.mp hmem
      obtain ⟨hza_mem, hzy_mem, _, _⟩ := twoCoset_good_output_preimage_forcedAtMul wMmax bits g_k g_kinv N
        cm rY e w k p.1 p.2 va vy hwMmax hN hnw hrY hfit hgg hva_mem hvy_mem hzabad hzybad hC hV
      exact hc ⟨hza_mem, hzy_mem⟩
  · simp only [not_exists] at hex
    rw [cosetBandStateTwoAtMul_apply_offEmbed2 wEmax wMmax bits Le N cm 0
          (targetResidueAtMul g_k N w e k rY) e i (fun va vy => hex (va, vy)),
        ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo_helpers wEmax wMmax bits g_k g_kinv N Le cm 0
          rY e w k hwMmax hwk hkfit hwEM hb1]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero; intro va _
    apply Finset.sum_eq_zero; intro vy _
    have hClt : CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat) < 2 ^ bits :=
      Nat.mod_lt _ (by positivity)
    have hVlt : VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat) < 2 ^ bits :=
      Nat.mod_lt _ (by positivity)
    rw [show f_to_vec (expTopIdxVMul wEmax wMmax bits Le)
          (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le
            (CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat))
            (VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat)) e) i 0 = 0 from
        basis_vector_apply_ne _ _ i 0 (fun habs => hex (⟨_, hClt⟩, ⟨_, hVlt⟩) (Fin.ext habs)),
        mul_zero, mul_zero]

/-! ### Deliverable B — the ideal + physical bad-MASS bounds over the joint wrap bad set. -/

/-- The two-coset band state's per-index Born weight FACTORS into two single-register `cosetState` weights. -/
theorem cosetBandStateTwoAtMul_normSq_embed2_factor (wEmax wMmax bits Le N cm rAcc rY e : Nat)
    (za zy : Fin (2 ^ bits)) :
    Complex.normSq (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e
        (bandEmbed2AtMul wEmax wMmax bits Le e (za, zy)) 0)
      = Complex.normSq (cosetState (2 ^ bits) N cm rAcc za 0)
        * Complex.normSq (cosetState (2 ^ bits) N cm rY zy 0) := by
  rw [cosetBandStateTwoAtMul_apply_embed2 wEmax wMmax bits Le N cm rAcc rY e za zy,
      cosetState_normSq, cosetState_normSq]
  have hns : Complex.normSq ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) = 1 / 2 ^ cm := by
    rw [Complex.normSq_ofReal, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
  by_cases h : za ∈ cosetWindow (2 ^ bits) N cm rAcc ∧ zy ∈ cosetWindow (2 ^ bits) N cm rY
  · obtain ⟨hza, hzy⟩ := h
    rw [if_pos ⟨hza, hzy⟩, if_pos hza, if_pos hzy, Complex.normSq_mul, hns]
  · rw [if_neg h, Complex.normSq_zero]
    rcases not_and_or.mp h with hza | hzy
    · rw [if_neg hza, zero_mul]
    · rw [if_neg hzy, mul_zero]

/-- The paired-image Born weight factorizes into two single-register `cosetState` sums. -/
theorem cosetBandStateTwoAtMul_bornWeightOn_image_factor (wEmax wMmax bits Le N cm rAcc rY e : Nat)
    (A B : Finset (Fin (2 ^ bits))) :
    bornWeightOn (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e)
        ((A ×ˢ B).image (bandEmbed2AtMul wEmax wMmax bits Le e))
      = (∑ za ∈ A, Complex.normSq (cosetState (2 ^ bits) N cm rAcc za 0))
        * (∑ zy ∈ B, Complex.normSq (cosetState (2 ^ bits) N cm rY zy 0)) := by
  unfold bornWeightOn
  rw [Finset.sum_image (fun x _ y _ h => bandEmbed2AtMul_injective wEmax wMmax bits Le e h),
      Finset.sum_congr rfl (fun p _ =>
        cosetBandStateTwoAtMul_normSq_embed2_factor wEmax wMmax bits Le N cm rAcc rY e p.1 p.2),
      Finset.sum_mul_sum]
  exact Finset.sum_product' (s := A) (t := B)
    (f := fun a b => Complex.normSq (cosetState (2 ^ bits) N cm rAcc a 0)
      * Complex.normSq (cosetState (2 ^ bits) N cm rY b 0))

/-- **★★ Deliverable B — the IDEAL JOINT bad-set MASS BOUND** (`≤ 2·mulNumWin/2^cm`). -/
theorem cosetBandStateTwoAtMul_jointWrapBad2_mass_le
    (wEmax wMmax bits Le N cm r' e : Nat)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hr' : r' < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitT : r' + (2 ^ cm - 1) * N < 2 ^ bits) :
    bornWeightOn (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 r' e)
        ((jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image (bandEmbed2AtMul wEmax wMmax bits Le e))
      ≤ 2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm := by
  have hn0 : (0 : Nat) / N ≤ mulNumWin bits wMmax := by simp
  have hnT : r' / N ≤ mulNumWin bits wMmax := by rw [Nat.div_eq_of_lt hr']; omega
  have hside : ∀ (A B : Finset (Fin (2 ^ bits))),
      bornWeightOn (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 r' e)
          ((A ×ˢ B).image (bandEmbed2AtMul wEmax wMmax bits Le e))
        = (∑ za ∈ A, Complex.normSq (cosetState (2 ^ bits) N cm 0 za 0))
          * (∑ zy ∈ B, Complex.normSq (cosetState (2 ^ bits) N cm r' zy 0)) :=
    fun A B => cosetBandStateTwoAtMul_bornWeightOn_image_factor wEmax wMmax bits Le N cm 0 r' e A B
  have htot0 : (∑ za ∈ Finset.univ, Complex.normSq (cosetState (2 ^ bits) N cm 0 za 0)) = 1 :=
    cosetState_normalized (2 ^ bits) N cm 0 hN (by omega)
  have htotT : (∑ zy ∈ Finset.univ, Complex.normSq (cosetState (2 ^ bits) N cm r' zy 0)) = 1 :=
    cosetState_normalized (2 ^ bits) N cm r' hN (by omega)
  have hm0 : (∑ za ∈ accTopWrapBad bits N cm (mulNumWin bits wMmax),
      Complex.normSq (cosetState (2 ^ bits) N cm 0 za 0)) ≤ (mulNumWin bits wMmax : ℝ) / 2 ^ cm :=
    cosetState_bornWeightOn_accTopWrapBad_le bits N cm (mulNumWin bits wMmax) 0 hN hn0
  have hmT : (∑ zy ∈ accTopWrapBad bits N cm (mulNumWin bits wMmax),
      Complex.normSq (cosetState (2 ^ bits) N cm r' zy 0)) ≤ (mulNumWin bits wMmax : ℝ) / 2 ^ cm :=
    cosetState_bornWeightOn_accTopWrapBad_le bits N cm (mulNumWin bits wMmax) r' hN hnT
  rw [jointWrapBad2, Finset.image_union]
  refine le_trans (bornWeightOn_union_le _ _ _) ?_
  rw [hside (accTopWrapBad bits N cm (mulNumWin bits wMmax)) Finset.univ,
      hside Finset.univ (accTopWrapBad bits N cm (mulNumWin bits wMmax)), htotT, htot0]
  have hcomb : (mulNumWin bits wMmax : ℝ) / 2 ^ cm + (mulNumWin bits wMmax : ℝ) / 2 ^ cm
      = 2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm := by ring
  nlinarith [hm0, hmT, htot0, htotT, hcomb]

/-- **★★ Deliverable B — the two-coset state is NORMALIZED** (total Born mass `1`). -/
theorem cosetBandStateTwoAtMul_normalized (wEmax wMmax bits Le N cm rAcc rY e : Nat)
    (hN : 0 < N)
    (hfitA : rAcc + (2 ^ cm - 1) * N < 2 ^ bits) (hfitY : rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    bornWeightOn (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e) Finset.univ = 1 := by
  have himg : bornWeightOn (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e) Finset.univ
      = bornWeightOn (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e)
          ((Finset.univ ×ˢ Finset.univ).image (bandEmbed2AtMul wEmax wMmax bits Le e)) := by
    unfold bornWeightOn
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hni
    rw [cosetBandStateTwoAtMul_apply_offEmbed2 wEmax wMmax bits Le N cm rAcc rY e i
          (fun va vy hib => hni (by rw [hib]
                                    exact Finset.mem_image_of_mem _
                                      (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))),
        Complex.normSq_zero]
  rw [himg, cosetBandStateTwoAtMul_bornWeightOn_image_factor wEmax wMmax bits Le N cm rAcc rY e
        Finset.univ Finset.univ,
      show (∑ za ∈ (Finset.univ : Finset (Fin (2 ^ bits))),
              Complex.normSq (cosetState (2 ^ bits) N cm rAcc za 0)) = 1 from
        cosetState_normalized (2 ^ bits) N cm rAcc hN hfitA,
      show (∑ zy ∈ (Finset.univ : Finset (Fin (2 ^ bits))),
              Complex.normSq (cosetState (2 ^ bits) N cm rY zy 0)) = 1 from
        cosetState_normalized (2 ^ bits) N cm rY hN hfitY, mul_one]

/-- **★★ Deliverable B — physical and ideal one-pass states have EQUAL total mass** (both `1`). -/
theorem ehWindowInPlaceReducedAtMul_onePass_twoCoset_total_mass_eq
    (wEmax wMmax bits g_k g_kinv N Le cm rY e : Nat) (w : Nat → Nat) (k : Nat)
    (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hwMmax : 0 < wMmax) (hN : 0 < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitY : rY + (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : targetResidueAtMul g_k N w e k rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    bornWeightOn (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
          (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
        * cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 rY e) Finset.univ
      = bornWeightOn (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0
          (targetResidueAtMul g_k N w e k rY) e) Finset.univ := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  rw [bornWeightOn_univ_uc_eval_preserved _
        (wellTyped_toUCom_of_Gate_WellTyped _ _
          (ehWindowInPlaceReducedAtMul_wellTyped wEmax wMmax bits g_k g_kinv N Le
            (expTopIdxVMul wEmax wMmax bits Le) w k hwEM hb1 hwk hkfit hwMmax
            (by rw [expTopIdxVMul]; omega)))
        (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 rY e),
      cosetBandStateTwoAtMul_normalized wEmax wMmax bits Le N cm 0 rY e hN (by omega) hfitY,
      cosetBandStateTwoAtMul_normalized wEmax wMmax bits Le N cm 0 (targetResidueAtMul g_k N w e k rY) e
        hN (by omega) hfitT]

/-- **★★★ Deliverable B — THE PHYSICAL-side BAD-MASS BOUND, on the actual bits-wide gate** (`≤
    2·mulNumWin/2^cm`), via total-mass equality + the off-bad agreement.  NO `hbits`. -/
theorem ehWindowInPlaceReducedAtMul_onePass_twoCoset_phys_badMass_univ
    (wEmax wMmax bits g_k g_kinv N Le cm rY e : Nat) (w : Nat → Nat) (k : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) (hwEM : 0 < wEmax + wMmax)
    (hb1 : 1 ≤ bits) (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hrY : rY < N)
    (hfit : mulNumWin bits wMmax * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitY : rY + (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : targetResidueAtMul g_k N w e k rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    bornWeightOn (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
          (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
        * cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 rY e)
        ((jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image (bandEmbed2AtMul wEmax wMmax bits Le e))
      ≤ 2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm := by
  rw [FormalRV.Shor.GidneyInPlace.InPlaceTargetMassLeg.bornWeightOn_eq_of_agree_off_of_total_eq _
        (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (targetResidueAtMul g_k N w e k rY) e) _
        (ehWindowInPlaceReducedAtMul_onePass_twoCoset_offBad_univ wEmax wMmax bits g_k g_kinv N Le cm
          rY e w k hwMmax hwk hkfit hwEM hb1 hN hnw hrY hfit hgg)
        (ehWindowInPlaceReducedAtMul_onePass_twoCoset_total_mass_eq wEmax wMmax bits g_k g_kinv N Le cm
          rY e w k hwk hkfit hwEM hb1 hwMmax hN hfit0 hfitY hfitT)]
  exact cosetBandStateTwoAtMul_jointWrapBad2_mass_le wEmax wMmax bits Le N cm
    (targetResidueAtMul g_k N w e k rY) e hN hnw (Nat.mod_lt _ hN) hfit0 hfitT

/-! ### Deliverable C — exponent-register KRON factorization. -/

/-- The data-band factor is EXPONENT-INDEPENDENT below `eBaseDefaultVMul`. -/
theorem expMulInputAccOfVMul_e_indep_below (wEmax wMmax bits Le acc₀ y e e' p : Nat)
    (hp : p < 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) :
    expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e p
      = expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e' p := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  unfold expMulInputAccOfVMul
  by_cases haug : ∃ i, i < bits ∧ p = cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) i
  · obtain ⟨i, hib, rfl⟩ := haug
    have hinj : ∀ a b, a < bits → b < bits →
        cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) a
          = cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) b → a = b :=
      fun a b _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wEmax + wMmax)) a b h
    rw [writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits acc₀ _ hinj i hib,
        writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits acc₀ _ hinj i hib]
  · simp only [not_exists, not_and] at haug
    rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits acc₀ _ _ haug,
        writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits acc₀ _ _ haug]
    unfold expMulInputOfVMul
    by_cases hc : p = ulookup_ctrl_idx
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc, if_pos (by omega), if_pos (by omega)]

/-- The exponent-register wire `eBaseDefaultVMul + j` (`j < Le`) reads `e.testBit j`. -/
theorem expMulInputAccOfVMul_expReg (wEmax wMmax bits Le acc₀ y e j : Nat) (hj : j < Le) :
    expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e
        (eBaseDefaultVMul wEmax wMmax bits + j) = e.testBit j := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hpos : eBaseDefaultVMul wEmax wMmax bits + j
      = 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + j := by
    rw [eBaseDefaultVMul, hspan]
  rw [hpos]
  exact expMulInputAccOfVMul_e wEmax wMmax bits Le acc₀ y e j hj

/-- **★ The exponent-register KRON split of the bits-wide footprint.** -/
theorem f_to_vec_footprint_kronVMul (wEmax wMmax bits Le acc₀ y e : Nat) :
    f_to_vec (expTopIdxVMul wEmax wMmax bits Le)
        (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e)
      = kron_vec
          (f_to_vec (eBaseDefaultVMul wEmax wMmax bits)
            (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e))
          (expBasis Le e) := by
  have hsplit := FormalRV.Framework.f_to_vec_kron_split (eBaseDefaultVMul wEmax wMmax bits) Le
    (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e)
  refine hsplit.trans ?_
  congr 1
  unfold expBasis f_to_vec
  congr 1
  refine funbool_to_nat_congr Le _ _ (fun j hj => ?_)
  exact expMulInputAccOfVMul_expReg wEmax wMmax bits Le acc₀ y e j hj

/-- The two-coset DATA-band state on `Fin (2^eBaseDefaultVMul)` with an accumulator-value relabel `av`. -/
noncomputable def dataBandStateTwoAtMul (wEmax wMmax bits Le N cm rAcc rY e : Nat) (av : ℕ → ℕ) :
    Matrix (Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) (Fin 1) ℂ :=
  ∑ va ∈ cosetWindow (2 ^ bits) N cm rAcc, ∑ vy ∈ cosetWindow (2 ^ bits) N cm rY,
    ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      f_to_vec (eBaseDefaultVMul wEmax wMmax bits)
        (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (av (va : Nat)) (vy : Nat) e)

/-- The two-coset data factor is EXPONENT-INDEPENDENT (only wires `< eBaseDefaultVMul` are read). -/
theorem dataBandStateTwoAtMul_e_indep (wEmax wMmax bits Le N cm rAcc rY e e' : Nat) (av : ℕ → ℕ) :
    dataBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e av
      = dataBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e' av := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  unfold dataBandStateTwoAtMul
  refine Finset.sum_congr rfl (fun va _ => ?_)
  refine Finset.sum_congr rfl (fun vy _ => ?_)
  have hfe : f_to_vec (eBaseDefaultVMul wEmax wMmax bits)
        (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (av (va : Nat)) (vy : Nat) e)
      = f_to_vec (eBaseDefaultVMul wEmax wMmax bits)
        (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (av (va : Nat)) (vy : Nat) e') := by
    unfold f_to_vec; congr 1
    refine funbool_to_nat_congr (eBaseDefaultVMul wEmax wMmax bits) _ _ (fun p hp => ?_)
    exact expMulInputAccOfVMul_e_indep_below wEmax wMmax bits Le (av (va : Nat)) (vy : Nat) e e' p
      (by rw [eBaseDefaultVMul] at hp; rw [hspan]; omega)
  rw [hfe]

/-- The PHYSICAL two-coset data factor (the coupled gate-output double sum restricted to the data band). -/
noncomputable def physDataBandTwoAtMul (wEmax wMmax bits g_k g_kinv N Le cm rY e : Nat)
    (w : Nat → Nat) (k : Nat) : Matrix (Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) (Fin 1) ℂ :=
  ∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm rY,
    ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      f_to_vec (eBaseDefaultVMul wEmax wMmax bits)
        (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le
          (CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat))
          (VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat)) e)

/-- **★★ The two-coset exponent-register KRON factorization.** -/
theorem cosetBandStateTwoAtMul_eq_kron (wEmax wMmax bits Le N cm rAcc rY e : Nat) :
    cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e
      = kron_vec (dataBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e (fun v => v))
          (expBasis Le e) := by
  unfold cosetBandStateTwoAtMul dataBandStateTwoAtMul
  rw [kron_sum_left]
  refine Finset.sum_congr rfl (fun va _ => ?_)
  rw [kron_sum_left]
  refine Finset.sum_congr rfl (fun vy _ => ?_)
  rw [kron_vec_smul_left, kron_vec_smul_left]
  exact congrArg (fun z => ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • z)
    (f_to_vec_footprint_kronVMul wEmax wMmax bits Le (va : Nat) (vy : Nat) e)

/-- **★★ The per-branch PHYSICAL kron factorization** of the actual gate's action. -/
theorem ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo_kron
    (wEmax wMmax bits g_k g_kinv N Le cm rY e : Nat) (w : Nat → Nat) (k : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) (hwEM : 0 < wEmax + wMmax)
    (hb1 : 1 ≤ bits) :
    uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
        (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
      * cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 rY e
    = kron_vec (physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm rY e w k)
        (expBasis Le e) := by
  rw [ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo_helpers wEmax wMmax bits g_k g_kinv N Le cm 0
        rY e w k hwMmax hwk hkfit hwEM hb1]
  unfold physDataBandTwoAtMul
  rw [kron_sum_left]
  refine Finset.sum_congr rfl (fun va _ => ?_)
  rw [kron_sum_left]
  refine Finset.sum_congr rfl (fun vy _ => ?_)
  rw [kron_vec_smul_left, kron_vec_smul_left]
  exact congrArg (fun z => ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • z)
    (f_to_vec_footprint_kronVMul wEmax wMmax bits Le
      (CoutAtMul bits wMmax g_k g_kinv N w e k (va : Nat) (vy : Nat))
      (VoutAtMul bits wMmax g_k N w e k (va : Nat) (vy : Nat)) e)

/-- The PHYSICAL two-coset exponent superposition `∑_e c e • cosetBandStateTwoAtMul … 0 (R e) e`. -/
noncomputable def cosetBandStateTwoExpSuperRAtMul (wEmax wMmax bits Le N cm : Nat)
    (R : ℕ → ℕ) (c : ℕ → ℂ) : Matrix (Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le)) (Fin 1) ℂ :=
  ∑ e ∈ Finset.range (2 ^ Le),
    c e • cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (R e) e

/-- The IDEAL two-coset exponent superposition. -/
noncomputable def cosetBandStateTwoIdealSuperRAtMul (wEmax wMmax bits Le N cm g_k : Nat)
    (w : Nat → Nat) (k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ) :
    Matrix (Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le)) (Fin 1) ℂ :=
  ∑ e ∈ Finset.range (2 ^ Le),
    c e • cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (targetResidueAtMul g_k N w e k (R e)) e

/-- **★★ The gate action on the two-coset exponent superposition BY LINEARITY.** -/
theorem ehWindowInPlaceReducedAtMul_on_cosetBandStateTwoExpSuperR
    (wEmax wMmax bits g_k g_kinv N Le cm : Nat) (w : Nat → Nat) (k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ) :
    uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
        (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
      * cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm R c
    = ∑ e ∈ Finset.range (2 ^ Le),
        c e • (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
            (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
          * cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (R e) e) := by
  unfold cosetBandStateTwoExpSuperRAtMul
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun e _ => by rw [Matrix.mul_smul])

/-- **★★ The PHYSICAL exponent-superposition kron SUM.** -/
theorem uc_eval_cosetBandStateTwoExpSuperRAtMul_eq_kronSum
    (wEmax wMmax bits g_k g_kinv N Le cm : Nat) (w : Nat → Nat) (k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) (hwEM : 0 < wEmax + wMmax)
    (hb1 : 1 ≤ bits) :
    uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
        (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
      * cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm R c
    = ∑ e ∈ Finset.range (2 ^ Le), c e •
        kron_vec (physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm (R e) e w k)
          (expBasis Le e) := by
  rw [ehWindowInPlaceReducedAtMul_on_cosetBandStateTwoExpSuperR]
  refine Finset.sum_congr rfl (fun e _ => congrArg (fun z => c e • z) ?_)
  exact ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo_kron wEmax wMmax bits g_k g_kinv N Le cm
    (R e) e w k hwMmax hwk hkfit hwEM hb1

/-- **★★ The IDEAL exponent-superposition kron SUM.** -/
theorem cosetBandStateTwoIdealSuperRAtMul_eq_kronSum
    (wEmax wMmax bits Le N cm g_k : Nat) (w : Nat → Nat) (k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ) :
    cosetBandStateTwoIdealSuperRAtMul wEmax wMmax bits Le N cm g_k w k R c
      = ∑ e ∈ Finset.range (2 ^ Le), c e •
          kron_vec (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0
              (targetResidueAtMul g_k N w e k (R e)) e (fun v => v))
            (expBasis Le e) := by
  unfold cosetBandStateTwoIdealSuperRAtMul
  refine Finset.sum_congr rfl (fun e _ => ?_)
  congr 1
  exact cosetBandStateTwoAtMul_eq_kron wEmax wMmax bits Le N cm 0
    (targetResidueAtMul g_k N w e k (R e)) e

/-! ### Deliverable C — the kron-SWAP machinery + the literal pre-QFT `DataRelabelAgreeOff`. -/

/-- The data-band factor is Le-AND-exponent-INDEPENDENT below `eBaseDefaultVMul`. -/
theorem expMulInputAccOfVMul_data_below (wEmax wMmax bits Le Le' acc₀ y e e' p : Nat)
    (hp : p < 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) :
    expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e p
      = expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le' acc₀ y e' p := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  unfold expMulInputAccOfVMul
  by_cases haug : ∃ i, i < bits ∧ p = cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) i
  · obtain ⟨i, hib, rfl⟩ := haug
    have hinj : ∀ a b, a < bits → b < bits →
        cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) a
          = cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) b → a = b :=
      fun a b _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wEmax + wMmax)) a b h
    rw [writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits acc₀ _ hinj i hib,
        writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits acc₀ _ hinj i hib]
  · simp only [not_exists, not_and] at haug
    rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits acc₀ _ _ haug,
        writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits acc₀ _ _ haug]
    unfold expMulInputOfVMul
    by_cases hc : p = ulookup_ctrl_idx
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc, if_pos (by omega), if_pos (by omega)]

/-- **★ The `e`-free DATA-register index for a two-coset representative pair** (bits-wide footprint). -/
noncomputable def dataEnc2AtMul (wEmax wMmax bits za zy : Nat) :
    Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits) :=
  ⟨funbool_to_nat (eBaseDefaultVMul wEmax wMmax bits)
      (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits 0 za zy 0),
   funbool_to_nat_lt _ _⟩

/-- **★ The two-coset DATA-register bad set** (control-independent image of `jointWrapBad2`). -/
noncomputable def twoCosetDataBadYAtMul (wEmax wMmax bits N cm : Nat) :
    Finset (Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) :=
  (jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image
    (fun p : Fin (2 ^ bits) × Fin (2 ^ bits) => dataEnc2AtMul wEmax wMmax bits (p.1 : Nat) (p.2 : Nat))

/-- The footprint index for `(data D, exponent e)`: `D·2^Le + bitReverseVal Le e`. -/
noncomputable def combIdxVMul (wEmax wMmax bits Le e : Nat)
    (D : Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) :
    Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le) :=
  ⟨D.val * 2 ^ Le + bitReverseVal Le e, by
    have hlt : bitReverseVal Le e < 2 ^ Le := bitReverseVal_lt _ _
    have hexp : expTopIdxVMul wEmax wMmax bits Le = eBaseDefaultVMul wEmax wMmax bits + Le := rfl
    rw [hexp, pow_add]
    calc D.val * 2 ^ Le + bitReverseVal Le e
        < D.val * 2 ^ Le + 2 ^ Le := by omega
      _ = (D.val + 1) * 2 ^ Le := by ring
      _ ≤ 2 ^ eBaseDefaultVMul wEmax wMmax bits * 2 ^ Le := Nat.mul_le_mul_right _ D.isLt⟩

/-- The block split of the paired embedding: `bandEmbed2AtMul e p = dataEnc2AtMul p · 2^Le + bitReverseVal Le e`. -/
theorem bandEmbed2AtMul_val (wEmax wMmax bits Le e : Nat) (p : Fin (2 ^ bits) × Fin (2 ^ bits)) :
    (bandEmbed2AtMul wEmax wMmax bits Le e p : Nat)
      = (dataEnc2AtMul wEmax wMmax bits (p.1 : Nat) (p.2 : Nat)).val * 2 ^ Le
        + bitReverseVal Le e := by
  show funbool_to_nat (eBaseDefaultVMul wEmax wMmax bits + Le)
      (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (p.1 : Nat) (p.2 : Nat) e) = _
  rw [funbool_to_nat_block_split (eBaseDefaultVMul wEmax wMmax bits) Le]
  congr 1
  · congr 1
    show funbool_to_nat (eBaseDefaultVMul wEmax wMmax bits)
        (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (p.1 : Nat) (p.2 : Nat) e)
      = funbool_to_nat (eBaseDefaultVMul wEmax wMmax bits)
        (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits 0 (p.1 : Nat) (p.2 : Nat) 0)
    refine funbool_to_nat_congr (eBaseDefaultVMul wEmax wMmax bits) _ _ (fun q hq => ?_)
    exact expMulInputAccOfVMul_data_below wEmax wMmax bits Le 0 (p.1 : Nat) (p.2 : Nat) e 0 q
      (by rw [eBaseDefaultVMul] at hq; have : cuccaroAdder.span bits = 2 * bits + 1 := rfl; omega)
  · unfold bitReverseVal
    refine funbool_to_nat_congr Le _ _ (fun j hj => ?_)
    exact expMulInputAccOfVMul_expReg wEmax wMmax bits Le (p.1 : Nat) (p.2 : Nat) e j hj

/-- Evaluate `kron_vec A B` at any index whose value splits as `D·2^Le + k`. -/
theorem kron_vec_apply_atVMul (wEmax wMmax bits Le : Nat)
    (A : Matrix (Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) (Fin 1) ℂ)
    (B : Matrix (Fin (2 ^ Le)) (Fin 1) ℂ)
    (D : Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) (k : Fin (2 ^ Le))
    (i : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le))
    (hi : (i : Nat) = D.val * 2 ^ Le + k.val) :
    kron_vec A B i 0 = A D 0 * B k 0 := by
  rw [kron_vec_apply]
  congr 1
  · congr 1; apply Fin.ext
    show (i : Nat) / 2 ^ Le = D.val
    rw [hi, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt k.isLt,
        Nat.zero_add]
  · congr 1; apply Fin.ext
    show (i : Nat) % 2 ^ Le = k.val
    rw [hi, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]

/-- The kron-SWAP basis permutation on `Fin (2^expTopIdxVMul)`. -/
noncomputable def cosetBandSwapVMul (wEmax wMmax bits Le : Nat) :
    Equiv.Perm (Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le)) where
  toFun := fun i => ⟨digitSwapFun (eBaseDefaultVMul wEmax wMmax bits) Le i.val,
    digitSwapFun_lt _ _ _ i.isLt⟩
  invFun := fun j => ⟨digitSwapFun Le (eBaseDefaultVMul wEmax wMmax bits) j.val, by
      have hj : (j : Nat) < 2 ^ (Le + eBaseDefaultVMul wEmax wMmax bits) := by
        rw [Nat.add_comm]; exact j.isLt
      have := digitSwapFun_lt Le (eBaseDefaultVMul wEmax wMmax bits) j.val hj
      rw [Nat.add_comm] at this; exact this⟩
  left_inv := fun i => by
    apply Fin.ext
    exact digitSwapFun_involutive (eBaseDefaultVMul wEmax wMmax bits) Le i.val i.isLt
  right_inv := fun j => by
    apply Fin.ext
    have hj : (j : Nat) < 2 ^ (Le + eBaseDefaultVMul wEmax wMmax bits) := by
      rw [Nat.add_comm]; exact j.isLt
    exact digitSwapFun_involutive Le (eBaseDefaultVMul wEmax wMmax bits) j.val hj

/-- `2^expTopIdxVMul / 2^Le = 2^eBaseDefaultVMul`. -/
theorem cosetBand_quot_eqVMul (wEmax wMmax bits Le : Nat) :
    2 ^ expTopIdxVMul wEmax wMmax bits Le / 2 ^ Le = 2 ^ eBaseDefaultVMul wEmax wMmax bits := by
  have hle : Le ≤ expTopIdxVMul wEmax wMmax bits Le := by
    have hd : expTopIdxVMul wEmax wMmax bits Le = eBaseDefaultVMul wEmax wMmax bits + Le := rfl
    omega
  rw [Nat.pow_div hle (by norm_num)]
  congr 1
  have hd : expTopIdxVMul wEmax wMmax bits Le = eBaseDefaultVMul wEmax wMmax bits + Le := rfl
  omega

/-- The swap-∘-kron reindex at a jointIdx entry. -/
theorem permState_cosetBandSwapVMul_kron_jointIdx (wEmax wMmax bits Le : Nat)
    (A : Matrix (Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) (Fin 1) ℂ)
    (B : Matrix (Fin (2 ^ Le)) (Fin 1) ℂ) (hle : Le ≤ expTopIdxVMul wEmax wMmax bits Le)
    (x : Fin (2 ^ Le))
    (y' : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le / 2 ^ Le)) :
    permState (cosetBandSwapVMul wEmax wMmax bits Le) (kron_vec A B)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = A (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0 * B x 0 := by
  have hyb : (y' : Nat) < 2 ^ eBaseDefaultVMul wEmax wMmax bits := by
    rw [← cosetBand_quot_eqVMul wEmax wMmax bits Le]; exact y'.isLt
  have hi : (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y' : Nat)
      = (x : Nat) * 2 ^ eBaseDefaultVMul wEmax wMmax bits + (y' : Nat) := by
    simp only [FormalRV.SQIRPort.ApproxTransfer.jointIdx, Fin.val_cast,
      cosetBand_quot_eqVMul wEmax wMmax bits Le]
  show kron_vec A B (cosetBandSwapVMul wEmax wMmax bits Le
      (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y')) 0 = _
  have hσ : (cosetBandSwapVMul wEmax wMmax bits Le
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') : Nat)
      = (y' : Nat) * 2 ^ Le + (x : Nat) := by
    show digitSwapFun (eBaseDefaultVMul wEmax wMmax bits) Le
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y' : Nat) = _
    rw [hi]
    unfold digitSwapFun
    rw [Nat.add_comm ((x : Nat) * 2 ^ eBaseDefaultVMul wEmax wMmax bits) (y' : Nat),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hyb,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos (eBaseDefaultVMul wEmax wMmax bits)),
        Nat.div_eq_of_lt hyb, Nat.zero_add]
  rw [kron_vec_apply_atVMul wEmax wMmax bits Le A B
        (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') x _ hσ]

/-- The kron-sum marginal after the swap. -/
theorem permState_swap_kronSum_marginalVMul (wEmax wMmax bits Le : Nat)
    (hle : Le ≤ expTopIdxVMul wEmax wMmax bits Le)
    (c : ℕ → ℂ) (Adata : ℕ → Matrix (Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) (Fin 1) ℂ)
    (S : Finset ℕ) (x : Fin (2 ^ Le))
    (y' : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le / 2 ^ Le)) :
    permState (cosetBandSwapVMul wEmax wMmax bits Le)
        ((∑ e ∈ S, c e • kron_vec (Adata e) (expBasis Le e)
          : Matrix (Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le)) (Fin 1) ℂ))
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = ∑ e ∈ S, c e * (Adata e (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0
          * expBasis Le e x 0) := by
  show (∑ e ∈ S, c e • kron_vec (Adata e) (expBasis Le e)
        : Matrix (Fin (2 ^ (eBaseDefaultVMul wEmax wMmax bits + Le))) (Fin 1) ℂ)
      (cosetBandSwapVMul wEmax wMmax bits Le
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y')) 0 = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  congr 1
  exact permState_cosetBandSwapVMul_kron_jointIdx wEmax wMmax bits Le (Adata e) (expBasis Le e) hle x y'

/-- Off the DATA bad set, `combIdxVMul` avoids the footprint bad set. -/
theorem combIdx2VMul_notMem_bandEmbed2AtMul (wEmax wMmax bits Le N cm e : Nat)
    (D : Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits))
    (hD : D ∉ twoCosetDataBadYAtMul wEmax wMmax bits N cm) :
    combIdxVMul wEmax wMmax bits Le e D
      ∉ (jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image (bandEmbed2AtMul wEmax wMmax bits Le e) := by
  classical
  intro hcontra
  rw [Finset.mem_image] at hcontra
  obtain ⟨p, hp, hpe⟩ := hcontra
  apply hD
  have hval : (bandEmbed2AtMul wEmax wMmax bits Le e p : Nat)
      = (combIdxVMul wEmax wMmax bits Le e D).val := congrArg Fin.val hpe
  rw [bandEmbed2AtMul_val wEmax wMmax bits Le e p] at hval
  have hcomb : (combIdxVMul wEmax wMmax bits Le e D).val
      = D.val * 2 ^ Le + bitReverseVal Le e := rfl
  rw [hcomb] at hval
  have hcancel : (dataEnc2AtMul wEmax wMmax bits (p.1 : Nat) (p.2 : Nat)).val * 2 ^ Le
      = D.val * 2 ^ Le := Nat.add_right_cancel hval
  have hDenc : (dataEnc2AtMul wEmax wMmax bits (p.1 : Nat) (p.2 : Nat)).val = D.val :=
    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hcancel
  rw [show D = dataEnc2AtMul wEmax wMmax bits (p.1 : Nat) (p.2 : Nat) from Fin.ext hDenc.symm]
  exact Finset.mem_image_of_mem _ hp

/-- **★★ The per-branch data off-bad agreement**: `physDataBandTwoAtMul D = dataBandStateTwoAtMul … (target)
    id D` off `twoCosetDataBadYAtMul`. -/
theorem dataBandTwoAtMul_offBad_R (wEmax wMmax bits g_k g_kinv N Le cm e rY : Nat) (w : Nat → Nat) (k : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) (hwEM : 0 < wEmax + wMmax)
    (hb1 : 1 ≤ bits) (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hrY : rY < N)
    (hfit : mulNumWin bits wMmax * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1)
    (D : Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits))
    (hD : D ∉ twoCosetDataBadYAtMul wEmax wMmax bits N cm) :
    physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm rY e w k D 0
      = dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (targetResidueAtMul g_k N w e k rY) e (fun v => v) D 0 := by
  classical
  have hkron_phys := ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo_kron wEmax wMmax bits g_k g_kinv N
    Le cm rY e w k hwMmax hwk hkfit hwEM hb1
  have hoffi := ehWindowInPlaceReducedAtMul_onePass_twoCoset_offBad_univ wEmax wMmax bits g_k g_kinv N
    Le cm rY e w k hwMmax hwk hkfit hwEM hb1 hN hnw hrY hfit hgg
    (combIdxVMul wEmax wMmax bits Le e D)
    (combIdx2VMul_notMem_bandEmbed2AtMul wEmax wMmax bits Le N cm e D hD)
  rw [hkron_phys, cosetBandStateTwoAtMul_eq_kron,
      kron_vec_apply_atVMul wEmax wMmax bits Le _ _ D
        ⟨bitReverseVal Le e, bitReverseVal_lt _ _⟩
        (combIdxVMul wEmax wMmax bits Le e D) rfl,
      kron_vec_apply_atVMul wEmax wMmax bits Le _ _ D
        ⟨bitReverseVal Le e, bitReverseVal_lt _ _⟩
        (combIdxVMul wEmax wMmax bits Le e D) rfl,
      expBasis_at_bitRev, mul_one, mul_one] at hoffi
  exact hoffi

/-- **★★★ Deliverable C HEADLINE — the literal pre-QFT `DataRelabelAgreeOff` for the bits-wide two-coset
    in-place multiply, on the ACTUAL `uc_eval (Gate.toUCom … ehWindowInPlaceReducedAtMul …)` state.**  NO
    `hbits`. -/
theorem ehWindowInPlaceReducedAtMul_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R
    (wEmax wMmax bits g_k g_kinv N Le cm : Nat) (w : Nat → Nat) (k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) (hwEM : 0 < wEmax + wMmax)
    (hb1 : 1 ≤ bits) (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hR : ∀ e, R e < N)
    (hfit : mulNumWin bits wMmax * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1)
    (hle : Le ≤ expTopIdxVMul wEmax wMmax bits Le) :
    DataRelabelAgreeOff (pow_dvd_pow 2 hle)
      (permState (cosetBandSwapVMul wEmax wMmax bits Le)
        (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
            (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
          * cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm R c))
      (permState (cosetBandSwapVMul wEmax wMmax bits Le)
        (cosetBandStateTwoIdealSuperRAtMul wEmax wMmax bits Le N cm g_k w k R c))
      1
      ((twoCosetDataBadYAtMul wEmax wMmax bits N cm).image
        (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le).symm)) := by
  classical
  intro x y' hy'
  have hD : Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y'
      ∉ twoCosetDataBadYAtMul wEmax wMmax bits N cm := by
    intro hmem
    apply hy'
    have hround : Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le).symm
        (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') = y' := by apply Fin.ext; rfl
    rw [← hround]
    exact Finset.mem_image_of_mem _ hmem
  have hLHS : permState (cosetBandSwapVMul wEmax wMmax bits Le)
        (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
            (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
          * cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm R c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = ∑ e ∈ Finset.range (2 ^ Le),
          c e * (physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm (R e) e w k
              (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0
            * expBasis Le e x 0) := by
    rw [uc_eval_cosetBandStateTwoExpSuperRAtMul_eq_kronSum wEmax wMmax bits g_k g_kinv N Le cm w k R c
      hwMmax hwk hkfit hwEM hb1]
    exact permState_swap_kronSum_marginalVMul wEmax wMmax bits Le hle c
      (fun e => physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm (R e) e w k)
      (Finset.range (2 ^ Le)) x y'
  have hRHS : permState (cosetBandSwapVMul wEmax wMmax bits Le)
        (cosetBandStateTwoIdealSuperRAtMul wEmax wMmax bits Le N cm g_k w k R c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = ∑ e ∈ Finset.range (2 ^ Le),
          c e * (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (targetResidueAtMul g_k N w e k (R e)) e
              (fun v => v) (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0
            * expBasis Le e x 0) := by
    rw [cosetBandStateTwoIdealSuperRAtMul_eq_kronSum wEmax wMmax bits Le N cm g_k w k R c]
    exact permState_swap_kronSum_marginalVMul wEmax wMmax bits Le hle c
      (fun e => dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0
        (targetResidueAtMul g_k N w e k (R e)) e (fun v => v))
      (Finset.range (2 ^ Le)) x y'
  simp only [Equiv.Perm.coe_one, id_eq]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [dataBandTwoAtMul_offBad_R wEmax wMmax bits g_k g_kinv N Le cm e (R e)
    w k hwMmax hwk hkfit hwEM hb1 hN hnw (hR e) hfit hgg
    (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') hD]

/-! ### Deliverable C — the per-branch data-register bad masses over `twoCosetDataBadYAtMul`. -/

/-- The paired data encoding is INJECTIVE. -/
theorem dataEnc2AtMul_injective (wEmax wMmax bits Le : Nat) :
    Function.Injective (fun p : Fin (2 ^ bits) × Fin (2 ^ bits) =>
      dataEnc2AtMul wEmax wMmax bits (p.1 : Nat) (p.2 : Nat)) := by
  intro p p' hpp
  have hval : (bandEmbed2AtMul wEmax wMmax bits Le 0 p : Nat)
      = (bandEmbed2AtMul wEmax wMmax bits Le 0 p' : Nat) := by
    rw [bandEmbed2AtMul_val wEmax wMmax bits Le 0 p,
        bandEmbed2AtMul_val wEmax wMmax bits Le 0 p', congrArg Fin.val hpp]
  exact bandEmbed2AtMul_injective wEmax wMmax bits Le 0 (Fin.ext hval)

/-- The footprint Born mass over `jointWrapBad2.image bandEmbed2AtMul` IS the data mass over
    `twoCosetDataBadYAtMul`. -/
theorem kron_expBasis_bornWeight_eq_dataMass_TwoAtMul (wEmax wMmax bits Le N cm e : Nat)
    (A : Matrix (Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) (Fin 1) ℂ) :
    bornWeightOn (kron_vec A (expBasis Le e))
        ((jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image (bandEmbed2AtMul wEmax wMmax bits Le e))
      = ∑ D ∈ twoCosetDataBadYAtMul wEmax wMmax bits N cm, Complex.normSq (A D 0) := by
  classical
  have h1 : bornWeightOn (kron_vec A (expBasis Le e))
        ((jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image (bandEmbed2AtMul wEmax wMmax bits Le e))
      = ∑ p ∈ jointWrapBad2 bits N cm (mulNumWin bits wMmax),
          Complex.normSq (kron_vec A (expBasis Le e) (bandEmbed2AtMul wEmax wMmax bits Le e p) 0) := by
    unfold bornWeightOn
    exact Finset.sum_image (fun p _ p' _ h => bandEmbed2AtMul_injective wEmax wMmax bits Le e h)
  have h2 : (∑ D ∈ twoCosetDataBadYAtMul wEmax wMmax bits N cm, Complex.normSq (A D 0))
      = ∑ p ∈ jointWrapBad2 bits N cm (mulNumWin bits wMmax),
          Complex.normSq (A (dataEnc2AtMul wEmax wMmax bits (p.1 : Nat) (p.2 : Nat)) 0) := by
    unfold twoCosetDataBadYAtMul
    exact Finset.sum_image (fun p _ p' _ h => dataEnc2AtMul_injective wEmax wMmax bits Le h)
  rw [h1, h2]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [kron_vec_apply_atVMul wEmax wMmax bits Le A (expBasis Le e)
        (dataEnc2AtMul wEmax wMmax bits (p.1 : Nat) (p.2 : Nat))
        ⟨bitReverseVal Le e, bitReverseVal_lt _ _⟩
        (bandEmbed2AtMul wEmax wMmax bits Le e p)
        (bandEmbed2AtMul_val wEmax wMmax bits Le e p),
      expBasis_at_bitRev, mul_one]

/-- **★★ The PHYSICAL per-branch data mass over `twoCosetDataBadYAtMul` is `≤ 2·mulNumWin/2^cm`.** -/
theorem physDataBandTwoAtMul_twoCosetDataBadYAtMul_mass_le_R
    (wEmax wMmax bits g_k g_kinv N Le cm e rY : Nat) (w : Nat → Nat) (k : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) (hwEM : 0 < wEmax + wMmax)
    (hb1 : 1 ≤ bits) (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hrY : rY < N)
    (hfit : mulNumWin bits wMmax * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitY : rY + (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : targetResidueAtMul g_k N w e k rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    (∑ D ∈ twoCosetDataBadYAtMul wEmax wMmax bits N cm,
        Complex.normSq (physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm rY e w k D 0))
      ≤ 2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm := by
  rw [← kron_expBasis_bornWeight_eq_dataMass_TwoAtMul wEmax wMmax bits Le N cm e
        (physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm rY e w k),
      ← ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo_kron wEmax wMmax bits g_k g_kinv N Le cm rY
        e w k hwMmax hwk hkfit hwEM hb1]
  exact ehWindowInPlaceReducedAtMul_onePass_twoCoset_phys_badMass_univ wEmax wMmax bits g_k g_kinv N Le
    cm rY e w k hwMmax hwk hkfit hwEM hb1 hN hnw hrY hfit hgg hfit0 hfitY hfitT

/-- **★★ The IDEAL per-branch data mass over `twoCosetDataBadYAtMul` is `≤ 2·mulNumWin/2^cm`.** -/
theorem idealDataBandTwoAtMul_twoCosetDataBadYAtMul_mass_le_R
    (wEmax wMmax bits g_k N Le cm e rY : Nat) (w : Nat → Nat) (k : Nat)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : targetResidueAtMul g_k N w e k rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    (∑ D ∈ twoCosetDataBadYAtMul wEmax wMmax bits N cm,
        Complex.normSq (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0
          (targetResidueAtMul g_k N w e k rY) e (fun v => v) D 0))
      ≤ 2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm := by
  rw [← kron_expBasis_bornWeight_eq_dataMass_TwoAtMul wEmax wMmax bits Le N cm e
        (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (targetResidueAtMul g_k N w e k rY) e
          (fun v => v)),
      ← cosetBandStateTwoAtMul_eq_kron wEmax wMmax bits Le N cm 0 (targetResidueAtMul g_k N w e k rY) e]
  exact cosetBandStateTwoAtMul_jointWrapBad2_mass_le wEmax wMmax bits Le N cm
    (targetResidueAtMul g_k N w e k rY) e hN hnw (Nat.mod_lt _ hN) hfit0 hfitT

/-! ### Deliverable C — the summed pre-QFT bad masses + the one-pass pmDist bridge. -/

/-- **★★ The PHYSICAL marginal COLLAPSED** to the single branch `e = bitReverseVal Le x.val`. -/
theorem physMarginal_collapse_R_TwoAtMul
    (wEmax wMmax bits g_k g_kinv N Le cm : Nat) (w : Nat → Nat) (k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) (hwEM : 0 < wEmax + wMmax)
    (hb1 : 1 ≤ bits) (hle : Le ≤ expTopIdxVMul wEmax wMmax bits Le)
    (x : Fin (2 ^ Le)) (y' : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le / 2 ^ Le)) :
    permState (cosetBandSwapVMul wEmax wMmax bits Le)
        (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
            (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
          * cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm R c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = c (bitReverseVal Le x.val)
        * physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm
            (R (bitReverseVal Le x.val)) (bitReverseVal Le x.val) w k
            (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0 := by
  rw [show permState (cosetBandSwapVMul wEmax wMmax bits Le)
          (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
              (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
            * cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm R c)
          (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
        = ∑ e ∈ Finset.range (2 ^ Le),
            c e * (physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm (R e) e w k
                (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0
              * expBasis Le e x 0)
      from by
        rw [uc_eval_cosetBandStateTwoExpSuperRAtMul_eq_kronSum wEmax wMmax bits g_k g_kinv N Le cm w k R c
          hwMmax hwk hkfit hwEM hb1]
        exact permState_swap_kronSum_marginalVMul wEmax wMmax bits Le hle c
          (fun e => physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm (R e) e w k)
          (Finset.range (2 ^ Le)) x y']
  rw [show (∑ e ∈ Finset.range (2 ^ Le),
          c e * (physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm (R e) e w k
              (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0 * expBasis Le e x 0))
        = ∑ e ∈ Finset.range (2 ^ Le),
          c e * (expBasis Le e x 0)
            * (physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm (R e) e w k
                (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0)
        from Finset.sum_congr rfl (fun e _ => by ring)]
  exact expBasis_sum_collapse Le c
    (fun e => physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm (R e) e w k
      (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0) x

/-- **★★ The IDEAL marginal COLLAPSED** to the single branch `e = bitReverseVal Le x.val`. -/
theorem idealMarginal_collapse_R_TwoAtMul
    (wEmax wMmax bits g_k N Le cm : Nat) (w : Nat → Nat) (k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hle : Le ≤ expTopIdxVMul wEmax wMmax bits Le)
    (x : Fin (2 ^ Le)) (y' : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le / 2 ^ Le)) :
    permState (cosetBandSwapVMul wEmax wMmax bits Le)
        (cosetBandStateTwoIdealSuperRAtMul wEmax wMmax bits Le N cm g_k w k R c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = c (bitReverseVal Le x.val)
        * dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0
            (targetResidueAtMul g_k N w (bitReverseVal Le x.val) k (R (bitReverseVal Le x.val)))
            (bitReverseVal Le x.val) (fun v => v)
            (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0 := by
  rw [show permState (cosetBandSwapVMul wEmax wMmax bits Le)
          (cosetBandStateTwoIdealSuperRAtMul wEmax wMmax bits Le N cm g_k w k R c)
          (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
        = ∑ e ∈ Finset.range (2 ^ Le),
            c e * (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (targetResidueAtMul g_k N w e k (R e)) e
                (fun v => v) (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0
              * expBasis Le e x 0)
      from by
        rw [cosetBandStateTwoIdealSuperRAtMul_eq_kronSum wEmax wMmax bits Le N cm g_k w k R c]
        exact permState_swap_kronSum_marginalVMul wEmax wMmax bits Le hle c
          (fun e => dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0
            (targetResidueAtMul g_k N w e k (R e)) e (fun v => v))
          (Finset.range (2 ^ Le)) x y']
  rw [show (∑ e ∈ Finset.range (2 ^ Le),
          c e * (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (targetResidueAtMul g_k N w e k (R e)) e
              (fun v => v) (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0 * expBasis Le e x 0))
        = ∑ e ∈ Finset.range (2 ^ Le),
          c e * (expBasis Le e x 0)
            * (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (targetResidueAtMul g_k N w e k (R e)) e
                (fun v => v) (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0)
        from Finset.sum_congr rfl (fun e _ => by ring)]
  exact expBasis_sum_collapse Le c
    (fun e => dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (targetResidueAtMul g_k N w e k (R e)) e
      (fun v => v) (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0) x

/-- The `Fin.cast` reindex of a sum over `twoCosetDataBadYAtMul.image (Fin.cast …symm)`. -/
theorem sum_cast_twoCosetDataBadYAtMul (wEmax wMmax bits Le N cm : Nat)
    (F : Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits) → ℝ) :
    (∑ y' ∈ (twoCosetDataBadYAtMul wEmax wMmax bits N cm).image
          (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le).symm),
        F (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y'))
      = ∑ D ∈ twoCosetDataBadYAtMul wEmax wMmax bits N cm, F D := by
  classical
  rw [Finset.sum_image (fun a _ b _ hab => by
    have := congrArg Fin.val hab; exact Fin.ext (by simpa using this))]
  refine Finset.sum_congr rfl (fun D _ => ?_)
  rfl

/-- **★★★ The TOTAL PHYSICAL summed bad mass over the exponent superposition** `≤
    (∑ₑ‖c e‖²)·(2·mulNumWin/2^cm)`. -/
theorem ehWindowInPlaceReducedAtMul_onePass_twoCoset_pre_qft_phys_badMass_R
    (wEmax wMmax bits g_k g_kinv N Le cm : Nat) (w : Nat → Nat) (k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) (hwEM : 0 < wEmax + wMmax)
    (hb1 : 1 ≤ bits) (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hR : ∀ e, R e < N)
    (hgg : g_k * g_kinv % N = 1) (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : Le ≤ expTopIdxVMul wEmax wMmax bits Le) :
    (∑ x : Fin (2 ^ Le),
        ∑ y' ∈ (twoCosetDataBadYAtMul wEmax wMmax bits N cm).image
            (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le).symm),
        Complex.normSq
          (permState (cosetBandSwapVMul wEmax wMmax bits Le)
              (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
                  (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
                * cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm R c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0))
      ≤ (∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e)) * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm) := by
  classical
  have hstep : ∀ (x : Fin (2 ^ Le)) (y' : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le / 2 ^ Le)),
      Complex.normSq
          (permState (cosetBandSwapVMul wEmax wMmax bits Le)
              (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
                  (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
                * cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm R c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0)
        = Complex.normSq (c (bitReverseVal Le x.val))
          * Complex.normSq (physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm
              (R (bitReverseVal Le x.val)) (bitReverseVal Le x.val) w k
              (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0) := by
    intro x y'
    rw [physMarginal_collapse_R_TwoAtMul wEmax wMmax bits g_k g_kinv N Le cm w k R c
      hwMmax hwk hkfit hwEM hb1 hle x y', Complex.normSq_mul]
  calc (∑ x : Fin (2 ^ Le),
        ∑ y' ∈ (twoCosetDataBadYAtMul wEmax wMmax bits N cm).image
            (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le).symm), Complex.normSq _)
      = ∑ x : Fin (2 ^ Le),
          Complex.normSq (c (bitReverseVal Le x.val))
            * (∑ y' ∈ (twoCosetDataBadYAtMul wEmax wMmax bits N cm).image
                  (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le).symm),
                Complex.normSq (physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm
                  (R (bitReverseVal Le x.val)) (bitReverseVal Le x.val) w k
                  (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0)) :=
        Finset.sum_congr rfl (fun x _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y' _ => hstep x y'))
    _ ≤ ∑ x : Fin (2 ^ Le),
          Complex.normSq (c (bitReverseVal Le x.val)) * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
        rw [sum_cast_twoCosetDataBadYAtMul wEmax wMmax bits Le N cm
          (fun D => Complex.normSq (physDataBandTwoAtMul wEmax wMmax bits g_k g_kinv N Le cm
            (R (bitReverseVal Le x.val)) (bitReverseVal Le x.val) w k D 0))]
        refine physDataBandTwoAtMul_twoCosetDataBadYAtMul_mass_le_R wEmax wMmax bits g_k g_kinv N Le cm
          (bitReverseVal Le x.val) (R (bitReverseVal Le x.val)) w k
          hwMmax hwk hkfit hwEM hb1 hN hnw (hR _) (by omega) hgg (by omega)
          (by have := hR (bitReverseVal Le x.val); omega) ?_
        have htr : targetResidueAtMul g_k N w (bitReverseVal Le x.val) k (R (bitReverseVal Le x.val)) < N :=
          Nat.mod_lt _ hN
        omega
    _ = (∑ x : Fin (2 ^ Le), Complex.normSq (c (bitReverseVal Le x.val)))
          * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
          * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm) := by
        rw [sum_normSq_bitReverse]

/-- **★★★ The TOTAL IDEAL summed bad mass over the exponent superposition** `≤ (∑ₑ‖c e‖²)·(2·mulNumWin/2^cm)`. -/
theorem ehWindowInPlaceReducedAtMul_onePass_twoCoset_pre_qft_ideal_badMass_R
    (wEmax wMmax bits g_k N Le cm : Nat) (w : Nat → Nat) (k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : Le ≤ expTopIdxVMul wEmax wMmax bits Le) :
    (∑ x : Fin (2 ^ Le),
        ∑ y' ∈ (twoCosetDataBadYAtMul wEmax wMmax bits N cm).image
            (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le).symm),
        Complex.normSq
          (permState (cosetBandSwapVMul wEmax wMmax bits Le)
              (cosetBandStateTwoIdealSuperRAtMul wEmax wMmax bits Le N cm g_k w k R c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0))
      ≤ (∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e)) * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm) := by
  classical
  have hstep : ∀ (x : Fin (2 ^ Le)) (y' : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le / 2 ^ Le)),
      Complex.normSq
          (permState (cosetBandSwapVMul wEmax wMmax bits Le)
              (cosetBandStateTwoIdealSuperRAtMul wEmax wMmax bits Le N cm g_k w k R c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0)
        = Complex.normSq (c (bitReverseVal Le x.val))
          * Complex.normSq (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0
              (targetResidueAtMul g_k N w (bitReverseVal Le x.val) k (R (bitReverseVal Le x.val)))
              (bitReverseVal Le x.val) (fun v => v)
              (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0) := by
    intro x y'
    rw [idealMarginal_collapse_R_TwoAtMul wEmax wMmax bits g_k N Le cm w k R c hle x y', Complex.normSq_mul]
  calc (∑ x : Fin (2 ^ Le),
        ∑ y' ∈ (twoCosetDataBadYAtMul wEmax wMmax bits N cm).image
            (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le).symm), Complex.normSq _)
      = ∑ x : Fin (2 ^ Le),
          Complex.normSq (c (bitReverseVal Le x.val))
            * (∑ y' ∈ (twoCosetDataBadYAtMul wEmax wMmax bits N cm).image
                  (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le).symm),
                Complex.normSq (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0
                  (targetResidueAtMul g_k N w (bitReverseVal Le x.val) k (R (bitReverseVal Le x.val)))
                  (bitReverseVal Le x.val) (fun v => v)
                  (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le) y') 0)) :=
        Finset.sum_congr rfl (fun x _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y' _ => hstep x y'))
    _ ≤ ∑ x : Fin (2 ^ Le),
          Complex.normSq (c (bitReverseVal Le x.val)) * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
        rw [sum_cast_twoCosetDataBadYAtMul wEmax wMmax bits Le N cm
          (fun D => Complex.normSq (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0
            (targetResidueAtMul g_k N w (bitReverseVal Le x.val) k (R (bitReverseVal Le x.val)))
            (bitReverseVal Le x.val) (fun v => v) D 0))]
        refine idealDataBandTwoAtMul_twoCosetDataBadYAtMul_mass_le_R wEmax wMmax bits g_k N Le cm
          (bitReverseVal Le x.val) (R (bitReverseVal Le x.val)) w k
          hN hnw (by omega) ?_
        have htr : targetResidueAtMul g_k N w (bitReverseVal Le x.val) k (R (bitReverseVal Le x.val)) < N :=
          Nat.mod_lt _ hN
        omega
    _ = (∑ x : Fin (2 ^ Le), Complex.normSq (c (bitReverseVal Le x.val)))
          * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
          * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm) := by
        rw [sum_normSq_bitReverse]

/-- **★★★ Deliverable C KEY BAR — the ONE-PASS two-coset `pmDist` bound on the ACTUAL bits-wide gate.**
    `pmDist (uc_eval (Gate.toUCom … ehWindowInPlaceReducedAtMul …) · cosetBandStateTwoExpSuperRAtMul) ideal ≤
    sqrt(4·((∑ₑ‖c e‖²)·(2·mulNumWin/2^cm)))`.  NO `hbits`. -/
theorem ehWindowInPlaceReducedAtMul_onePass_twoCoset_pmDist_le_R
    (wEmax wMmax bits g_k g_kinv N Le cm : Nat) (w : Nat → Nat) (k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) (hwEM : 0 < wEmax + wMmax)
    (hb1 : 1 ≤ bits) (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hR : ∀ e, R e < N)
    (hgg : g_k * g_kinv % N = 1) (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : Le ≤ expTopIdxVMul wEmax wMmax bits Le) :
    pmDist
        (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
            (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
          * cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm R c)
        (cosetBandStateTwoIdealSuperRAtMul wEmax wMmax bits Le N cm g_k w k R c)
      ≤ Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
          * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))) := by
  have hd := pmDist_le_of_dataRelabel_masses (pow_dvd_pow 2 hle)
    (permState (cosetBandSwapVMul wEmax wMmax bits Le)
      (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
          (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k))
        * cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm R c))
    (permState (cosetBandSwapVMul wEmax wMmax bits Le)
      (cosetBandStateTwoIdealSuperRAtMul wEmax wMmax bits Le N cm g_k w k R c))
    ((twoCosetDataBadYAtMul wEmax wMmax bits N cm).image
      (Fin.cast (cosetBand_quot_eqVMul wEmax wMmax bits Le).symm))
    (ehWindowInPlaceReducedAtMul_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R wEmax wMmax bits g_k g_kinv N
      Le cm w k R c hwMmax hwk hkfit hwEM hb1 hN hnw hR (by omega) hgg hle)
    ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e)) * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))
    (ehWindowInPlaceReducedAtMul_onePass_twoCoset_pre_qft_phys_badMass_R wEmax wMmax bits g_k g_kinv N Le
      cm w k R c hwMmax hwk hkfit hwEM hb1 hN hnw hR hgg hbudget hle)
    (ehWindowInPlaceReducedAtMul_onePass_twoCoset_pre_qft_ideal_badMass_R wEmax wMmax bits g_k N Le cm w k
      R c hN hnw hbudget hle)
  rwa [pmDist_permState_invariant] at hd

/-! ### Verification. -/

-- Prerequisites.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_clearing_residue_modY

-- Deliverable A.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.cosetBandStateTwoAtMul_apply_embed2
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.cosetBandStateTwoAtMul_apply_offEmbed2
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.bandEmbed2AtMul_injective
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo

-- Deliverable B.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.twoCoset_good_output_preimageAtMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.twoCoset_good_output_preimage_forcedAtMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_onePass_twoCoset_offBad_univ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.cosetBandStateTwoAtMul_jointWrapBad2_mass_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.cosetBandStateTwoAtMul_normalized
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_onePass_twoCoset_total_mass_eq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_onePass_twoCoset_phys_badMass_univ

-- Deliverable C.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.f_to_vec_footprint_kronVMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.cosetBandStateTwoAtMul_eq_kron
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo_kron
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.uc_eval_cosetBandStateTwoExpSuperRAtMul_eq_kronSum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.cosetBandStateTwoIdealSuperRAtMul_eq_kronSum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.bandEmbed2AtMul_val
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.permState_swap_kronSum_marginalVMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.dataBandTwoAtMul_offBad_R
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.dataEnc2AtMul_injective
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.physDataBandTwoAtMul_twoCosetDataBadYAtMul_mass_le_R
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.idealDataBandTwoAtMul_twoCosetDataBadYAtMul_mass_le_R
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.physMarginal_collapse_R_TwoAtMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.idealMarginal_collapse_R_TwoAtMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_onePass_twoCoset_pre_qft_phys_badMass_R
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_onePass_twoCoset_pre_qft_ideal_badMass_R
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_onePass_twoCoset_pmDist_le_R

end FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
