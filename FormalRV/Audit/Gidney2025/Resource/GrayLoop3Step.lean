/-
  FormalRV.Audit.Gidney2025.GrayLoop3Step
  ==============================================================================
  GAP-1 (paper-faithful lookup cost) -- FOUNDATION.

  Gidney 2025 (arXiv:2505.15917) counts every table read with the Babbush QROM cost
  `2^w - w - 1` Toffoli (main.tex:996).  The repo's mod-`p` lookup-add steps
  (`modNLookupAddStep`, `measModNLookupAddStep`) instead use the FAITHFUL per-row read
  `lookupReadAt`, which costs `2*w*2^w` Toffoli -- ~13x too expensive at the loop3/
  unloop3 merged `2*w3`-bit address.  This file builds the EFFICIENT GRAY-CODE twins
  of those two steps, using `grayLookupReadAt` (`2*(2^w-1)` Toffoli,
  `tcount_grayLookupReadAt`), and proves:

    * `tcount_measModNLookupAddStepGray = 28*(2^w - 1) + 56*bits`
    * `tcount_modNLookupAddStepGray     = 56*(2^w - 1) + 56*bits`

  and the KEYSTONE reusable bridge

    * `grayLookupReadAt_applyNat_eq_lookupReadAt` :
        on any clean-AND-ladder state addressed by `v < 2^w`, the Gray-code read and
        the faithful per-row read have the SAME `Gate.applyNat` (their `_selects` +
        `_frame` contracts are identical and together cover every position).

  The bridge is what lets the gray twins TRANSPORT the existing loop3/unloop3 value
  proofs (which use ONLY the `lookupReadAt` value contract) with no structural change:
  the two circuits are `applyNat`-equal wherever the reads are fed a clean-ladder state,
  which is exactly the loop3/unloop3 entry invariant (`ExpModNStepInv`).

  NUMERICAL GROUND TRUTH (established BEFORE this proof, per Principle 1; sources:
  Library/2505.15917/source/assets/gen/detailed_example_code.py + logical-cost-table.tex):
    Paper RSA-2048 optimum s=8, ell=21, w1=6, w3=3, w4=5, f=33, m=1280,
    |P| = ceil(n*m/(ell*w1)) = ceil(2621440/126) = 20806, E(shots)=9.2, 6.5e9 Toffoli
    per factoring (~710.7M per shot).  The per-shot 710.7M is reproduced faithfully
    ONLY with the MERGED 2*w3-bit loop3/unloop3 address that detailed_example_code.py:193
    actually uses (`Q_l = (Q_l1 << w3b) | Q_l0`), Babbush-costed 2^(2*w3) - 2*w3 - 1.
    (The tally-table "address w3" row, main.tex:1059, is a notational simplification;
    address=w3 gives only 5.12e9, which is wrong.)

  Design (Principle 4): we do NOT mutate the SHARED `modNLookupAddStep` /
  `measModNLookupAddStep` (they thread through vanilla Shor, CainXu, GE2021); we build
  gray TWINS and bridge value-equality.  No sorry / native_decide / new axiom.
  Counts reuse `EGate.tcount` / `Gate.tcount`.  ASCII-only comments.
-/
import FormalRV.Shor.MeasuredWindowedModN
import FormalRV.Arithmetic.UnaryLookup.UnaryLookupGrayCode
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.GrayLoop3Step

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredWindowedModN

/-============================================================================
  PART 1 -- THE KEYSTONE BRIDGE.

  `grayLookupReadAt` and `lookupReadAt` compute the SAME function on any state whose
  AND-ladder is clean and whose address register holds a valid `v < 2^w`.  Both have
  the identical packaged contract (`grayLookupReadAt_selects` / `lookupReadAt_selects`):
  a WORD conjunct (`pos j`, `j < W`, gets `xor (f (pos j)) ((T v).testBit j)`) and a
  FRAME conjunct (every other position is unchanged).  Word + frame positions partition
  all of `Nat`, so the two reads agree everywhere.
============================================================================-/

/-- **KEYSTONE.**  On a clean-AND-ladder state addressed by `v`, the Gray-code read
    equals the faithful per-row read (same `Gate.applyNat`).  Reusable: this is the
    ONLY fact needed to transport any `lookupReadAt`-contract value proof to `grayLookupReadAt`. -/
theorem grayLookupReadAt_applyNat_eq_lookupReadAt
    (w W : Nat) (T : Nat → Nat) (pos : Nat → Nat) (f : Nat → Bool) (v : Nat)
    (hw : 0 < w) (hv : v < 2 ^ w)
    (hctrl : f ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w → f (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w → f (ulookup_and_idx i) = false)
    (hpos_high : ∀ j, j < W → 2 * w < pos j)
    (hpos_inj : ∀ j k, j < W → k < W → pos j = pos k → j = k) :
    Gate.applyNat (grayLookupReadAt w pos W T) f
      = Gate.applyNat (lookupReadAt w pos W T) f := by
  obtain ⟨hgv, hgf⟩ :=
    grayLookupReadAt_selects w W T pos f v hw hv hctrl haddr hand hpos_high hpos_inj
  obtain ⟨hlv, hlf⟩ :=
    lookupReadAt_selects w W T pos f v hw hv hctrl haddr hand hpos_high hpos_inj
  funext p
  by_cases hp : ∃ j, j < W ∧ p = pos j
  · obtain ⟨j, hj, rfl⟩ := hp
    rw [hgv j hj, hlv j hj]
  · simp only [not_exists, not_and] at hp
    rw [hgf p (fun j hj => hp j hj), hlf p (fun j hj => hp j hj)]

/-============================================================================
  PART 2 -- THE GRAY TWIN STEPS (efficient reads, identical elsewhere).
============================================================================-/

/-- **The MEASURED mod-`N` lookup-add step with the EFFICIENT Gray-code read.**  Byte-
    identical to `measModNLookupAddStep` except the two LOAD reads `lookupReadAt` are
    `grayLookupReadAt` (both mz-clears and the adder / mod-N reduce / register-compare
    are unchanged). -/
def measModNLookupAddStepGray (w bits N : Nat) (T : Nat → Nat) (q_start flagPos : Nat) : EGate :=
  EGate.seq (EGate.base (grayLookupReadAt w (addendIdx q_start) bits T))
    (EGate.seq (EGate.base (cuccaro_n_bit_adder_full bits q_start))
      (EGate.seq (mzList ((List.range bits).map (addendIdx q_start)))
        (EGate.seq (EGate.base (modNReduceFlag bits q_start N flagPos))
          (EGate.seq (EGate.base (grayLookupReadAt w (addendIdx q_start) bits T))
            (EGate.seq (EGate.base (regCompareXor bits q_start flagPos))
              (mzList ((List.range bits).map (addendIdx q_start))))))))

/-- **The REVERSIBLE (unitary) mod-`N` lookup-add step with the EFFICIENT Gray read.**
    Byte-identical to `modNLookupAddStep` except all four `lookupReadAt` are
    `grayLookupReadAt`. -/
def modNLookupAddStepGray (w bits N : Nat) (T : Nat → Nat) (q_start flagPos : Nat) : Gate :=
  Gate.seq (grayLookupReadAt w (addendIdx q_start) bits T)
    (Gate.seq (cuccaro_n_bit_adder_full bits q_start)
      (Gate.seq (grayLookupReadAt w (addendIdx q_start) bits T)
        (Gate.seq (modNReduceFlag bits q_start N flagPos)
          (Gate.seq (grayLookupReadAt w (addendIdx q_start) bits T)
            (Gate.seq (regCompareXor bits q_start flagPos)
              (grayLookupReadAt w (addendIdx q_start) bits T))))))

/-============================================================================
  PART 3 -- THE EFFICIENT T-COUNTS.
============================================================================-/

/-- **Gray measured step T-count `28*(2^w - 1) + 56*bits`** -- two Gray reads
    (`2*14*(2^w-1)`) + adder (`14*bits`) + mod-N reduce (`28*bits`) + register-compare
    (`14*bits`); the two uncompute reads are `mz`-clears (Toffoli-free).  vs the faithful
    measured step's `28*w*2^w + 56*bits` (`tcount_measModNLookupAddStep`). -/
theorem tcount_measModNLookupAddStepGray (w bits N : Nat) (T : Nat → Nat) (q_start flagPos : Nat) :
    EGate.tcount (measModNLookupAddStepGray w bits N T q_start flagPos)
      = 28 * (2 ^ w - 1) + 56 * bits := by
  unfold measModNLookupAddStepGray
  simp only [EGate.tcount, tcount_mzList, tcount_grayLookupReadAt, tcount_cuccaro_n_bit_adder_full,
      tcount_modNReduceFlag, tcount_regCompareXor]
  ring

/-- Toffoli count of the Gray measured step: `4*(2^w - 1) + 8*bits`. -/
theorem toffoli_measModNLookupAddStepGray (w bits N : Nat) (T : Nat → Nat) (q_start flagPos : Nat) :
    EGate.toffoli (measModNLookupAddStepGray w bits N T q_start flagPos)
      = 4 * (2 ^ w - 1) + 8 * bits := by
  unfold EGate.toffoli
  rw [tcount_measModNLookupAddStepGray,
      show 28 * (2 ^ w - 1) + 56 * bits = (4 * (2 ^ w - 1) + 8 * bits) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **Gray reversible step T-count `56*(2^w - 1) + 56*bits`** -- four Gray reads
    (`4*14*(2^w-1)`) + adder + reduce + register-compare.  vs the faithful reversible
    step's `56*w*2^w + 56*bits` (`tcount_modNLookupAddStep`). -/
theorem tcount_modNLookupAddStepGray (w bits N : Nat) (T : Nat → Nat) (q_start flagPos : Nat) :
    Gate.tcount (modNLookupAddStepGray w bits N T q_start flagPos)
      = 56 * (2 ^ w - 1) + 56 * bits := by
  unfold modNLookupAddStepGray
  simp only [Gate.tcount, tcount_grayLookupReadAt, tcount_cuccaro_n_bit_adder_full,
      tcount_modNReduceFlag, tcount_regCompareXor]
  ring

/-- Toffoli count of the Gray reversible step: `8*(2^w - 1) + 8*bits`. -/
theorem toffoli_modNLookupAddStepGray (w bits N : Nat) (T : Nat → Nat) (q_start flagPos : Nat) :
    Gate.tcount (modNLookupAddStepGray w bits N T q_start flagPos) / 7
      = 8 * (2 ^ w - 1) + 8 * bits := by
  rw [tcount_modNLookupAddStepGray,
      show 56 * (2 ^ w - 1) + 56 * bits = (8 * (2 ^ w - 1) + 8 * bits) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

end FormalRV.Audit.Gidney2025.GrayLoop3Step

/-! ## Verification gate -- axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.GrayLoop3Step.grayLookupReadAt_applyNat_eq_lookupReadAt
#verify_clean FormalRV.Audit.Gidney2025.GrayLoop3Step.tcount_measModNLookupAddStepGray
#verify_clean FormalRV.Audit.Gidney2025.GrayLoop3Step.toffoli_measModNLookupAddStepGray
#verify_clean FormalRV.Audit.Gidney2025.GrayLoop3Step.tcount_modNLookupAddStepGray
#verify_clean FormalRV.Audit.Gidney2025.GrayLoop3Step.toffoli_modNLookupAddStepGray
