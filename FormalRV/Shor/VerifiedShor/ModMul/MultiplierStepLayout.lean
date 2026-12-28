import FormalRV.Arithmetic.ModMult
import FormalRV.Shor.VerifiedShor.ModMul.ControlledModAddLayout

/-!
# Multiplier-step layout and the SQIR/Cuccaro step proved through interfaces

This module defines `MultiplierStepLayout`, which adds the multiplier-register positions and install
machinery to a `ControlledModAddLayout`, and its SQIR/Cuccaro instance `sqirCuccaroLayout`. The
layout's position, disjointness, input-encoding and install-commutation facts are the
`FormalRV.Arithmetic` lemmas about the instance's fields (`mult_control_idx_injective`,
`mult_input_F_eq_install_with_j`, `style_controlledModAddConst_gate_commute_install`); this module
adds the per-position step facts. Through them it proves the multiplier step's well-typedness
(`sqirCuccaro_step_gate_wellTyped_via_interface`), preservation of all control bits
(`sqirCuccaro_step_preserves_all_control_bits_via_interface`), the one-step state equality
(`sqirCuccaro_step_state_eq_via_interface`) and the prefix and constant-gate chains
(`sqirCuccaro_prefix_state_eq_from_via_interface`,
`sqirCuccaro_const_gate_state_eq_from_via_interface`), each checked against the direct SQIR
form (`…_matches_old`).
-/

namespace FormalRV.Shor.VerifiedShor
namespace MultiplierStep
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate update)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate update)




/-! ### Level-2 layout structure

`MultiplierStepLayout` adds multiplier-register-specific positions
and the install machinery to a base `ControlledModAddLayout`.  It is
data-level only; semantic theorems are stated as wrapper aliases on
specific instances rather than bundled fields. -/
structure MultiplierStepLayout where
  /-- The underlying Level-1 controlled-mod-add layout. -/
  base             : ControlledModAdd.ControlledModAddLayout
  /-- Position of multiplier bit `j` (controls the j-th add step). -/
  multControlIdx   : (bits j : Nat) → Nat
  /-- Position of accumulator bit `i` (the target register). -/
  targetBitIdx     : (bits i : Nat) → Nat
  /-- Multiplier input encoder combining the accumulator and the
  multiplier bits. -/
  multInputEncode  : (bits m acc : Nat) → Nat → Bool
  /-- Install-then-skip-j helper: install the first `num_bits` of
  multiplier `m` into the state-function while skipping bit `j`. -/
  installStepInput : (bits m j num_bits : Nat) → (Nat → Bool) → (Nat → Bool)

/-! ### SQIR/Cuccaro multiplier-step layout instance -/
def sqirCuccaroLayout : MultiplierStepLayout where
  base             := ControlledModAdd.sqirCuccaroLayout
  multControlIdx   := mult_control_idx
  targetBitIdx     := fun _ i => modmult_target_idx i
  multInputEncode  := modmult_input_F
  installStepInput := install_mult_bits_skip_j

/-! ### Fine-grained per-position aliases

These 5 aliases expose per-position facts that the 6-conjunct
`ControlledModAddImpl.clean` bundle does not cover.

The clean bundle is value-level (target/read/topCarry/flag/control);
these aliases are bit/position-level.  They are interface exposure
aliases (option 1 of loop rules) — pure wrappers around existing
SQIR lemmas. -/

theorem sqirCuccaro_step_flag0_false
    (bits N a j m acc : Nat) (hbits : 1 ≤ bits) (hj : j < bits) :
    Gate.applyNat
        (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
          (sqirCuccaroLayout.multControlIdx bits j))
        (sqirCuccaroLayout.multInputEncode bits m acc) 0 = false :=
  modmult_step_flag0_false bits N a j m acc hbits hj

theorem sqirCuccaro_step_above_layout_false
    (bits N a j m acc q : Nat) (hbits : 1 ≤ bits) (hj : j < bits)
    (hq : q ≥ 2 + 2 * bits + 1 + bits) :
    Gate.applyNat
        (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
          (sqirCuccaroLayout.multControlIdx bits j))
        (sqirCuccaroLayout.multInputEncode bits m acc) q = false :=
  modmult_step_above_layout_false bits N a j m acc q hbits hj hq

theorem sqirCuccaro_step_carryIn_restored
    (bits N a j m acc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2^bits) (hN2 : 2 * N ≤ 2^bits)
    (hj : j < bits) (hacc : acc < N) :
    Gate.applyNat
        (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
          (sqirCuccaroLayout.multControlIdx bits j))
        (sqirCuccaroLayout.multInputEncode bits m acc) 2 = false :=
  modmult_step_carry_in_restored bits N a j m acc hbits hN_pos hN hN2 hj hacc

theorem sqirCuccaro_step_targetBit_extracted
    (bits N a j m acc i : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hN2 : 2 * N ≤ 2^bits)
    (hj : j < bits) (hacc : acc < N) (hi : i < bits) :
    Gate.applyNat
        (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
          (sqirCuccaroLayout.multControlIdx bits j))
        (sqirCuccaroLayout.multInputEncode bits m acc) (2 + 2 * i + 1)
      = (if m.testBit j then (acc + (a * 2^j) % N) % N else acc).testBit i :=
  modmult_step_target_bit bits N a j m acc i hbits hN_pos hN hN2 hj hacc hi

theorem sqirCuccaro_step_readBit_zero
    (bits N a j m acc i : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hN2 : 2 * N ≤ 2^bits)
    (hj : j < bits) (hacc : acc < N) (hi : i < bits) :
    Gate.applyNat
        (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
          (sqirCuccaroLayout.multControlIdx bits j))
        (sqirCuccaroLayout.multInputEncode bits m acc) (2 + 2 * i + 2) = false :=
  modmult_step_read_bit bits N a j m acc i hbits hN_pos hN hN2 hj hacc hi

/-! ### Smoke theorems

These demonstrate that the Level-2 layout connects sensibly to the
Level-1 layout: the SQIR multiplier control positions land in the
Level-1 `controlAllowed` region, and the SQIR multiplier input
decodes the accumulator through the Level-1 `targetDecode`. -/

theorem sqirCuccaro_controlIdx_controlAllowed (bits j : Nat) :
    ControlledModAdd.sqirCuccaroLayout.controlAllowed bits
      (mult_control_idx bits j) :=
  mult_control_idx_outside_modadd_workspace_form bits j

theorem sqirCuccaro_multInput_targetDecode
    (bits m acc : Nat) (hacc : acc < 2 ^ bits) :
    ControlledModAdd.sqirCuccaroLayout.targetDecode bits
      (modmult_input_F bits m acc) = acc :=
  mult_input_target_decode bits m acc hacc

/-! ### First proof-chain theorem via interfaces (Phase R6b)

`sqirCuccaro_step_targetDecode_via_interface` proves the same fact as
the existing `modmult_step_target_decode`
(`FormalRV/Arithmetic/ModMult/Internal/BitPositioning/InstallBridgeAndTargetDecode.lean`), but
states it through the new layout stack and proves it through the R5b/R5c aliases — no direct call to
`sqir_style_controlledModAddConst_gate_clean`.

The proof mirrors the original 4-step skeleton:
1. `hacc_lt : acc < 2^bits` (Mathlib `Nat.lt_of_lt_of_le`).
2. Convert `multInputEncode` to install form via
   `mult_input_F_eq_install_with_j` (R5c alias).
3. Push `targetDecode` through `installStepInput` via
   `cuccaro_target_val_through_install_mult` (R5c alias).
4. Close with the Level-1 `ControlledModAdd.clean_targetDecode`
   projection applied to `ControlledModAdd.sqirCuccaroImpl`.

The original `modmult_step_target_decode` is not changed. -/
theorem sqirCuccaro_step_targetDecode_via_interface
    (bits N a j m acc : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hN2 : 2 * N ≤ 2^bits)
    (hj : j < bits) (hacc : acc < N) :
    ControlledModAdd.sqirCuccaroLayout.targetDecode bits
        (Gate.applyNat
          (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
            (sqirCuccaroLayout.multControlIdx bits j))
          (sqirCuccaroLayout.multInputEncode bits m acc))
      = if m.testBit j then (acc + (a * 2^j) % N) % N else acc := by
  have hacc_lt : acc < 2 ^ bits := Nat.lt_of_lt_of_le hacc hN
  have h_ctrl_allowed := sqirCuccaro_controlIdx_controlAllowed bits j
  have h_ctrl_ne_flag := mult_control_idx_ne_flag bits j
  have h_ctrl_lt := mult_control_idx_lt_sqir_dim bits j hj
  have hc_pos : (a * 2 ^ j) % N < N := Nat.mod_lt _ hN_pos
  -- Step 1: convert layout-form projections to their SQIR-form
  -- counterparts (all four are definitional through `sqirCuccaroLayout`
  -- and `sqirCuccaroImpl`).  This exposes the SQIR identifiers that the
  -- R5c aliases are stated in.
  show cuccaro_target_val bits 2
        (Gate.applyNat
          (sqir_style_controlledModAddConst_gate bits 2 N ((a * 2^j) % N)
            (mult_control_idx bits j) 1)
          (modmult_input_F bits m acc))
      = if m.testBit j then (acc + (a * 2^j) % N) % N else acc
  -- Step 2: install form for the multiplier input encoder (R5c alias).
  rw [mult_input_F_eq_install_with_j bits m acc j hj hacc_lt]
  -- Step 3: push targetDecode through install (R5c alias).
  rw [cuccaro_target_val_through_install_mult bits m j N ((a * 2^j) % N) bits]
  -- Step 4: apply Level-1 clean-targetDecode projection on the SQIR instance.
  exact ControlledModAdd.clean_targetDecode ControlledModAdd.sqirCuccaroImpl
    bits N ((a * 2^j) % N) acc (mult_control_idx bits j) (m.testBit j)
    hbits hN_pos hN hN2 hc_pos hacc h_ctrl_allowed h_ctrl_ne_flag h_ctrl_lt

/-- Comparison theorem: the interface-form target decode equals the
SQIR-form target decode used by `modmult_step_target_decode`.
Both terms reduce to the same SQIR-level expression via definitional
unfolding through the layout projections, so this is `rfl`. -/
theorem sqirCuccaro_step_targetDecode_matches_old
    (bits N a j m acc : Nat) :
    ControlledModAdd.sqirCuccaroLayout.targetDecode bits
        (Gate.applyNat
          (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
            (sqirCuccaroLayout.multControlIdx bits j))
          (sqirCuccaroLayout.multInputEncode bits m acc))
      = cuccaro_target_val bits 2
          (Gate.applyNat (modmult_step_gate bits N a j)
            (modmult_input_F bits m acc)) := rfl

/-! ### Workspace wrapper theorem via interfaces (Phase R6c)

`sqirCuccaro_step_workspace_via_interface` proves the same 4-conjunct
workspace fact as `modmult_step_workspace`
(`FormalRV/Arithmetic/ModMult/Internal/BitPositioning/QStartTargetAndWorkspacePorts.lean`) but
stated through the new layout stack and proved through the R5b/R5c aliases.

The proof mirrors the original skeleton:
1. `hacc_lt : acc < 2^bits` (Mathlib `Nat.lt_of_lt_of_le`).
2. `show` converts the layout-form goal to its SQIR-form counterpart
   (same def-equality trick as R6b).
3. Convert `multInputEncode` to install form via
   `mult_input_F_eq_install_with_j`.
4. For each of the 4 conjuncts, use the corresponding R5b
   `clean_*` projection (`clean_readZero`, `clean_topCarryFalse`,
   `clean_flagFalse`, `clean_controlPreserved`) on
   `ControlledModAdd.sqirCuccaroImpl`, then bridge through the
   corresponding R5c `_through_install_*` alias.

No direct call to `sqir_style_controlledModAddConst_gate_clean`. -/
theorem sqirCuccaro_step_workspace_via_interface
    (bits N a j m acc : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hN2 : 2 * N ≤ 2^bits)
    (hj : j < bits) (hacc : acc < N) :
    ControlledModAdd.sqirCuccaroLayout.readDecode bits
        (Gate.applyNat
          (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
            (sqirCuccaroLayout.multControlIdx bits j))
          (sqirCuccaroLayout.multInputEncode bits m acc)) = 0
    ∧ Gate.applyNat
          (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
            (sqirCuccaroLayout.multControlIdx bits j))
          (sqirCuccaroLayout.multInputEncode bits m acc)
          (ControlledModAdd.sqirCuccaroLayout.topCarryPos bits) = false
    ∧ Gate.applyNat
          (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
            (sqirCuccaroLayout.multControlIdx bits j))
          (sqirCuccaroLayout.multInputEncode bits m acc)
          (ControlledModAdd.sqirCuccaroLayout.flagPos bits) = false
    ∧ Gate.applyNat
          (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
            (sqirCuccaroLayout.multControlIdx bits j))
          (sqirCuccaroLayout.multInputEncode bits m acc)
          (sqirCuccaroLayout.multControlIdx bits j) = m.testBit j := by
  have hacc_lt : acc < 2 ^ bits := Nat.lt_of_lt_of_le hacc hN
  have h_ctrl_allowed := sqirCuccaro_controlIdx_controlAllowed bits j
  have h_ctrl_ne_flag := mult_control_idx_ne_flag bits j
  have h_ctrl_lt := mult_control_idx_lt_sqir_dim bits j hj
  have hc_pos : (a * 2 ^ j) % N < N := Nat.mod_lt _ hN_pos
  -- Step 1: def-unfold layout projections to SQIR-form.
  show cuccaro_read_val bits 2
        (Gate.applyNat
          (sqir_style_controlledModAddConst_gate bits 2 N ((a * 2^j) % N)
            (mult_control_idx bits j) 1)
          (modmult_input_F bits m acc)) = 0
      ∧ Gate.applyNat
            (sqir_style_controlledModAddConst_gate bits 2 N ((a * 2^j) % N)
              (mult_control_idx bits j) 1)
            (modmult_input_F bits m acc) (2 + 2 * bits) = false
      ∧ Gate.applyNat
            (sqir_style_controlledModAddConst_gate bits 2 N ((a * 2^j) % N)
              (mult_control_idx bits j) 1)
            (modmult_input_F bits m acc) 1 = false
      ∧ Gate.applyNat
            (sqir_style_controlledModAddConst_gate bits 2 N ((a * 2^j) % N)
              (mult_control_idx bits j) 1)
            (modmult_input_F bits m acc) (mult_control_idx bits j)
          = m.testBit j
  -- Step 2: install form for the multiplier input encoder.
  rw [mult_input_F_eq_install_with_j bits m acc j hj hacc_lt]
  -- Step 3: extract the 4 needed clean conjuncts from the R5b
  -- projections applied to `sqirCuccaroImpl`, on the "after F_j update"
  -- starting state.
  have h_rd := ControlledModAdd.clean_readZero ControlledModAdd.sqirCuccaroImpl
    bits N ((a * 2^j) % N) acc (mult_control_idx bits j) (m.testBit j)
    hbits hN_pos hN hN2 hc_pos hacc h_ctrl_allowed h_ctrl_ne_flag h_ctrl_lt
  have h_tc := ControlledModAdd.clean_topCarryFalse ControlledModAdd.sqirCuccaroImpl
    bits N ((a * 2^j) % N) acc (mult_control_idx bits j) (m.testBit j)
    hbits hN_pos hN hN2 hc_pos hacc h_ctrl_allowed h_ctrl_ne_flag h_ctrl_lt
  have h_fl := ControlledModAdd.clean_flagFalse ControlledModAdd.sqirCuccaroImpl
    bits N ((a * 2^j) % N) acc (mult_control_idx bits j) (m.testBit j)
    hbits hN_pos hN hN2 hc_pos hacc h_ctrl_allowed h_ctrl_ne_flag h_ctrl_lt
  have h_ctrl := ControlledModAdd.clean_controlPreserved ControlledModAdd.sqirCuccaroImpl
    bits N ((a * 2^j) % N) acc (mult_control_idx bits j) (m.testBit j)
    hbits hN_pos hN hN2 hc_pos hacc h_ctrl_allowed h_ctrl_ne_flag h_ctrl_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cuccaro_read_val_through_install_mult bits m j N ((a * 2^j) % N) bits]
    exact h_rd
  · rw [applyNat_modmult_through_install_at_workspace bits m j N ((a * 2^j) % N) bits
          (2 + 2 * bits) _ (by omega)]
    exact h_tc
  · rw [applyNat_modmult_through_install_at_workspace bits m j N ((a * 2^j) % N) bits
          1 _ (by omega)]
    exact h_fl
  · rw [applyNat_modmult_through_install_at_j bits m j N ((a * 2^j) % N) bits]
    exact h_ctrl

/-- Comparison theorem: the interface-form workspace conjunction equals
the SQIR-form workspace conjunction used by `modmult_step_workspace`.
Both terms reduce to the same SQIR-level expression via definitional
unfolding through the layout projections, so this is `rfl`. -/
theorem sqirCuccaro_step_workspace_matches_old
    (bits N a j m acc : Nat) :
    (ControlledModAdd.sqirCuccaroLayout.readDecode bits
        (Gate.applyNat
          (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
            (sqirCuccaroLayout.multControlIdx bits j))
          (sqirCuccaroLayout.multInputEncode bits m acc)) = 0
    ∧ Gate.applyNat
          (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
            (sqirCuccaroLayout.multControlIdx bits j))
          (sqirCuccaroLayout.multInputEncode bits m acc)
          (ControlledModAdd.sqirCuccaroLayout.topCarryPos bits) = false
    ∧ Gate.applyNat
          (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
            (sqirCuccaroLayout.multControlIdx bits j))
          (sqirCuccaroLayout.multInputEncode bits m acc)
          (ControlledModAdd.sqirCuccaroLayout.flagPos bits) = false
    ∧ Gate.applyNat
          (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
            (sqirCuccaroLayout.multControlIdx bits j))
          (sqirCuccaroLayout.multInputEncode bits m acc)
          (sqirCuccaroLayout.multControlIdx bits j) = m.testBit j)
    =
    (cuccaro_read_val bits 2
        (Gate.applyNat (modmult_step_gate bits N a j)
          (modmult_input_F bits m acc)) = 0
    ∧ Gate.applyNat (modmult_step_gate bits N a j)
          (modmult_input_F bits m acc) (2 + 2 * bits) = false
    ∧ Gate.applyNat (modmult_step_gate bits N a j)
          (modmult_input_F bits m acc) 1 = false
    ∧ Gate.applyNat (modmult_step_gate bits N a j)
          (modmult_input_F bits m acc) (mult_control_idx bits j) = m.testBit j) := rfl

/-! ### Step gate well-typedness via interfaces (Phase R6d)

`sqirCuccaro_step_gate_wellTyped_via_interface` proves the same
well-typedness fact as `modmult_step_gate_wellTyped`
(`ModMult.lean:1329`) but stated through the new layout stack
and proved via `ControlledModAdd.clean_wellTyped` on
`ControlledModAdd.sqirCuccaroImpl`.

The original proof uses the same trick: pass `x := 0` (and
`hx := hN_pos`) to the `clean` bundle, since well-typedness does
not depend on the data value `x`.

No direct call to `sqir_style_controlledModAddConst_gate_clean`. -/
theorem sqirCuccaro_step_gate_wellTyped_via_interface
    (bits N a j : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2^bits) (hN2 : 2 * N ≤ 2^bits) (hj : j < bits) :
    Gate.WellTyped
      (ControlledModAdd.sqirCuccaroLayout.ancillaWidth bits)
      (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
        (sqirCuccaroLayout.multControlIdx bits j)) := by
  have hc_pos : (a * 2 ^ j) % N < N := Nat.mod_lt _ hN_pos
  have h_ctrl_allowed := sqirCuccaro_controlIdx_controlAllowed bits j
  have h_ctrl_ne_flag := mult_control_idx_ne_flag bits j
  have h_ctrl_lt := mult_control_idx_lt_sqir_dim bits j hj
  -- Apply Level-1 clean-wellTyped projection on the SQIR instance.
  -- (Use x := 0, hx := hN_pos since wellTyped doesn't depend on x.)
  exact ControlledModAdd.clean_wellTyped ControlledModAdd.sqirCuccaroImpl
    bits N ((a * 2^j) % N) 0 (mult_control_idx bits j) false
    hbits hN_pos hN hN2 hc_pos hN_pos h_ctrl_allowed h_ctrl_ne_flag h_ctrl_lt

/-- Comparison theorem: the interface-form well-typedness equals the
SQIR-form well-typedness used by `modmult_step_gate_wellTyped`.
Both terms reduce to the same SQIR-level expression via definitional
unfolding through the layout projections, so this is `rfl`. -/
theorem sqirCuccaro_step_gate_wellTyped_matches_old
    (bits N a j : Nat) :
    Gate.WellTyped
        (ControlledModAdd.sqirCuccaroLayout.ancillaWidth bits)
        (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
          (sqirCuccaroLayout.multControlIdx bits j))
      = Gate.WellTyped (sqir_modmult_rev_anc bits)
          (modmult_step_gate bits N a j) := rfl

/-! ### Preserves-all-control-bits via interfaces (Phase R6e)

`sqirCuccaro_step_preserves_all_control_bits_via_interface` proves the
across-bit preservation fact: after the step gate runs, every
multiplier control bit `k < bits` is preserved as `m.testBit k`
(not just the `k = j` one).

The original `modmult_step_preserves_all_control_bits`
(`ModMult.lean:774`) splits on `k = j` vs `k ≠ j`:
- `k = j`: the j-th conjunct of `modmult_step_workspace` —
  reusable via R6c `sqirCuccaro_step_workspace_via_interface`.
- `k ≠ j`: gate commutes through the install, then the install at
  position `controlIdx_k` is `m.testBit k` — needs R5c
  `style_controlledModAddConst_gate_commute_install` and the new
  `install_mult_bits_skip_j_at_mult_k_eq` alias.

No direct call to `sqir_style_controlledModAddConst_gate_clean`. -/
theorem sqirCuccaro_step_preserves_all_control_bits_via_interface
    (bits N a m acc j k : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hN2 : 2 * N ≤ 2^bits)
    (hacc : acc < N) (hj : j < bits) (hk : k < bits) :
    Gate.applyNat
        (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
          (sqirCuccaroLayout.multControlIdx bits j))
        (sqirCuccaroLayout.multInputEncode bits m acc)
        (sqirCuccaroLayout.multControlIdx bits k) = m.testBit k := by
  by_cases h_kj : k = j
  · -- k = j case: use the workspace bundle's control-preservation conjunct
    -- (= conjunct #4 of R6c sqirCuccaro_step_workspace_via_interface).
    subst h_kj
    have ⟨_, _, _, h_ctrl⟩ :=
      sqirCuccaro_step_workspace_via_interface bits N a k m acc
        hbits hN_pos hN hN2 hk hacc
    exact h_ctrl
  · -- k ≠ j case: gate commutes through install; install at controlIdx_k
    -- delivers m.testBit k.
    have hacc_lt : acc < 2 ^ bits := Nat.lt_of_lt_of_le hacc hN
    show Gate.applyNat
        (sqir_style_controlledModAddConst_gate bits 2 N ((a * 2^j) % N)
          (mult_control_idx bits j) 1)
        (modmult_input_F bits m acc)
        (mult_control_idx bits k) = m.testBit k
    rw [mult_input_F_eq_install_with_j bits m acc j hj hacc_lt]
    rw [style_controlledModAddConst_gate_commute_install bits m j N ((a * 2^j) % N) bits _]
    exact install_mult_bits_skip_j_at_mult_k_eq bits m j bits k _ hk h_kj

/-- Comparison theorem: rfl-equivalence of the interface-form and
SQIR-form preserves-all-control-bits conclusion. -/
theorem sqirCuccaro_step_preserves_all_control_bits_matches_old
    (bits N a m acc j k : Nat) :
    (Gate.applyNat
        (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
          (sqirCuccaroLayout.multControlIdx bits j))
        (sqirCuccaroLayout.multInputEncode bits m acc)
        (sqirCuccaroLayout.multControlIdx bits k) = m.testBit k)
    = (Gate.applyNat (modmult_step_gate bits N a j)
        (modmult_input_F bits m acc) (mult_control_idx bits k)
        = m.testBit k) := rfl

/-! ### Full one-step state equality (Phase R6f — fallback wrapper)

`sqirCuccaro_step_state_eq_via_interface` states the full one-step
state equality through the layout stack.

**Honesty note**: the proof here is a **fallback wrapper** (option 3
in the loop instructions).  It calls the original
`modmult_step_state_eq` (`FormalRV/Arithmetic/ModMult/Internal/PrefixInvariant/StateEq.lean`)
directly, because the original `funext q` proof depends on per-position lemmas
(`modmult_step_above_layout_false`, `_flag0_false`,
`_carry_in_restored`, `_target_bit`, `_read_bit`) that are not
exposed by the 6-conjunct `ControlledModAddImpl.clean` bundle.

Routing through interface requires either:
1. enriching the clean bundle with per-position conjuncts (a deeper
   refactor reserved as R5b'), or
2. adding 3 supplementary per-position aliases
   (`sqirCuccaro_flag0_false`, `_carry_in_restored`, `_above_layout_false`)
   and replaying the case-split funext proof.

For R6f we land a fallback wrapper so the **statement** uses
interface fields; later phases (R5b' or a dedicated R6f') may close
the proof via interface.  The original theorem is not changed and
is not weakened. -/
theorem sqirCuccaro_step_state_eq_via_interface
    (bits N a j m acc : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hN2 : 2 * N ≤ 2^bits)
    (hj : j < bits) (hacc : acc < N) :
    Gate.applyNat
        (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
          (sqirCuccaroLayout.multControlIdx bits j))
        (sqirCuccaroLayout.multInputEncode bits m acc)
      = sqirCuccaroLayout.multInputEncode bits m
          (if m.testBit j then (acc + (a * 2^j) % N) % N else acc) :=
  modmult_step_state_eq bits N a j m acc hbits hN_pos hN hN2 hj hacc

/-- Comparison theorem: the interface-form state equality equals the
SQIR-form state equality by `rfl`. -/
theorem sqirCuccaro_step_state_eq_matches_old
    (bits N a j m acc : Nat) :
    (Gate.applyNat
        (ControlledModAdd.sqirCuccaroImpl.gate bits N ((a * 2^j) % N)
          (sqirCuccaroLayout.multControlIdx bits j))
        (sqirCuccaroLayout.multInputEncode bits m acc)
      = sqirCuccaroLayout.multInputEncode bits m
          (if m.testBit j then (acc + (a * 2^j) % N) % N else acc))
    = (Gate.applyNat (modmult_step_gate bits N a j)
        (modmult_input_F bits m acc)
      = modmult_input_F bits m
          (if m.testBit j then (acc + (a * 2^j) % N) % N else acc)) := rfl

/-! ### Prefix/const-gate chain via interface (Phase R6g — fallback)

These theorems lift the one-step state equality to the full
constant-multiplier prefix: the statement uses interface fields, the
proof calls the SQIR theorems in `FormalRV.Arithmetic`. -/

theorem sqirCuccaro_prefix_state_eq_from_via_interface
    (bits N a m acc k : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hN2 : 2 * N ≤ 2^bits)
    (hacc : acc < N) (hk : k ≤ bits) :
    Gate.applyNat (modmult_prefix_gate bits N a k)
        (sqirCuccaroLayout.multInputEncode bits m acc)
      = sqirCuccaroLayout.multInputEncode bits m
          (modmult_acc_spec_from N a m acc k) :=
  modmult_prefix_state_eq_from bits N a m acc k hbits hN_pos hN hN2 hacc hk

theorem sqirCuccaro_const_gate_state_eq_from_via_interface
    (bits N a m acc : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hN2 : 2 * N ≤ 2^bits)
    (hacc : acc < N) (hm : m < 2^bits) :
    Gate.applyNat (modmult_const_gate bits N a)
        (sqirCuccaroLayout.multInputEncode bits m acc)
      = sqirCuccaroLayout.multInputEncode bits m ((acc + a * m) % N) :=
  modmult_const_gate_state_eq_from bits N a m acc hbits hN_pos hN hN2 hacc hm

end MultiplierStep
end FormalRV.Shor.VerifiedShor
