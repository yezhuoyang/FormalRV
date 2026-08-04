/-
  FormalRV.Arithmetic.ControlledModAdd.Cuccaro.WellTyped
  ──────────────────────────────────────────────────────
  THE TYPING LEAF for the SQIR/Cuccaro controlled modular adder.

  **Why this file exists** (REFACTOR_PLAN_SPEC_DRIVEN.md §B2.4, the "two
  acceptance criteria that are NOT free today"):

  > `Cost.lean` "imports no semantic correctness" is violated as-is — Cuccaro's
  > current cost path projects `WellTyped` out of the *correctness* bundle.
  > Fix first: extract `WellTyped`/sizing into its own leaf that both
  > `Cost.lean` and `Functional.lean` import, so cost depends on typing, not on
  > correctness.

  Today `FormalRV.Arithmetic.ModularAdder.Cuccaro.Resource` obtains the qubit
  budget as
      `(sqir_style_controlledModAddConst_gate_clean … ).1`
  i.e. it projects the first conjunct out of the SIX-conjunct *semantic*
  correctness bundle, and therefore imports
  `Cuccaro/CuccaroSQIRDirtyFlag/CuccaroControlledModularAddCorrectness.lean`.
  That is the dependency this file removes.

  **What is proved here is NOT new mathematics.**  It is the `Gate.WellTyped`
  conjunct of

      FormalRV.BQAlgo.sqir_style_controlledModAddConst_candidate_clean
        (Cuccaro/CuccaroSQIRDirtyFlag/CuccaroControlledModularAddCorrectness.lean:888)

  re-derived from that proof's OWN leaf inputs, which all live in definition-
  level modules:

    * `sqir_conditionalAddConstGate_wellTyped`     (Cuccaro/CuccaroSQIRCondAdd.lean:205)
    * `sqir_conditionalSubConstGate_wellTyped`     (Cuccaro/CuccaroSQIRCondAdd.lean:218)
    * `sqir_prepareMaskedConstRead_wellTyped`      (Cuccaro/CuccaroSQIRCondAdd.lean:156)
    * `sqir_style_compareConst_candidate_wellTyped`(Cuccaro/CuccaroSQIRStyle.lean:269)
    * `cuccaro_maj_chain_wellTyped`                (Cuccaro/CuccaroFull.lean:76)
    * `cuccaro_maj_chain_inv_wellTyped`            (Cuccaro/CuccaroSQIRStyle.lean:81)

  **Finding worth recording:** the typing certificate needs strictly FEWER
  hypotheses than the correctness bundle it used to be projected from.  It does
  not need `1 ≤ bits`, `0 < N`, `N ≤ 2^bits`, `2N ≤ 2^bits`, `c < N`, or
  `x < N`.  Six of the ten side conditions were being carried purely because
  typing and semantics were bundled.

  Imports: the gate DEFINITIONS module only.  In particular it does NOT import
  `CuccaroControlledModularAddCorrectness`, `CuccaroCleanModularAddCorrectness`,
  or `ModularAdder.Cuccaro.Correctness`.
-/
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroModularAddDefinitions

namespace FormalRV.Arithmetic.ControlledModAdd.Cuccaro

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo

/-- **The declared width is positive.**  `sqir_modmult_rev_anc bits = 3*bits + 11`. -/
theorem sqir_modmult_rev_anc_pos (bits : Nat) : 0 < sqir_modmult_rev_anc bits := by
  unfold sqir_modmult_rev_anc; omega

/-- **The workspace cassette fits in the declared width.** -/
theorem sqir_workspace_le (bits : Nat) :
    2 + 2 * bits + 1 ≤ sqir_modmult_rev_anc bits := by
  unfold sqir_modmult_rev_anc; omega

/-- **The flag wire (position 1) is inside the declared width.** -/
theorem sqir_flag_lt (bits : Nat) : (1 : Nat) < sqir_modmult_rev_anc bits := by
  unfold sqir_modmult_rev_anc; omega

/-- **The top-carry wire is inside the declared width.** -/
theorem sqir_topCarry_lt (bits : Nat) :
    2 + 2 * bits < sqir_modmult_rev_anc bits := by
  unfold sqir_modmult_rev_anc; omega

/-- **TYPING CERTIFICATE (candidate, `c ≠ 0` branch).**  `Gate.WellTyped` of
the controlled modular-add candidate at the SQIR layout
(`q_start = 2`, `flagPos = 1`, `dim = sqir_modmult_rev_anc bits`).

Derived from the six leaf well-typedness lemmas listed in the module header —
no semantic input, no sizing hypotheses on `N`/`c`/`x`. -/
theorem controlledModAddConst_candidate_wellTyped
    (bits N c controlIdx : Nat)
    (hcontrol_out : controlIdx < 2 ∨ 2 + 2 * bits + 1 ≤ controlIdx)
    (hcontrol_ne_flag : controlIdx ≠ 1)
    (h_control_workspace_lt : controlIdx < sqir_modmult_rev_anc bits) :
    Gate.WellTyped (sqir_modmult_rev_anc bits)
      (sqir_style_controlledModAddConst_candidate bits 2 N c controlIdx 1) := by
  show Gate.WellTyped (sqir_modmult_rev_anc bits)
      (seq (sqir_conditionalAddConstGate bits 2 c controlIdx)
            (seq (sqir_style_compareConst_candidate bits 2 N 1)
                 (seq (sqir_conditionalSubConstGate bits 2 N 1)
                      (seq (sqir_controlledCompareConst bits 2 c controlIdx 1)
                           (Gate.CX controlIdx 1)))))
  have h_control_distinct : ∀ i, i < bits → controlIdx ≠ 2 + 2 * i + 2 := by
    intros i _ heq
    rcases hcontrol_out with hl | hr
    · omega
    · omega
  have h_flag_distinct : ∀ i, i < bits → (1 : Nat) ≠ 2 + 2 * i + 2 :=
    fun i _ => by omega
  have h_workspace : (2 + 2 * bits + 1 : Nat) ≤ sqir_modmult_rev_anc bits :=
    sqir_workspace_le bits
  have h_flag_lt : (1 : Nat) < sqir_modmult_rev_anc bits := sqir_flag_lt bits
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sqir_conditionalAddConstGate_wellTyped bits 2 c controlIdx
      (sqir_modmult_rev_anc bits) h_workspace h_control_workspace_lt h_control_distinct
  · apply sqir_style_compareConst_candidate_wellTyped bits 2 N 1
      (sqir_modmult_rev_anc bits) h_workspace h_flag_lt
    omega
  · exact sqir_conditionalSubConstGate_wellTyped bits 2 N 1
      (sqir_modmult_rev_anc bits) h_workspace h_flag_lt h_flag_distinct
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact sqir_prepareMaskedConstRead_wellTyped bits 2 (2 ^ bits - c) controlIdx
        (sqir_modmult_rev_anc bits) h_workspace h_control_workspace_lt h_control_distinct
    · exact cuccaro_maj_chain_wellTyped bits 2 (sqir_modmult_rev_anc bits) h_workspace
    · exact ⟨by unfold sqir_modmult_rev_anc; omega, h_flag_lt, by omega⟩
    · exact cuccaro_maj_chain_inv_wellTyped bits 2 (sqir_modmult_rev_anc bits) h_workspace
    · exact sqir_prepareMaskedConstRead_wellTyped bits 2 (2 ^ bits - c) controlIdx
        (sqir_modmult_rev_anc bits) h_workspace h_control_workspace_lt h_control_distinct
  · exact ⟨h_control_workspace_lt, h_flag_lt, hcontrol_ne_flag⟩

/-- **THE TYPING CERTIFICATE.**  `Gate.WellTyped` of the total controlled
modular add-constant gate (including the `c = 0` identity dispatch) at the SQIR
layout.

Replaces `FormalRV.BQAlgo.cuccaroControlledModAddConst_wellTyped`
(`ModularAdder/Cuccaro/Resource.lean:44`) as the source of the qubit budget,
WITHOUT importing any correctness module — and with six fewer hypotheses. -/
theorem controlledModAddConst_wellTyped
    (bits N c controlIdx : Nat)
    (hcontrol_out : controlIdx < 2 ∨ 2 + 2 * bits + 1 ≤ controlIdx)
    (hcontrol_ne_flag : controlIdx ≠ 1)
    (h_control_workspace_lt : controlIdx < sqir_modmult_rev_anc bits) :
    Gate.WellTyped (sqir_modmult_rev_anc bits)
      (sqir_style_controlledModAddConst_gate bits 2 N c controlIdx 1) := by
  unfold sqir_style_controlledModAddConst_gate
  by_cases hc0 : c = 0
  · rw [if_pos hc0]
    show 0 < sqir_modmult_rev_anc bits
    exact sqir_modmult_rev_anc_pos bits
  · rw [if_neg hc0]
    exact controlledModAddConst_candidate_wellTyped bits N c controlIdx
      hcontrol_out hcontrol_ne_flag h_control_workspace_lt

end FormalRV.Arithmetic.ControlledModAdd.Cuccaro
