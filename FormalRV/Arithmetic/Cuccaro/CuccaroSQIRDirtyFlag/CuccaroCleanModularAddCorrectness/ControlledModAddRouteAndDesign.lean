import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroCleanModularAddCorrectness.CleanIdentityAndTotalTheorem

/-!
# Design and stage lemmas for the controlled SQIR-style modular add-constant gate

This module records the design of the controlled modular add-constant gate: controlling every gate
of the clean adder is blocked because the `Gate` IR has no controlled `CCX`, so the chosen
construction masks the constants with the control in five stages (conditional add of `c`, comparison
against `N`, conditional subtraction, masked cleanup comparison, `CX controlIdx flagPos`). It proves
the stage lemmas: `sqir_controlledAddConstPow2_target_decode`, the reductions of
`sqir_controlledCompareConst` for a true or false control
(`sqir_controlledCompareConst_at_control_true_eq_unmasked_fun`,
`sqir_controlledCompareConst_at_control_false_on_input_F_eq_id_fun`), the `c = 0` bundle
`sqir_style_controlledModAddConst_gate_zero_clean`, and
`sqir_style_compareConst_candidate_on_input_F_x_lt_N_eq_id_fun`.
-/

namespace FormalRV.Arithmetic
open FormalRV.Framework
open FormalRV.Framework.Gate

/-! ## Route for controlled modular addition

The modular multiplier iterates over the bits of the multiplicand, so it
needs a controlled modular add-constant.  Controlling every gate of the
clean modular adder, as SQIR's `bygatectrl` does, maps `X` to `CX` and
`CX` to `CCX`, but each `CCX` inside `cuccaro_MAJ` would need a 4-input
gate, which the `Gate` IR (`I`, `X`, `CX`, `CCX`, `seq`) does not have,
or an extra ancilla.  The construction here masks the constants with the
control bit instead.  Masking only the first stage is not enough: at
`control = false` the unconditional cleanup `compareConst(c) ; X(1)`
computes `decide(c ≤ x)` and leaves a spurious flag. -/

/-! ## Controlled SQIR modular add-constant: construction

**Controlled construction** (5 stages):
  1. `sqir_conditionalAddConstGate(bits, q_start, c, controlIdx)` — adds
     `c` to target iff `controlIdx`.
  2. `sqir_style_compareConst_candidate(bits, q_start, N, flagPos)` —
     unconditional: flag XOR `decide(N ≤ target)`.
  3. `sqir_conditionalSubConstGate(bits, q_start, N, flagPos)` —
     conditional on flag.
  4. `sqir_controlledCompareConst(bits, q_start, c, controlIdx, flagPos)` —
     masked cleanup; control-aware.
  5. `Gate.CX controlIdx flagPos` — control-aware flag flip.

When `control = false`:
- Stage 1 is identity (masked prepare ↔ K=0, full adder on `read = 0` =
  identity at target).
- Stage 2 sets flag := decide(N ≤ x) = false (since `x < N`).
- Stage 3 is identity (flag = false).
- Stage 4 is identity (masked prepare ↔ K=0; compareConst on read=0
  gives top_carry = decide(target ≥ 2^bits) = false; no flag change).
- Stage 5 (CX with control=false) is identity.
- Net: target = x, flag = false, controlIdx preserved. ✓

When `control = true`:
- Stage 1 = `addConstGate(c)` (via `apply_true_fun`).
- Stages 2-3 = unconditional dirtyFlag's compareConst(N) and conditionalSub(N).
- Stage 4 = `compareConst(c)` (masked prepare with control=true = unmasked).
- Stage 5 (CX with control=true) = `X(flagPos)`.
- Net = `sqir_style_modAddConst_clean_candidate`'s chain: target = (x+c) % N, flag = false. ✓
-/

/-! ## Controlled add-mod-2^bits theorem (alias)

`sqir_conditionalAddConstGate_target_decode` provides this; it is
restated under the controlled-add name. -/

/-- **Controlled add-mod-2^bits target decode.** -/
theorem sqir_controlledAddConstPow2_target_decode
    (bits q_start c x controlIdx : Nat) (control : Bool)
    (hbits : 1 ≤ bits) (hc : c < 2^bits) (hx : x < 2^bits)
    (h_control_distinct : ∀ i, i < bits → controlIdx ≠ q_start + 2 * i + 2)
    (h_control_out : controlIdx < q_start ∨ q_start + 2 * bits + 1 ≤ controlIdx) :
    cuccaro_target_val bits q_start
        (Gate.applyNat (sqir_conditionalAddConstGate bits q_start c controlIdx)
          (update (cuccaro_input_F q_start false 0 x) controlIdx control))
      = (x + (if control then c else 0)) % 2^bits :=
  sqir_conditionalAddConstGate_target_decode bits q_start c x controlIdx control
    hbits hc hx h_control_distinct h_control_out

/-! ## Controlled comparator at a true control

The semantic theorems of the controlled candidate case-split on
`control`: its target decode
`sqir_style_controlledModAddConst_candidate_target_decode` and clean
bundle `sqir_style_controlledModAddConst_candidate_clean` are in
`CuccaroControlledModularAddCorrectness`.  This section reduces the
controlled comparator to the unmasked one when the control is true. -/

/-- **Helper — `ctrlCompare` reduces to `compareConst(c)` when
`state[controlIdx] = true`.**  Function-level equality. -/
theorem sqir_controlledCompareConst_at_control_true_eq_unmasked_fun
    (bits q_start c controlIdx flagPos : Nat) (g : Nat → Bool)
    (h_control_distinct : ∀ i, i < bits → controlIdx ≠ q_start + 2 * i + 2)
    (h_control_out : controlIdx < q_start ∨ q_start + 2 * bits + 1 ≤ controlIdx)
    (h_control_ne_flag : controlIdx ≠ flagPos)
    (h_control_true : g controlIdx = true) :
    Gate.applyNat (sqir_controlledCompareConst bits q_start c controlIdx flagPos) g
      = Gate.applyNat (sqir_style_compareConst_candidate bits q_start c flagPos) g := by
  show Gate.applyNat
      (seq (sqir_prepareMaskedConstRead bits q_start (2^bits - c) controlIdx)
            (seq (cuccaro_maj_chain bits q_start)
                 (seq (Gate.CX (q_start + 2 * bits) flagPos)
                      (seq (cuccaro_maj_chain_inv bits q_start)
                           (sqir_prepareMaskedConstRead bits q_start (2^bits - c) controlIdx))))) g
    = Gate.applyNat
        (seq (cuccaro_prepareConstRead bits q_start (2^bits - c))
              (seq (cuccaro_maj_chain bits q_start)
                   (seq (Gate.CX (q_start + 2 * bits) flagPos)
                        (seq (cuccaro_maj_chain_inv bits q_start)
                             (cuccaro_prepareConstRead bits q_start (2^bits - c)))))) g
  simp only [Gate.applyNat_seq]
  -- Inner-most masked prepare → unmasked (state at controlIdx = true).
  rw [sqir_prepareMaskedConstRead_eq_unmasked_fun bits q_start (2^bits - c) controlIdx g
        h_control_distinct h_control_true]
  -- Outer masked prepare → unmasked.  Need state at controlIdx after the
  -- inner stages = true.  The inner stages (prepare, maj_chain, CX, maj_chain_inv)
  -- all preserve controlIdx because it's outside workspace and ≠ flagPos.
  have h_inner_ctrl_preserved :
      Gate.applyNat (cuccaro_maj_chain_inv bits q_start)
        (Gate.applyNat (Gate.CX (q_start + 2 * bits) flagPos)
          (Gate.applyNat (cuccaro_maj_chain bits q_start)
            (Gate.applyNat (cuccaro_prepareConstRead bits q_start (2^bits - c)) g))) controlIdx
        = true := by
    rcases h_control_out with h_below | h_above
    · rw [cuccaro_maj_chain_inv_frame_below bits q_start _ controlIdx h_below]
      rw [Gate.applyNat_CX, update_neq _ _ _ _ h_control_ne_flag]
      rw [cuccaro_maj_chain_frame_below bits q_start _ controlIdx h_below]
      rw [cuccaro_prepareConstRead_at_other bits q_start (2^bits - c) controlIdx
            h_control_distinct]
      exact h_control_true
    · rw [cuccaro_maj_chain_inv_frame_above bits q_start _ controlIdx h_above]
      rw [Gate.applyNat_CX, update_neq _ _ _ _ h_control_ne_flag]
      rw [cuccaro_maj_chain_frame_above bits q_start _ controlIdx h_above]
      rw [cuccaro_prepareConstRead_at_other bits q_start (2^bits - c) controlIdx
            h_control_distinct]
      exact h_control_true
  rw [sqir_prepareMaskedConstRead_eq_unmasked_fun bits q_start (2^bits - c) controlIdx _
        h_control_distinct h_inner_ctrl_preserved]

/-! ## Total wrapper c = 0 case -/

/-- **Total wrapper at c = 0 reduces to `Gate.I`.** -/
theorem sqir_style_controlledModAddConst_gate_zero_eq
    (bits N controlIdx : Nat) :
    sqir_style_controlledModAddConst_gate bits 2 N 0 controlIdx 1 = Gate.I := by
  unfold sqir_style_controlledModAddConst_gate; simp

/-- **c = 0 bundle for the controlled
modular add-constant wrapper.** -/
theorem sqir_style_controlledModAddConst_gate_zero_clean
    (bits N x controlIdx : Nat) (control : Bool)
    (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits)
    (hx : x < N)
    (hcontrol_out : controlIdx < 2 ∨ 2 + 2 * bits + 1 ≤ controlIdx)
    (hcontrol_ne_flag : controlIdx ≠ 1) :
    Gate.WellTyped (sqir_modmult_rev_anc bits)
        (sqir_style_controlledModAddConst_gate bits 2 N 0 controlIdx 1)
    ∧ cuccaro_target_val bits 2
          (Gate.applyNat
            (sqir_style_controlledModAddConst_gate bits 2 N 0 controlIdx 1)
            (update (cuccaro_input_F 2 false 0 x) controlIdx control))
        = x
    ∧ cuccaro_read_val bits 2
          (Gate.applyNat
            (sqir_style_controlledModAddConst_gate bits 2 N 0 controlIdx 1)
            (update (cuccaro_input_F 2 false 0 x) controlIdx control))
        = 0
    ∧ Gate.applyNat
          (sqir_style_controlledModAddConst_gate bits 2 N 0 controlIdx 1)
          (update (cuccaro_input_F 2 false 0 x) controlIdx control) (2 + 2 * bits)
        = false
    ∧ Gate.applyNat
          (sqir_style_controlledModAddConst_gate bits 2 N 0 controlIdx 1)
          (update (cuccaro_input_F 2 false 0 x) controlIdx control) 1
        = false
    ∧ Gate.applyNat
          (sqir_style_controlledModAddConst_gate bits 2 N 0 controlIdx 1)
          (update (cuccaro_input_F 2 false 0 x) controlIdx control) controlIdx
        = control := by
  rw [sqir_style_controlledModAddConst_gate_zero_eq]
  have h_x_lt : x < 2 ^ bits := Nat.lt_of_lt_of_le hx hN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Gate.WellTyped (sqir_modmult_rev_anc bits) Gate.I
    show 0 < sqir_modmult_rev_anc bits
    unfold sqir_modmult_rev_anc; omega
  · -- target_val = x.
    rw [Gate.applyNat_I]
    have h_eq : cuccaro_target_val bits 2
          (update (cuccaro_input_F 2 false 0 x) controlIdx control) = x % 2 ^ bits := by
      apply cuccaro_target_val_eq_sum_when_bits_match
      intro i hi
      have h_ne : (2 + 2 * i + 1 : Nat) ≠ controlIdx := by
        rcases hcontrol_out with hl | hr
        · omega
        · omega
      rw [update_neq _ _ _ _ h_ne]
      exact cuccaro_input_F_at_b 2 i false 0 x
    rw [h_eq]
    exact Nat.mod_eq_of_lt h_x_lt
  · -- read_val = 0.
    rw [Gate.applyNat_I]
    have h_eq : cuccaro_read_val bits 2
          (update (cuccaro_input_F 2 false 0 x) controlIdx control) = 0 % 2 ^ bits := by
      apply cuccaro_read_val_eq_sum_when_bits_match
      intro i hi
      have h_ne : (2 + 2 * i + 2 : Nat) ≠ controlIdx := by
        rcases hcontrol_out with hl | hr
        · omega
        · omega
      rw [update_neq _ _ _ _ h_ne]
      rw [cuccaro_input_F_at_a 2 i false 0 x]
    rw [h_eq]
    simp
  · -- top carry at 2 + 2*bits.
    rw [Gate.applyNat_I]
    have h_ne : (2 + 2 * bits : Nat) ≠ controlIdx := by
      rcases hcontrol_out with hl | hr
      · omega
      · omega
    rw [update_neq _ _ _ _ h_ne]
    have h_eq : (2 : Nat) + 2 * bits = 2 + 2 * (bits - 1) + 2 := by omega
    rw [h_eq, cuccaro_input_F_at_a 2 (bits - 1) false 0 x]
    exact Nat.zero_testBit _
  · -- flag at 1.
    rw [Gate.applyNat_I]
    rw [update_neq _ _ _ _ hcontrol_ne_flag.symm]
    -- cuccaro_input_F at 1 = false (since 1 < q_start = 2).
    unfold cuccaro_input_F
    rw [if_pos (by omega : (1 : Nat) < 2)]
  · -- controlIdx = control.
    rw [Gate.applyNat_I]
    exact update_eq _ _ _

/-! ## Closing the controlled mod-N add chain.

Stage helpers to compose into the full controlled candidate's
semantic theorem. -/

/-- **CX with control = false is identity.** -/
theorem Gate.applyNat_CX_at_control_false_eq_id_fun
    (control target : Nat) (f : Nat → Bool) (h : f control = false) :
    Gate.applyNat (Gate.CX control target) f = f := by
  funext q
  rw [Gate.applyNat_CX, h, Bool.xor_false]
  by_cases hq : q = target
  · rw [hq, update_eq]
  · rw [update_neq _ _ _ _ hq]

/-- **CX with control = true equals X(target).** -/
theorem Gate.applyNat_CX_at_control_true_eq_X_fun
    (control target : Nat) (f : Nat → Bool) (h : f control = true) :
    Gate.applyNat (Gate.CX control target) f = Gate.applyNat (Gate.X target) f := by
  rw [Gate.applyNat_CX, Gate.applyNat_X, h]
  congr 1
  cases f target <;> rfl

/-- **Helper — maj_chain on `cuccaro_input_F` with `a = 0` has top carry = false.**
Derived from `cuccaro_compareConstForward_top_carry` with `N = 2^bits`
(reducing the prepare to identity). -/
theorem cuccaro_maj_chain_top_carry_on_input_F_zero_a
    (bits q_start x : Nat) (hbits : 1 ≤ bits) (hx : x < 2^bits) :
    Gate.applyNat (cuccaro_maj_chain bits q_start)
        (cuccaro_input_F q_start false 0 x) (q_start + 2 * bits) = false := by
  have h_pos : 0 < (2 : Nat)^bits := Nat.two_pow_pos bits
  have h := cuccaro_compareConstForward_top_carry bits q_start (2^bits) x h_pos
              (le_refl _) hx
  unfold cuccaro_compareConstForwardGate at h
  simp only [Gate.applyNat_seq] at h
  have h_K : (2 : Nat)^bits - 2^bits = 0 := by omega
  rw [h_K] at h
  rw [cuccaro_prepareConstRead_zero_eq_id_fun] at h
  simp [Nat.not_le.mpr hx] at h
  exact h

/-- **Controlled comparator at control = false is identity
on `cuccaro_input_F`-shaped input.** -/
theorem sqir_controlledCompareConst_at_control_false_on_input_F_eq_id_fun
    (bits q_start c controlIdx flagPos x : Nat)
    (hbits : 1 ≤ bits) (hx : x < 2^bits)
    (h_control_distinct : ∀ i, i < bits → controlIdx ≠ q_start + 2 * i + 2)
    (h_control_out : controlIdx < q_start ∨ q_start + 2 * bits + 1 ≤ controlIdx)
    (h_control_ne_flag : controlIdx ≠ flagPos) :
    Gate.applyNat (sqir_controlledCompareConst bits q_start c controlIdx flagPos)
        (update (cuccaro_input_F q_start false 0 x) controlIdx false)
      = update (cuccaro_input_F q_start false 0 x) controlIdx false := by
  set F := cuccaro_input_F q_start false 0 x with hF_def
  show Gate.applyNat
      (seq (sqir_prepareMaskedConstRead bits q_start (2^bits - c) controlIdx)
            (seq (cuccaro_maj_chain bits q_start)
                 (seq (Gate.CX (q_start + 2 * bits) flagPos)
                      (seq (cuccaro_maj_chain_inv bits q_start)
                           (sqir_prepareMaskedConstRead bits q_start (2^bits - c) controlIdx)))))
      (update F controlIdx false)
    = update F controlIdx false
  simp only [Gate.applyNat_seq]
  -- Stage 1: masked prepare with ctrl=false → identity.
  have h_input_ctrl : (update F controlIdx false) controlIdx = false := update_eq _ _ _
  rw [sqir_prepareMaskedConstRead_eq_id_fun bits q_start (2^bits - c) controlIdx
        (update F controlIdx false) h_control_distinct h_input_ctrl]
  -- Stage 3 (CX): need state at top = false.
  -- State entering CX = applyNat maj_chain (update F controlIdx false).
  have h_top_state : Gate.applyNat (cuccaro_maj_chain bits q_start)
        (update F controlIdx false) (q_start + 2 * bits) = false := by
    rw [cuccaro_maj_chain_commute_update_outside_workspace bits q_start controlIdx false F
          h_control_out]
    have h_ne : q_start + 2 * bits ≠ controlIdx := by
      rcases h_control_out with hl | hr
      · omega
      · omega
    rw [update_neq _ _ _ _ h_ne]
    exact cuccaro_maj_chain_top_carry_on_input_F_zero_a bits q_start x hbits hx
  -- CX is identity (xor with false → no change).
  rw [Gate.applyNat_CX_at_control_false_eq_id_fun (q_start + 2 * bits) flagPos _ h_top_state]
  -- Stage 4: maj_chain_inv ∘ maj_chain = id.
  rw [cuccaro_maj_chain_inv_after_chain_eq_id bits q_start (update F controlIdx false)]
  -- Stage 5: masked prepare with state[ctrl] = false (still true after the no-op chain).
  rw [sqir_prepareMaskedConstRead_eq_id_fun bits q_start (2^bits - c) controlIdx
        (update F controlIdx false) h_control_distinct h_input_ctrl]

/-! ## Compose controlled mod-N add chain. -/

/-- **Uncontrolled comparator identity on `cuccaro_input_F`
when `x < N`.**  Since `decide(N ≤ x) = false`, the comparator XORs false
into flagPos (no change), and workspace + outside positions are preserved. -/
theorem sqir_style_compareConst_candidate_on_input_F_x_lt_N_eq_id_fun
    (bits N x : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hx : x < N) :
    Gate.applyNat (sqir_style_compareConst_candidate bits 2 N 1)
        (cuccaro_input_F 2 false 0 x)
      = cuccaro_input_F 2 false 0 x := by
  have h_x_lt : x < 2 ^ bits := Nat.lt_of_lt_of_le hx hN
  have hflag_out : (1 : Nat) < 2 ∨ 2 + 2 * bits + 1 ≤ 1 := Or.inl (by omega)
  funext q
  by_cases hq_flag : q = 1
  · rw [hq_flag]
    rw [sqir_style_compareConst_candidate_flag_general bits 2 N x 1
          hN_pos hN h_x_lt hflag_out]
    have h_F1 : cuccaro_input_F 2 false 0 x 1 = false := by
      unfold cuccaro_input_F; rw [if_pos (by omega : (1 : Nat) < 2)]
    rw [h_F1]
    exact decide_eq_false (Nat.not_le.mpr hx)
  · by_cases hq_ws : 2 ≤ q ∧ q < 2 + 2 * bits + 1
    · exact sqir_style_compareConst_candidate_workspace_restored_at_general bits 2 N 1
        _ hflag_out q hq_ws.1 hq_ws.2
    · push_neg at hq_ws
      have h_q_outside : q < 2 ∨ 2 + 2 * bits + 1 ≤ q := by
        by_cases h : q < 2
        · left; exact h
        · push_neg at h; right; exact hq_ws h
      exact sqir_style_compareConst_candidate_frame_outside bits 2 N 1
        _ q hq_flag h_q_outside


end FormalRV.Arithmetic
