import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness
import FormalRV.Arithmetic.ModularAdder.Gidney.ControlledPipeline

/-!
# Correctness of the Gidney-based modular adder

This module states the semantic correctness of the Gidney-based modular adder `(x + c) mod N` from the
proofs in `Gidney.ForwardFaithfulness`, `Gidney.ControlledPipeline` and
`Gidney.PowerOfTwoCase`. `modAddConst_correct` shows that `modAddConstGate bits N c` on the clean input
`adder_input_F (bits + 1) 0 x` is `WellTyped` on `adder_n_qubits (bits + 1) + 1` qubits, decodes the
target register to `(x + c) mod N`, and restores the read register, the carry register and the comparison
flag to zero. The controlled gate's theorem is `controlledModAddConstGate_correct` in
`Gidney.ControlledPipeline`: `controlledModAddConstGate` writes `(x + c) mod N` to the target when the
control bit is set and leaves `x` otherwise, with all workspace and the control bit restored.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate

/-- **Gidney modular adder — correctness (the headline).** For `1 ≤ bits`,
`0 < N ≤ 2^bits`, `x < N`, and `0 < c < N`, the gate `modAddConstGate bits N c`
applied to the clean input `adder_input_F (bits+1) 0 x` (data `x` in the target
register, read register 0, carries 0, flag 0):
  1. is `WellTyped` on `adder_n_qubits (bits+1) + 1` qubits;
  2. decodes the target register to `(x + c) mod N`;
  3. restores the read register to 0;
  4. restores the carry register to 0;
  5. restores the comparison flag to 0. -/
theorem modAddConst_correct
    (bits N c x : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hx : x < N) (hc_pos : 0 < c) (hc : c < N) :
    Gate.WellTyped (adder_n_qubits (bits + 1) + 1) (modAddConstGate bits N c)
    ∧ gidney_target_val bits
        (Gate.applyNat (modAddConstGate bits N c) (adder_input_F (bits + 1) 0 x))
      = (x + c) % N
    ∧ (∀ i, i < bits + 1 →
        Gate.applyNat (modAddConstGate bits N c) (adder_input_F (bits + 1) 0 x)
          (read_idx i) = false)
    ∧ (∀ i, i < bits + 1 →
        Gate.applyNat (modAddConstGate bits N c) (adder_input_F (bits + 1) 0 x)
          (carry_idx i) = false)
    ∧ Gate.applyNat (modAddConstGate bits N c) (adder_input_F (bits + 1) 0 x)
        (adder_n_qubits (bits + 1)) = false := by
  have h_state := modAddConstGate_state_eq bits N c x hbits hN_pos hN hx hc_pos hc
  have h_xcN_lt_N : (x + c) % N < N := Nat.mod_lt _ hN_pos
  have h_xcN_lt_2bits : (x + c) % N < 2^bits := by omega
  have h_xcN_mod_2bits : (x + c) % N % 2^bits = (x + c) % N :=
    Nat.mod_eq_of_lt h_xcN_lt_2bits
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- WellTyped: composition
    unfold modAddConstGate
    have h_flag_succ : adder_n_qubits (bits + 1) ≤ adder_n_qubits (bits + 1) := le_refl _
    have h_dirty_wt :
        Gate.WellTyped (adder_n_qubits (bits + 1) + 1)
          (modAddConstGate_dirtyFlag bits N c (adder_n_qubits (bits + 1))) := by
      have := (modAddConstGate_dirtyFlag_workspace bits N c x (adder_n_qubits (bits + 1))
                hbits hN_pos hN hx hc h_flag_succ).1
      exact this
    have h_unc_wt :
        Gate.WellTyped (adder_n_qubits (bits + 1) + 1)
          (flagUncomputeGate bits c (adder_n_qubits (bits + 1))) :=
      flagUncomputeGate_wellTyped bits c (adder_n_qubits (bits + 1)) hbits hc_pos
        (by omega) h_flag_succ
    exact ⟨h_dirty_wt, h_unc_wt⟩
  · -- target decode
    rw [h_state]
    rw [← h_xcN_mod_2bits]
    apply gidney_target_val_eq_sum_when_bits_match bits ((x + c) % N)
    intro i hi
    unfold adder_input_F
    rw [show (target_idx i) % 3 = 1 from by unfold target_idx; omega,
        show (target_idx i) / 3 = i from by unfold target_idx; omega]
    simp only [show decide (i < bits + 1) = true from decide_eq_true (by omega),
               Bool.true_and]
    rw [h_xcN_mod_2bits]
  · -- read restored
    intro i hi
    rw [h_state]
    unfold adder_input_F
    rw [show (read_idx i) % 3 = 0 from by unfold read_idx; omega,
        show (read_idx i) / 3 = i from by unfold read_idx; omega]
    simp [Nat.zero_testBit]
  · -- carries cleared
    intro i hi
    rw [h_state]
    unfold adder_input_F
    rw [show (carry_idx i) % 3 = 2 from by unfold carry_idx; omega]
    rfl
  · -- flag restored to false
    rw [h_state]
    apply adder_input_F_at_high
    unfold adder_n_qubits; omega

end FormalRV.Arithmetic
