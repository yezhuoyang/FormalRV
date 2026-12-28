import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.WellTypedBackbone

/-!
# Tight well-typedness bound `3 * bits` for the patched Gidney adder

This module proves that the patched adder `gidney_adder_full_faithful_no_measurement_patched w` is
`Gate.WellTyped D` whenever `2 ≤ w` and `3 * w ≤ D` (`patched_wt_at`), two wires tighter than the
`adder_n_qubits w = 3 * w + 2` of `WellTypedBackbone`. The proofs repeat that module's, with the bound taken
as a hypothesis: per-step bounds (`first_wt_at`, `interior_wt_at`, `last_wt_at` and their reverse forms),
cascade bounds (`propagation_wt_at`, `propagation_rev_wt_at`, `cascade_wt_at`), and `forward_full_wt_at`
and `full_rev_patched_wt_at`. The bound is sharp, since the width-3 adder touches wire 8, and control
examples show `WellTyped 9` at `w = 3`, which the `adder_n_qubits 3 = 11` bound does not give. The tight
bound is what `gLoop2Step` in `Gidney2025.prog` needs: its width-`n` adder has a flag at `3*n+1`, and
`applyNat_commute_update_above_dim` moves that flag past the adder only when `dim ≤ 3*n+1`.

The spans (largest wire touched plus one) of the pieces, as measured by `#eval` over the `Gate` tree:
the full patched adder `3*w`; the first step and its patched reverse 5; interior step `i` and its
reverse `3*i + 5`; last step `i` and its reverse `3*i + 3`; `gidney_final_cx_cascade k` `3*k - 1`;
`gidney_adder_forward_with_propagation k` `3*k + 2` (both 0 at `k = 0`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Arithmetic

open FormalRV.Framework

/-! ## §1 The six per-step bounds -/

theorem first_wt_at (D : Nat) (h : 5 ≤ D) :
    Gate.WellTyped D gidney_adder_bit_step_faithful_first := by
  unfold gidney_adder_bit_step_faithful_first
  simp only [Gate.WellTyped]
  unfold carry_idx target_idx read_idx
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals omega

theorem interior_wt_at (D i : Nat) (hi : 0 < i) (h : 3 * i + 5 ≤ D) :
    Gate.WellTyped D (gidney_adder_bit_step_faithful_interior i) := by
  unfold gidney_adder_bit_step_faithful_interior
  simp only [Gate.WellTyped]
  unfold carry_idx target_idx read_idx
  refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals omega

theorem last_wt_at (D i : Nat) (hi : 0 < i) (h : 3 * i + 3 ≤ D) :
    Gate.WellTyped D (gidney_adder_bit_step_faithful_last i) := by
  unfold gidney_adder_bit_step_faithful_last
  simp only [Gate.WellTyped]
  unfold carry_idx target_idx read_idx
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals omega

theorem first_rev_wt_at (D : Nat) (h : 5 ≤ D) :
    Gate.WellTyped D gidney_adder_bit_step_faithful_first_reverse_patched := by
  unfold gidney_adder_bit_step_faithful_first_reverse_patched
         gidney_adder_bit_step_faithful_first_reverse
  simp only [Gate.WellTyped]
  unfold carry_idx target_idx read_idx
  refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals omega

theorem interior_rev_wt_at (D i : Nat) (hi : 0 < i) (h : 3 * i + 5 ≤ D) :
    Gate.WellTyped D (gidney_adder_bit_step_faithful_interior_reverse_patched i) := by
  unfold gidney_adder_bit_step_faithful_interior_reverse_patched
         gidney_adder_bit_step_faithful_interior_reverse
  simp only [Gate.WellTyped]
  unfold carry_idx target_idx read_idx
  refine ⟨⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals omega

theorem last_rev_wt_at (D i : Nat) (hi : 0 < i) (h : 3 * i + 3 ≤ D) :
    Gate.WellTyped D (gidney_adder_bit_step_faithful_last_reverse_patched i) := by
  unfold gidney_adder_bit_step_faithful_last_reverse_patched
         gidney_adder_bit_step_faithful_last_reverse
  simp only [Gate.WellTyped]
  unfold carry_idx target_idx read_idx
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals omega

/-! ## §2 The three cascades -/

theorem propagation_wt_at (D : Nat) : ∀ k, 0 < D → 3 * k + 2 ≤ D →
    Gate.WellTyped D (gidney_adder_forward_with_propagation k) := by
  intro k
  induction k with
  | zero => intro hD _; exact hD
  | succ k' ih =>
      intro hD hk
      match k' with
      | 0 => exact first_wt_at D (by omega)
      | k'' + 1 =>
          show Gate.WellTyped D (Gate.seq _ _)
          exact ⟨ih hD (by omega), interior_wt_at D (k'' + 1) (by omega) (by omega)⟩

theorem propagation_rev_wt_at (D : Nat) : ∀ k, 0 < D → 3 * k + 2 ≤ D →
    Gate.WellTyped D (gidney_adder_forward_with_propagation_reverse_patched k) := by
  intro k
  induction k with
  | zero => intro hD _; exact hD
  | succ k' ih =>
      intro hD hk
      match k' with
      | 0 => exact first_rev_wt_at D (by omega)
      | k'' + 1 =>
          show Gate.WellTyped D (Gate.seq _ _)
          exact ⟨interior_rev_wt_at D (k'' + 1) (by omega) (by omega), ih hD (by omega)⟩

theorem cascade_wt_at (D : Nat) : ∀ k, 0 < D → 3 * k ≤ D →
    Gate.WellTyped D (gidney_final_cx_cascade k) := by
  intro k
  induction k with
  | zero => intro hD _; exact hD
  | succ k' ih =>
      intro hD hk
      show Gate.WellTyped D (Gate.seq _ _)
      refine ⟨ih hD (by omega), ?_⟩
      show Gate.WellTyped D (Gate.CX (read_idx k') (target_idx k'))
      unfold read_idx target_idx
      simp only [Gate.WellTyped]
      refine ⟨?_, ?_, ?_⟩
      all_goals omega

/-! ## §3 The adder, at `3 * bits` -/

theorem forward_full_wt_at (D w : Nat) (hw : 2 ≤ w) (h : 3 * w ≤ D) :
    Gate.WellTyped D (gidney_adder_forward_faithful_full w) := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 2 := ⟨w - 2, by omega⟩
  show Gate.WellTyped D (Gate.seq _ _)
  exact ⟨propagation_wt_at D (n + 1) (by omega) (by omega),
    last_wt_at D (n + 1) (by omega) (by omega)⟩

theorem full_rev_patched_wt_at (D w : Nat) (hw : 2 ≤ w) (h : 3 * w ≤ D) :
    Gate.WellTyped D (gidney_adder_forward_faithful_full_reverse_patched w) := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 2 := ⟨w - 2, by omega⟩
  show Gate.WellTyped D (Gate.seq _ _)
  exact ⟨last_rev_wt_at D (n + 1) (by omega) (by omega),
    propagation_rev_wt_at D (n + 1) (by omega) (by omega)⟩

/-- **The point.**  Two wires tighter than
`gidney_adder_full_faithful_no_measurement_patched_wellTyped`, and sharp -- the width-`w` adder's
span is `3*w`, so no smaller bound is true. -/
theorem patched_wt_at (D w : Nat) (hw : 2 ≤ w) (h : 3 * w ≤ D) :
    Gate.WellTyped D (gidney_adder_full_faithful_no_measurement_patched w) := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 2 := ⟨w - 2, by omega⟩
  show Gate.WellTyped D (Gate.seq (Gate.seq _ _) _)
  exact ⟨⟨forward_full_wt_at D (n + 2) (by omega) h,
      cascade_wt_at D (n + 2) (by omega) (by omega)⟩,
    full_rev_patched_wt_at D (n + 2) (by omega) h⟩

/-! ## §V Anti-vacuity — the bound is sharp, so the hypothesis is not slack

If `3 * w ≤ D` could be weakened the whole file would be pointless.  It cannot: the width-3 adder
touches wire `8`, so `WellTyped 8` is false while `WellTyped 9` holds.  The control below is the
contrapositive shape — a `WellTyped` at `3*w` that the shipped lemma cannot give, since
`adder_n_qubits 3 = 11 > 9`. -/

section AntiVacuity

/-- Control.  At `w = 3` this file gives `WellTyped 9`; `WellTypedBackbone` gives only
`WellTyped 11`, and `Gate.WellTyped.mono` runs the wrong way to recover it. -/
example : Gate.WellTyped 9 (gidney_adder_full_faithful_no_measurement_patched 3) :=
  patched_wt_at 9 3 (by omega) (by omega)

/-- Control.  And `9 < adder_n_qubits 3`, so the shipped bound genuinely does not imply it. -/
example : 9 < adder_n_qubits 3 := by unfold adder_n_qubits; omega

end AntiVacuity

end FormalRV.Arithmetic
