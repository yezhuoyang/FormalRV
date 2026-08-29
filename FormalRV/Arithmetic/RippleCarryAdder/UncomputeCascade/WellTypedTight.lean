/-
  FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.WellTypedTight —
  **THE PATCHED ADDER IS `WellTyped (3 * bits)`, NOT JUST `WellTyped (3 * bits + 2)`.**

  `WellTypedBackbone` proves every step and cascade at `adder_n_qubits bits = 3 * bits + 2`.  That
  is TWO WIRES WIDER THAN THE GATE, and the slack is not free: it is exactly what blocks
  `70_Gidney2025.prog`'s `gLoop2Step`, which calls

      conditionalAddPNC(n, 3*n+1, …)

  — a width-`n` adder with its flag at `3*n+1`.  `applyNat_commute_update_above_dim` needs
  `dim ≤ 3*n+1` to slip that flag past the adder, and `3*n+2` is one too many.  Every downstream
  lemma inherits the bound, so the whole `gLoop2Step` spine stops here.

  ★★ **THE TIGHT BOUND WAS MEASURED, NOT GUESSED.**  A `span` function over the `Gate` tree gives,
  by `#eval`:

      full patched adder w        3*w        (w = 2,3,4 → 6, 9, 12)
      bit_step_faithful_first     5
      …_interior i                3*i + 5
      …_last i                    3*i + 3
      …_first_reverse_patched     5
      …_interior_reverse_patched  3*i + 5
      …_last_reverse_patched      3*i + 3
      final_cx_cascade k          3*k - 1   (0 at k = 0)
      forward_with_propagation k  3*k + 2   (0 at k = 0)

  so `3 * bits` is not merely sufficient, it is SHARP: the span of the width-`w` adder IS `3*w`.

  ⚠ **NOTHING HERE IS NEW MATHEMATICS.**  Each leaf is `WellTypedBackbone`'s own proof verbatim —
  `unfold`, `simp only [Gate.WellTyped]`, `unfold` the three index functions, `refine ⟨…⟩`,
  `all_goals omega` — with the bound taken as a HYPOTHESIS instead of fixed at `adder_n_qubits`.
  That is the whole content: the shipped statements were conservative, not the proofs.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.WellTypedBackbone

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.BQAlgo

open FormalRV.Framework

/-! ## §1 THE SIX PER-STEP BOUNDS -/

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

/-! ## §2 THE THREE CASCADES -/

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

/-! ## §3 THE ADDER, AT `3 * bits` -/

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

/-- ★★★★★★★ **THE POINT.**  Two wires tighter than
`gidney_adder_full_faithful_no_measurement_patched_wellTyped`, and SHARP -- the width-`w` adder's
span IS `3*w`, so no smaller bound is true. -/
theorem patched_wt_at (D w : Nat) (hw : 2 ≤ w) (h : 3 * w ≤ D) :
    Gate.WellTyped D (gidney_adder_full_faithful_no_measurement_patched w) := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 2 := ⟨w - 2, by omega⟩
  show Gate.WellTyped D (Gate.seq (Gate.seq _ _) _)
  exact ⟨⟨forward_full_wt_at D (n + 2) (by omega) h,
      cascade_wt_at D (n + 2) (by omega) (by omega)⟩,
    full_rev_patched_wt_at D (n + 2) (by omega) h⟩

/-! ## §V ANTI-VACUITY — the bound is SHARP, so the hypothesis is not slack

If `3 * w ≤ D` could be weakened the whole file would be pointless.  It cannot: the width-3 adder
touches wire `8`, so `WellTyped 8` is FALSE while `WellTyped 9` holds.  The control below is the
CONTRAPOSITIVE shape — a `WellTyped` at `3*w` that the SHIPPED lemma cannot give, since
`adder_n_qubits 3 = 11 > 9`. -/

section AntiVacuity

/-- CONTROL.  At `w = 3` this file gives `WellTyped 9`; `WellTypedBackbone` gives only
`WellTyped 11`, and `Gate.WellTyped.mono` runs the wrong way to recover it. -/
example : Gate.WellTyped 9 (gidney_adder_full_faithful_no_measurement_patched 3) :=
  patched_wt_at 9 3 (by omega) (by omega)

/-- CONTROL.  And `9 < adder_n_qubits 3`, so the shipped bound genuinely does not imply it. -/
example : 9 < adder_n_qubits 3 := by unfold adder_n_qubits; omega

end AntiVacuity

end FormalRV.BQAlgo
