import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.WellTypedTight
import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness.ConditionalAddStateEq
import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness.DirtyFlagWorkspaceAndUncompute

/-!
# State equation of the conditional constant add at the tight flag bound

This module proves the state equation of `conditionalAddConstGate` under `3 * bits ≤ flagIdx` instead of
the `adder_n_qubits bits = 3 * bits + 2 ≤ flagIdx` that `conditionalAddConstGate_state_eq` requires. The
tighter bound admits `Gidney2025.prog`'s `gLoop2Step`, which calls `conditionalAddPNC(n, 3*n+1, …)` with the
flag at `target_idx n`, inside the adder's declared width but untouched by it. Rather than re-deriving the
lemmas under the weaker hypothesis, it shows that the preparations are `WellTyped` on `3 * bits` qubits
(`prepareConstRead_wt_at`, `prepareMaskedConstRead_wt_at`) and that at a known flag value the masked
preparation is the unmasked one, so the conditional gate collapses onto `addConstGate`
(`condAdd_is_addConst_at_known_flag`). The headline `condAddGate_state_eq_tight` then carries the flag
through as an `update` above the tight band.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Arithmetic

open FormalRV.Framework

/-! ## §1 The two preps are `WellTyped (3 * bits)` too

`prepareConstRead` writes only `read_idx k = 3k` for `k < bits`, so its span is `3*bits - 2`; the
shipped bound is again `adder_n_qubits`.  The masked one additionally READS `flagIdx`, so its
bound has to mention the flag — but it is never needed below `flagIdx + 1`. -/

theorem prepareConstRead_wt_at (D : Nat) : ∀ (bits c : Nat), 0 < D → 3 * bits ≤ D →
    Gate.WellTyped D (prepareConstRead bits c) := by
  intro bits
  induction bits with
  | zero => intro _ hD _; exact hD
  | succ k ih =>
      intro c hD h
      show Gate.WellTyped D (Gate.seq _ _)
      refine ⟨ih c hD (by omega), ?_⟩
      by_cases hb : c.testBit k
      · rw [ite_eq_left hb]; show read_idx k < D; unfold read_idx; omega
      · rw [ite_eq_right hb]; exact hD


/-- the MASKED prep's tight bound.  Unlike `prepareConstRead` it also READS `flagIdx`, so the
band has to contain the flag — and the CX needs the flag distinct from every read wire, which is
the SAME `h_disj` that `prepareMaskedConstRead_yields_input_F` asks for. -/
theorem prepareMaskedConstRead_wt_at (D : Nat) :
    ∀ (bits N flagIdx : Nat), 0 < D → 3 * bits ≤ D → flagIdx < D →
      (∀ j, j < bits → flagIdx ≠ read_idx j) →
      Gate.WellTyped D (prepareMaskedConstRead bits N flagIdx) := by
  intro bits
  induction bits with
  | zero => intro _ _ hD _ _ _; exact hD
  | succ k ih =>
      intro N flagIdx hD h hf hdisj
      show Gate.WellTyped D (Gate.seq _ _)
      refine ⟨ih N flagIdx hD (by omega) hf (fun j hj => hdisj j (by omega)), ?_⟩
      by_cases hb : N.testBit k
      · rw [ite_eq_left hb]
        exact ⟨hf, by unfold read_idx; omega, hdisj k (by omega)⟩
      · rw [ite_eq_right hb]; exact hD

/-! ## §2 At a known flag value, the masked prep is the unmasked one

The whole content of the file, and it splits cleanly by the flag: `CX flagIdx t` on a state whose
`flagIdx` reads `true` is `X t`, and on one that reads `false` is the IDENTITY.  The preps never
write `flagIdx`, so the value survives every earlier step of the induction.

Stating it as one lemma with `if flag then N else 0` does NOT work: `cases flag` leaves the
`ite` unreduced inside a `Gate`, and every subsequent `rw` misses.  Two lemmas, no `ite`. -/

theorem prepareConstRead_zero_id :
    ∀ (bits : Nat) (Z : Nat → Bool), Gate.applyNat (prepareConstRead bits 0) Z = Z := by
  intro bits
  induction bits with
  | zero => intro _; rfl
  | succ k ih =>
      intro Z
      show Gate.applyNat (if (0 : Nat).testBit k then Gate.X (read_idx k) else Gate.I)
          (Gate.applyNat (prepareConstRead k 0) Z) = Z
      rw [ih Z, Nat.zero_testBit, ite_eq_right (by simp)]
      rfl

theorem masked_is_const_flag_true (flagIdx : Nat) :
    ∀ (bits N : Nat) (Z : Nat → Bool), Z flagIdx = true →
      (∀ j, j < bits → flagIdx ≠ read_idx j) →
      Gate.applyNat (prepareMaskedConstRead bits N flagIdx) Z
        = Gate.applyNat (prepareConstRead bits N) Z := by
  intro bits
  induction bits with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
      intro N Z hZ hdisj
      have hik : Gate.applyNat (prepareMaskedConstRead k N flagIdx) Z
          = Gate.applyNat (prepareConstRead k N) Z :=
        ih N Z hZ (fun j hj => hdisj j (by omega))
      set Y := Gate.applyNat (prepareConstRead k N) Z with hY
      have hYflag : Y flagIdx = true := by
        rw [hY, prepareConstRead_preserves_outside k N Z flagIdx
          (fun j hj => hdisj j (by omega)), hZ]
      show Gate.applyNat (if N.testBit k then Gate.CX flagIdx (read_idx k) else Gate.I)
          (Gate.applyNat (prepareMaskedConstRead k N flagIdx) Z)
        = Gate.applyNat (if N.testBit k then Gate.X (read_idx k) else Gate.I)
          (Gate.applyNat (prepareConstRead k N) Z)
      rw [hik, ← hY]
      by_cases hb : N.testBit k
      · rw [ite_eq_left hb, ite_eq_left hb]
        show update Y (read_idx k) (xor (Y (read_idx k)) (Y flagIdx))
            = update Y (read_idx k) (!Y (read_idx k))
        rw [hYflag]
        cases h : Y (read_idx k) <;> simp
      · rw [ite_eq_right hb, ite_eq_right hb]

theorem masked_is_id_flag_false (flagIdx : Nat) :
    ∀ (bits N : Nat) (Z : Nat → Bool), Z flagIdx = false →
      (∀ j, j < bits → flagIdx ≠ read_idx j) →
      Gate.applyNat (prepareMaskedConstRead bits N flagIdx) Z = Z := by
  intro bits
  induction bits with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
      intro N Z hZ hdisj
      have hik : Gate.applyNat (prepareMaskedConstRead k N flagIdx) Z = Z :=
        ih N Z hZ (fun j hj => hdisj j (by omega))
      show Gate.applyNat (if N.testBit k then Gate.CX flagIdx (read_idx k) else Gate.I)
          (Gate.applyNat (prepareMaskedConstRead k N flagIdx) Z) = Z
      rw [hik]
      by_cases hb : N.testBit k
      · rw [ite_eq_left hb]
        show update Z (read_idx k) (xor (Z (read_idx k)) (Z flagIdx)) = Z
        rw [hZ, Bool.xor_false]
        exact update_self Z (read_idx k)
      · rw [ite_eq_right hb]; rfl

/-! ## §3 …so the conditional gate collapses onto `addConstGate` -/

theorem condAdd_is_addConst_at_known_flag (bits N flagIdx : Nat) (flag : Bool) (Z : Nat → Bool)
    (hbits : 2 ≤ bits) (hZ : Z flagIdx = flag) (hflag : 3 * bits ≤ flagIdx) :
    Gate.applyNat (conditionalAddConstGate bits N flagIdx) Z
      = Gate.applyNat (addConstGate bits (if flag then N else 0)) Z := by
  have hdisj : ∀ j, j < bits → flagIdx ≠ read_idx j := by
    intro j hj; unfold read_idx; omega
  unfold conditionalAddConstGate addConstGate
  rw [Gate.applyNat_seq, Gate.applyNat_seq, Gate.applyNat_seq, Gate.applyNat_seq]
  cases flag with
  | true =>
      rw [ite_eq_left rfl, masked_is_const_flag_true flagIdx bits N Z hZ hdisj]
      set Y1 := Gate.applyNat (prepareConstRead bits N) Z with hY1
      have hY1flag : Y1 flagIdx = true := by
        rw [hY1, prepareConstRead_preserves_outside bits N Z flagIdx hdisj, hZ]
      set Y2 := Gate.applyNat (gidney_adder_full_faithful_no_measurement_patched bits) Y1
        with hY2
      have hY2flag : Y2 flagIdx = true := by
        rw [hY2, gidney_adder_full_faithful_no_measurement_patched_preserves_above bits Y1
          flagIdx (by omega), hY1flag]
      exact masked_is_const_flag_true flagIdx bits N Y2 hY2flag hdisj
  | false =>
      rw [show (if (false : Bool) then N else 0) = 0 from rfl,
          masked_is_id_flag_false flagIdx bits N Z hZ hdisj,
          prepareConstRead_zero_id bits Z]
      set Y2 := Gate.applyNat (gidney_adder_full_faithful_no_measurement_patched bits) Z with hY2
      have hY2flag : Y2 flagIdx = false := by
        rw [hY2, gidney_adder_full_faithful_no_measurement_patched_preserves_above bits Z
          flagIdx (by omega), hZ]
      rw [masked_is_id_flag_false flagIdx bits N Y2 hY2flag hdisj,
          prepareConstRead_zero_id bits Y2]

/-! ## §4 The state equation, at the tight hypothesis

`3 * bits ≤ flagIdx`, where the shipped lemma wants `3 * bits + 2 ≤ flagIdx`.  Both give the
same conclusion; this one admits `gLoop2Step`'s `flagIdx = 3*n + 1`. -/

theorem condAddGate_state_eq_tight (bits N flagIdx x : Nat) (flag : Bool)
    (hbits : 2 ≤ bits) (hN : N < 2 ^ bits) (hx : x < 2 ^ bits)
    (hflag : 3 * bits ≤ flagIdx) :
    Gate.applyNat (conditionalAddConstGate bits N flagIdx)
      (update (adder_input_F bits 0 x) flagIdx flag)
    = update (adder_input_F bits 0 ((x + (if flag then N else 0)) % 2 ^ bits)) flagIdx flag := by
  have hD : (0 : Nat) < 3 * bits := by omega
  have hZ : update (adder_input_F bits 0 x) flagIdx flag flagIdx = flag := update_eq _ _ _
  rw [condAdd_is_addConst_at_known_flag bits N flagIdx flag _ hbits hZ hflag]
  have hwt : Gate.WellTyped (3 * bits) (addConstGate bits (if flag then N else 0)) := by
    unfold addConstGate
    exact ⟨prepareConstRead_wt_at (3 * bits) bits _ hD (by omega),
      patched_wt_at (3 * bits) bits hbits (by omega),
      prepareConstRead_wt_at (3 * bits) bits _ hD (by omega)⟩
  rw [applyNat_commute_update_above_dim (3 * bits) _ hwt (adder_input_F bits 0 x) flagIdx flag
        hflag,
      addConstGate_state_eq_general bits (if flag then N else 0) x hbits
        (by cases flag with
            | true => simpa using! hN
            | false => simpa using! Nat.pos_of_ne_zero (by positivity)) hx]

end FormalRV.Arithmetic
