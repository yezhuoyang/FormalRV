/-
  FormalRV.Arithmetic.ModularAdder.Gidney.CondAddTightFlag —
  **`conditionalAddConstGate`'s STATE EQUATION AT `3*bits ≤ flagIdx`, NOT `3*bits + 2`.**

  `conditionalAddConstGate_state_eq` (`ForwardFaithfulness/ConditionalAddStateEq.lean`) carries

      hflagIdx : adder_n_qubits bits ≤ flagIdx      i.e.  3*bits + 2 ≤ flagIdx

  and `70_Gidney2025.prog`'s `gLoop2Step` calls `conditionalAddPNC(n, 3*n+1, …)` — a width-`n`
  adder with its flag at `3*n+1`, ONE BELOW THE BOUND.  That is not an accident of the port: the
  flag IS `target_idx n`, the bit `l2fix` tests, so it necessarily sits inside the adder's
  DECLARED width even though the adder never touches it (`WellTypedTight`: the span is `3*n`).

  ★★ **THE ROUTE AVOIDS RE-DERIVING THE FIVE LEMMAS UNDER THAT HYPOTHESIS.**  Instead of weakening
  `_clean` and its four siblings, §2 observes that at a KNOWN flag value the masked prep simply IS
  the unmasked one:

      applyNat (prepareMaskedConstRead bits N flagIdx) Z
        = applyNat (prepareConstRead bits (if Z flagIdx then N else 0)) Z

  so the whole conditional gate collapses onto `addConstGate`, whose `_state_eq_general` has NO
  flag hypothesis at all.  The flag then rides through as an `update` above the band, by
  `applyNat_commute_update_above_dim` at the TIGHT `WellTyped (3*bits)`.

  ⚠ That is the only place the tight bound is needed, and it is exactly why `WellTypedTight`
  exists: at `3*bits + 2` the commute step does not reach `flagIdx = 3*bits + 1`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.WellTypedTight
import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness.ConditionalAddStateEq
import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness.DirtyFlagWorkspaceAndUncompute

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.BQAlgo

open FormalRV.Framework

/-! ## §1 THE TWO PREPS ARE `WellTyped (3 * bits)` TOO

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
      · rw [if_pos hb]; show read_idx k < D; unfold read_idx; omega
      · rw [if_neg hb]; exact hD


/-- ★★★★ the MASKED prep's tight bound.  Unlike `prepareConstRead` it also READS `flagIdx`, so the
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
      · rw [if_pos hb]
        exact ⟨hf, by unfold read_idx; omega, hdisj k (by omega)⟩
      · rw [if_neg hb]; exact hD

/-! ## §2 AT A KNOWN FLAG VALUE, THE MASKED PREP **IS** THE UNMASKED ONE

The whole content of the file, and it splits cleanly by the flag: `CX flagIdx t` on a state whose
`flagIdx` reads `true` is `X t`, and on one that reads `false` is the IDENTITY.  The preps never
write `flagIdx`, so the value survives every earlier step of the induction.

⚠ Stating it as one lemma with `if flag then N else 0` does NOT work: `cases flag` leaves the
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
      rw [ih Z, Nat.zero_testBit, if_neg (by simp)]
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
      · rw [if_pos hb, if_pos hb]
        show update Y (read_idx k) (xor (Y (read_idx k)) (Y flagIdx))
            = update Y (read_idx k) (!Y (read_idx k))
        rw [hYflag]
        cases h : Y (read_idx k) <;> simp
      · rw [if_neg hb, if_neg hb]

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
      · rw [if_pos hb]
        show update Z (read_idx k) (xor (Z (read_idx k)) (Z flagIdx)) = Z
        rw [hZ, Bool.xor_false]
        exact update_self Z (read_idx k)
      · rw [if_neg hb]; rfl

/-! ## §3 …SO THE CONDITIONAL GATE COLLAPSES ONTO `addConstGate` -/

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
      rw [if_pos rfl, masked_is_const_flag_true flagIdx bits N Z hZ hdisj]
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

/-! ## §4 ★★★★★★★ THE STATE EQUATION, AT THE TIGHT HYPOTHESIS

⚠ `3 * bits ≤ flagIdx`, where the shipped lemma wants `3 * bits + 2 ≤ flagIdx`.  Both give the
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
            | true => simpa using hN
            | false => simpa using Nat.pos_of_ne_zero (by positivity)) hx]

end FormalRV.BQAlgo
