/-
  FormalRV.Shor.FlagComparePhase — the CONCRETE, branch-independent flag
  phase-fixup unitary for the measured modular adder's final flag.
  ════════════════════════════════════════════════════════════════════════════

  `flagComparePhaseU dim W C ctrlWire srcPos tgtPos S` is a `BaseUCom dim`
  circuit applying the DIAGONAL phase

      |f⟩ ↦ (−1)^{ f ctrlWire ∧ [A(f) ≤ T(f) + C] } |f⟩

  on computational basis states, where `A(f)` is the W-bit value held at the
  source positions `srcPos i` (i < W), `T(f)` the W-bit value at the target
  positions `tgtPos i` (i < W), and `C` a classical constant — computed via a
  CLEAN CONTIGUOUS scratch block `[S, S + 2*(W+1) + 2)` (a width-(W+1)
  Cuccaro compare workspace + one flag-scratch wire), fully restored by the
  reverse marshal.

  ## Structure (all Gate-level except the single CZ)

  marshal :=
      regCopy  T → odd wires  (u-register of a width-(W+1) Cuccaro block)
    ; cuccaro_addConstGate (W+1) S C            -- u ← T + C  (exact: T+C < 2^(W+1))
    ; regCopy  A → even wires (t-register)
    ; regCompareXor (W+1) S flagScratch          -- flagScratch ⊕= [T+C < A]
    ; X flagScratch                              -- flagScratch = [A ≤ T+C]

  U := toUCom marshal ; CZ ctrlWire flagScratch ; toUCom (reverse marshal)

  ## Exact phase convention (headline `flagComparePhaseU_diagonal`)

      phase = if f ctrlWire && decide (A ≤ T + C) then −1 else 1

  (`A ≤ T + C` ⟺ `A < T + C + 1` ⟺ `¬ (T + C < A)`.)

  ## New reusable pieces
  * `regCopy` — pairwise CX copy cascade `dst i ⊕= src i` (i < W), with
    value (`regCopy_at_dst`), frame (`regCopy_at_other`) and WellTyped lemmas.
  * `cuccaro_addConstGate_state_general` — GENERAL-STATE semantics of the
    existing `cuccaro_addConstGate` (the shipped value theorems are stated
    only on the pinned `cuccaro_input_F` family): on any state with clear
    carry-in and clear read register, the target register goes
    `x ↦ (x+c)` bitwise, read/carry restored, frame outside the workspace.

  Kernel-clean: no `sorry`, no `native_decide`, no `axiom`;
  axioms ⊆ {propext, Quot.sound, Classical.choice} (enforced by `#verify_clean`).
-/
import FormalRV.Arithmetic.Windowed.WindowedModN.Comparators
import FormalRV.Arithmetic.Cuccaro.CuccaroAddConst
import FormalRV.Arithmetic.Cuccaro.CuccaroFull
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRStyle
import FormalRV.Arithmetic.Correctness
import FormalRV.Shor.GidneyInPlace.Gate.Def.GatePerm
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.FlagComparePhase

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.GidneyInPlace.GateReversible
open FormalRV.Shor.GidneyInPlace.GatePerm (reverse_wellTyped)
open FormalRV.Shor.MeasuredANDUncompute (f_to_vec_CZ)

/-! ## §1. `regCopy` — the pairwise CX copy cascade. -/

/-- Pairwise copy cascade: for each `i < W`, `dst i ⊕= src i` (one CX each). -/
def regCopy (srcPos dstPos : Nat → Nat) : Nat → Gate
  | 0 => Gate.I
  | W + 1 => Gate.seq (regCopy srcPos dstPos W) (Gate.CX (srcPos W) (dstPos W))

/-- **Frame**: `regCopy` is the identity at any position that is not one of
    the destinations `dstPos i` (i < W). -/
theorem regCopy_at_other (srcPos dstPos : Nat → Nat) :
    ∀ (W : Nat) (f : Nat → Bool) (q : Nat),
      (∀ i, i < W → q ≠ dstPos i) →
      Gate.applyNat (regCopy srcPos dstPos W) f q = f q
  | 0, _, _, _ => rfl
  | k + 1, f, q, hq => by
      show Gate.applyNat
          (Gate.seq (regCopy srcPos dstPos k) (Gate.CX (srcPos k) (dstPos k))) f q = _
      simp only [Gate.applyNat_seq, Gate.applyNat_CX]
      rw [update_neq _ _ _ _ (hq k (by omega))]
      exact regCopy_at_other srcPos dstPos k f q (fun i hi => hq i (by omega))

/-- **Value**: at destination `dstPos j` (j < W), `regCopy` XORs the source
    value in.  Needs the destinations pairwise distinct and disjoint from all
    sources (the sources are read-only, so no src-src condition is needed). -/
theorem regCopy_at_dst (srcPos dstPos : Nat → Nat) :
    ∀ (W : Nat) (f : Nat → Bool) (j : Nat), j < W →
      (∀ i₁ i₂, i₁ < W → i₂ < W → i₁ ≠ i₂ → dstPos i₁ ≠ dstPos i₂) →
      (∀ i₁ i₂, i₁ < W → i₂ < W → srcPos i₁ ≠ dstPos i₂) →
      Gate.applyNat (regCopy srcPos dstPos W) f (dstPos j)
        = xor (f (dstPos j)) (f (srcPos j))
  | 0, _, _, hj, _, _ => by omega
  | k + 1, f, j, hj, hdst_inj, hsrc_dst => by
      show Gate.applyNat
          (Gate.seq (regCopy srcPos dstPos k) (Gate.CX (srcPos k) (dstPos k))) f
          (dstPos j) = _
      simp only [Gate.applyNat_seq, Gate.applyNat_CX]
      rcases Nat.lt_or_ge j k with hjk | hjk
      · -- j < k: the outer CX misses `dstPos j`; recurse.
        rw [update_neq _ _ _ _ (hdst_inj j k (by omega) (by omega) (by omega))]
        exact regCopy_at_dst srcPos dstPos k f j hjk
          (fun i₁ i₂ h₁ h₂ hne => hdst_inj i₁ i₂ (by omega) (by omega) hne)
          (fun i₁ i₂ h₁ h₂ => hsrc_dst i₁ i₂ (by omega) (by omega))
      · -- j = k: the outer CX performs the copy; the inner cascade misses
        -- both of its wires.
        have hj_eq : j = k := by omega
        subst hj_eq
        rw [update_eq]
        rw [regCopy_at_other srcPos dstPos j f (dstPos j)
              (fun i hi => hdst_inj j i (by omega) (by omega) (by omega))]
        rw [regCopy_at_other srcPos dstPos j f (srcPos j)
              (fun i hi => hsrc_dst j i (by omega) (by omega))]

/-- **WellTyped**: `regCopy` fits in `dim` qubits provided every used wire is
    `< dim` and each CX has distinct control/target. -/
theorem regCopy_wellTyped (srcPos dstPos : Nat → Nat) (dim : Nat) :
    ∀ W : Nat, 0 < dim →
      (∀ i, i < W → srcPos i < dim ∧ dstPos i < dim ∧ srcPos i ≠ dstPos i) →
      Gate.WellTyped dim (regCopy srcPos dstPos W)
  | 0, h0, _ => h0
  | k + 1, h0, h => by
      refine ⟨regCopy_wellTyped srcPos dstPos dim k h0 (fun i hi => h i (by omega)), ?_⟩
      obtain ⟨h1, h2, h3⟩ := h k (by omega)
      exact ⟨h1, h2, h3⟩

/-! ## §2. General-state semantics of `cuccaro_addConstGate`.

The shipped value theorems (`cuccaro_addConstGate_target_bit`, ...) are stated
only on the pinned global input family `cuccaro_input_F`.  Here we prove the
general-state version needed by the marshal (same shape as
`condSub_state_general`): on ANY state whose carry-in is clear and whose read
register is clear, the composed prepare–adder–unprepare gate adds `c` into the
target register bitwise, restores read/carry, and frames everything outside
the workspace `[q_start, q_start + 2*bits + 1)`. -/

theorem cuccaro_addConstGate_state_general
    (bits q_start c x : Nat) (f : Nat → Bool)
    (h_cin : f q_start = false)
    (h_tgt : ∀ i, i < bits → f (q_start + 2 * i + 1) = x.testBit i)
    (h_read : ∀ i, i < bits → f (q_start + 2 * i + 2) = false) :
    (∀ i, i < bits →
        Gate.applyNat (cuccaro_addConstGate bits q_start c) f (q_start + 2 * i + 1)
          = (x + c).testBit i)
    ∧ (∀ i, i < bits →
        Gate.applyNat (cuccaro_addConstGate bits q_start c) f (q_start + 2 * i + 2)
          = false)
    ∧ Gate.applyNat (cuccaro_addConstGate bits q_start c) f q_start = false
    ∧ (∀ p, p < q_start ∨ q_start + 2 * bits + 1 ≤ p →
        Gate.applyNat (cuccaro_addConstGate bits q_start c) f p = f p) := by
  unfold cuccaro_addConstGate
  simp only [Gate.applyNat_seq]
  -- After prepare₁: read register holds `c`, target/carry unchanged.
  have h1_read : ∀ i, i < bits →
      Gate.applyNat (cuccaro_prepareConstRead bits q_start c) f (q_start + 2 * i + 2)
        = c.testBit i := by
    intro i hi
    rw [cuccaro_prepareConstRead_at_read bits q_start c i hi, h_read i hi, Bool.false_xor]
  have h1_tgt : ∀ i, i < bits →
      Gate.applyNat (cuccaro_prepareConstRead bits q_start c) f (q_start + 2 * i + 1)
        = x.testBit i := by
    intro i hi
    rw [cuccaro_prepareConstRead_at_other bits q_start c _ (fun k _ => by omega)]
    exact h_tgt i hi
  have h1_cin : Gate.applyNat (cuccaro_prepareConstRead bits q_start c) f q_start
      = false := by
    rw [cuccaro_prepareConstRead_at_other bits q_start c q_start (fun k _ => by omega)]
    exact h_cin
  -- After the full adder on the prepared state.
  have h2_tgt : ∀ i, i < bits →
      Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (Gate.applyNat (cuccaro_prepareConstRead bits q_start c) f)
          (q_start + 2 * i + 1) = (x + c).testBit i :=
    fun i hi => cuccaro_adder_sum_bits_general bits q_start x c _
      h1_cin h1_tgt h1_read i hi
  have h2_read : ∀ i, i < bits →
      Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (Gate.applyNat (cuccaro_prepareConstRead bits q_start c) f)
          (q_start + 2 * i + 2) = c.testBit i := by
    intro i hi
    rw [(cuccaro_n_bit_adder_full_correct bits q_start _).2.2 i hi]
    exact h1_read i hi
  have h2_cin : Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
      (Gate.applyNat (cuccaro_prepareConstRead bits q_start c) f) q_start = false := by
    rw [(cuccaro_n_bit_adder_full_correct bits q_start _).1]
    exact h1_cin
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- target: prepare₂ misses the odd wires.
    intro i hi
    rw [cuccaro_prepareConstRead_at_other bits q_start c _ (fun k _ => by omega)]
    exact h2_tgt i hi
  · -- read: prepare₂ XORs `c` back out.
    intro i hi
    rw [cuccaro_prepareConstRead_at_read bits q_start c i hi, h2_read i hi,
        Bool.xor_self]
  · -- carry-in: untouched by prepare₂, restored by the adder.
    rw [cuccaro_prepareConstRead_at_other bits q_start c q_start (fun k _ => by omega)]
    exact h2_cin
  · -- frame outside the workspace.
    intro p hp
    have hp_not_read : ∀ k, k < bits → p ≠ q_start + 2 * k + 2 := by
      intro k hk
      rcases hp with h | h <;> omega
    rw [cuccaro_prepareConstRead_at_other bits q_start c p hp_not_read]
    rcases hp with h | h
    · rw [cuccaro_n_bit_adder_full_frame_below bits q_start _ p h]
      exact cuccaro_prepareConstRead_at_other bits q_start c p hp_not_read f
    · rw [cuccaro_n_bit_adder_full_frame_above bits q_start _ p h]
      exact cuccaro_prepareConstRead_at_other bits q_start c p hp_not_read f

/-! ## §3. WellTyped for `regCompareXor` (local re-proof).

`WindowedModNShor.lean` has these, but its `targetComplement_wellTyped` is
`private` and importing the whole weld is unnecessary — the two lemmas are
five lines each from the available chain-WellTyped lemmas. -/

theorem targetComplement_wellTyped (n q_start dim : Nat)
    (h : q_start + 2 * n + 1 ≤ dim) :
    Gate.WellTyped dim (targetComplement n q_start) := by
  induction n with
  | zero => exact (by omega : 0 < dim)
  | succ k ih =>
    exact ⟨ih (by omega), (by omega : q_start + 2 * k + 1 < dim)⟩

theorem regCompareXor_wellTyped (bits q_start flagPos dim : Nat)
    (h_ws : q_start + 2 * bits + 1 ≤ dim) (h_flag : flagPos < dim)
    (h_ne : flagPos ≠ q_start + 2 * bits) :
    Gate.WellTyped dim (regCompareXor bits q_start flagPos) :=
  ⟨targetComplement_wellTyped bits q_start dim h_ws,
   cuccaro_maj_chain_wellTyped bits q_start dim h_ws,
   ⟨by omega, h_flag, fun hh => h_ne hh.symm⟩,
   cuccaro_maj_chain_inv_wellTyped bits q_start dim h_ws,
   targetComplement_wellTyped bits q_start dim h_ws⟩

/-! ## §4. The marshal. -/

/-- **The compare marshal.**  Into the clean scratch block
`[S, S + 2*(W+1) + 2)` (a width-`(W+1)` Cuccaro workspace at `S` + the
flag-scratch wire at `S + 2*(W+1) + 1`):

1. copy `T` (the target register, positions `tgtPos i`) into the Cuccaro
   u-register (odd wires `S + 2i + 1`; the top u-bit stays 0);
2. `u ← T + C` via the verified `cuccaro_addConstGate` (exact, since
   `T + C < 2^(W+1)`);
3. copy `A` (the source register, positions `srcPos i`) into the Cuccaro
   t-register (even wires `S + 2i + 2`; the top t-bit stays 0);
4. `flagScratch ⊕= [u < t] = [T + C < A]` via `regCompareXor`;
5. `X flagScratch`, so the scratch wire holds `¬[T+C < A] = [A ≤ T + C]`. -/
def flagCompareMarshal (W C : Nat) (srcPos tgtPos : Nat → Nat) (S : Nat) : Gate :=
  Gate.seq
    (Gate.seq
      (Gate.seq
        (Gate.seq
          (regCopy tgtPos (fun i => S + 2 * i + 1) W)
          (cuccaro_addConstGate (W + 1) S C))
        (regCopy srcPos (fun i => S + 2 * i + 2) W))
      (regCompareXor (W + 1) S (S + 2 * (W + 1) + 1)))
    (Gate.X (S + 2 * (W + 1) + 1))

/-- **WellTyped** for the marshal: every wire it touches is `< dim`. -/
theorem flagCompareMarshal_wellTyped (W C : Nat) (srcPos tgtPos : Nat → Nat)
    (S dim : Nat)
    (hdim : S + 2 * (W + 1) + 2 ≤ dim)
    (hsrc_dim : ∀ i, i < W → srcPos i < dim)
    (htgt_dim : ∀ i, i < W → tgtPos i < dim)
    (hsrc_out : ∀ i, i < W → srcPos i < S ∨ S + 2 * (W + 1) + 2 ≤ srcPos i)
    (htgt_out : ∀ i, i < W → tgtPos i < S ∨ S + 2 * (W + 1) + 2 ≤ tgtPos i) :
    Gate.WellTyped dim (flagCompareMarshal W C srcPos tgtPos S) := by
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact regCopy_wellTyped tgtPos (fun i => S + 2 * i + 1) dim W (by omega)
      (fun i hi => ⟨htgt_dim i hi, (by omega : S + 2 * i + 1 < dim),
        (by have := htgt_out i hi; omega : tgtPos i ≠ S + 2 * i + 1)⟩)
  · exact cuccaro_addConstGate_wellTyped (W + 1) S C dim (by omega)
  · exact regCopy_wellTyped srcPos (fun i => S + 2 * i + 2) dim W (by omega)
      (fun i hi => ⟨hsrc_dim i hi, (by omega : S + 2 * i + 2 < dim),
        (by have := hsrc_out i hi; omega : srcPos i ≠ S + 2 * i + 2)⟩)
  · exact regCompareXor_wellTyped (W + 1) S (S + 2 * (W + 1) + 1) dim
      (by omega) (by omega) (by omega)
  · show S + 2 * (W + 1) + 1 < dim
    omega

/-- **The marshal's value + frame equation.**  On any state whose scratch
block `[S, S + 2*(W+1) + 2)` is clean and whose source/target registers hold
`A`/`T` (both `< 2^W`, with `T + C < 2^(W+1)`), the marshal
* writes `decide (A ≤ T + C)` onto the flag-scratch wire `S + 2*(W+1) + 1`;
* is the identity at every position outside the scratch block (in particular
  at the control wire and at the source/target registers). -/
theorem flagCompareMarshal_apply
    (W C : Nat) (srcPos tgtPos : Nat → Nat) (S : Nat)
    (f : Nat → Bool) (A T : Nat)
    (hA : A < 2 ^ W) (hT : T < 2 ^ W) (hC : T + C < 2 ^ (W + 1))
    (hsrc_out : ∀ i, i < W → srcPos i < S ∨ S + 2 * (W + 1) + 2 ≤ srcPos i)
    (htgt_out : ∀ i, i < W → tgtPos i < S ∨ S + 2 * (W + 1) + 2 ≤ tgtPos i)
    (hsrc : ∀ i, i < W → f (srcPos i) = A.testBit i)
    (htgt : ∀ i, i < W → f (tgtPos i) = T.testBit i)
    (hclean : ∀ q, S ≤ q → q < S + 2 * (W + 1) + 2 → f q = false) :
    Gate.applyNat (flagCompareMarshal W C srcPos tgtPos S) f (S + 2 * (W + 1) + 1)
        = decide (A ≤ T + C)
    ∧ ∀ q, q < S ∨ S + 2 * (W + 1) + 2 ≤ q →
        Gate.applyNat (flagCompareMarshal W C srcPos tgtPos S) f q = f q := by
  have hpow : 2 ^ (W + 1) = 2 ^ W * 2 := Nat.pow_succ 2 W
  have hA' : A < 2 ^ (W + 1) := by omega
  have hTW : T.testBit W = false := Nat.testBit_lt_two_pow hT
  have hAW : A.testBit W = false := Nat.testBit_lt_two_pow hA
  simp only [flagCompareMarshal, Gate.applyNat_seq, Gate.applyNat_X]
  set F1 := Gate.applyNat (regCopy tgtPos (fun i => S + 2 * i + 1) W) f with hF1
  set F2 := Gate.applyNat (cuccaro_addConstGate (W + 1) S C) F1 with hF2
  set F3 := Gate.applyNat (regCopy srcPos (fun i => S + 2 * i + 2) W) F2 with hF3
  set F4 := Gate.applyNat (regCompareXor (W + 1) S (S + 2 * (W + 1) + 1)) F3 with hF4
  -- ===== Stage 1: u ← T (odd wires). =====
  have h1_other : ∀ q, (∀ i, i < W → q ≠ S + 2 * i + 1) → F1 q = f q := by
    intro q hq
    rw [hF1]
    exact regCopy_at_other tgtPos (fun i => S + 2 * i + 1) W f q
      (fun i hi => hq i hi)
  have h1_odd : ∀ i, i < W + 1 → F1 (S + 2 * i + 1) = T.testBit i := by
    intro i hi
    rcases Nat.lt_or_ge i W with hiW | hiW
    · have h' : F1 (S + 2 * i + 1) = xor (f (S + 2 * i + 1)) (f (tgtPos i)) := by
        rw [hF1]
        exact regCopy_at_dst tgtPos (fun k => S + 2 * k + 1) W f i hiW
          (fun i₁ i₂ _ _ hne => (by omega : S + 2 * i₁ + 1 ≠ S + 2 * i₂ + 1))
          (fun i₁ i₂ h₁ _ =>
            (by have := htgt_out i₁ h₁; omega : tgtPos i₁ ≠ S + 2 * i₂ + 1))
      rw [h', hclean (S + 2 * i + 1) (by omega) (by omega), htgt i hiW,
          Bool.false_xor]
    · have hi_eq : i = W := by omega
      subst hi_eq
      rw [h1_other (S + 2 * i + 1) (fun j hj => by omega),
          hclean (S + 2 * i + 1) (by omega) (by omega), hTW]
  have h1_even : ∀ i, i < W + 1 → F1 (S + 2 * i + 2) = false := by
    intro i hi
    exact (h1_other (S + 2 * i + 2) (fun j hj => by omega)).trans
      (hclean (S + 2 * i + 2) (by omega) (by omega))
  have h1_cin : F1 S = false :=
    (h1_other S (fun j hj => by omega)).trans (hclean S (by omega) (by omega))
  have h1_flag : F1 (S + 2 * (W + 1) + 1) = false :=
    (h1_other (S + 2 * (W + 1) + 1) (fun j hj => by omega)).trans
      (hclean (S + 2 * (W + 1) + 1) (by omega) (by omega))
  have h1_src : ∀ i, i < W → F1 (srcPos i) = A.testBit i := by
    intro i hi
    have hout := hsrc_out i hi
    exact (h1_other (srcPos i) (fun j hj => by omega)).trans (hsrc i hi)
  -- ===== Stage 2: u ← T + C (general-state add-const). =====
  have h2 := cuccaro_addConstGate_state_general (W + 1) S C T F1 h1_cin h1_odd h1_even
  have h2_odd : ∀ i, i < W + 1 → F2 (S + 2 * i + 1) = (T + C).testBit i := by
    intro i hi
    rw [hF2]
    exact h2.1 i hi
  have h2_even : ∀ i, i < W + 1 → F2 (S + 2 * i + 2) = false := by
    intro i hi
    rw [hF2]
    exact h2.2.1 i hi
  have h2_cin : F2 S = false := by
    rw [hF2]
    exact h2.2.2.1
  have h2_frame : ∀ p, p < S ∨ S + 2 * (W + 1) + 1 ≤ p → F2 p = F1 p := by
    intro p hp
    rw [hF2]
    exact h2.2.2.2 p hp
  have h2_flag : F2 (S + 2 * (W + 1) + 1) = false :=
    (h2_frame (S + 2 * (W + 1) + 1) (Or.inr (by omega))).trans h1_flag
  have h2_src : ∀ i, i < W → F2 (srcPos i) = A.testBit i := by
    intro i hi
    have hout := hsrc_out i hi
    exact (h2_frame (srcPos i) (by omega)).trans (h1_src i hi)
  -- ===== Stage 3: t ← A (even wires). =====
  have h3_other : ∀ q, (∀ i, i < W → q ≠ S + 2 * i + 2) → F3 q = F2 q := by
    intro q hq
    rw [hF3]
    exact regCopy_at_other srcPos (fun i => S + 2 * i + 2) W F2 q
      (fun i hi => hq i hi)
  have h3_even : ∀ i, i < W + 1 → F3 (S + 2 * i + 2) = A.testBit i := by
    intro i hi
    rcases Nat.lt_or_ge i W with hiW | hiW
    · have h' : F3 (S + 2 * i + 2) = xor (F2 (S + 2 * i + 2)) (F2 (srcPos i)) := by
        rw [hF3]
        exact regCopy_at_dst srcPos (fun k => S + 2 * k + 2) W F2 i hiW
          (fun i₁ i₂ _ _ hne => (by omega : S + 2 * i₁ + 2 ≠ S + 2 * i₂ + 2))
          (fun i₁ i₂ h₁ _ =>
            (by have := hsrc_out i₁ h₁; omega : srcPos i₁ ≠ S + 2 * i₂ + 2))
      rw [h', h2_even i (by omega), h2_src i hiW, Bool.false_xor]
    · have hi_eq : i = W := by omega
      subst hi_eq
      rw [h3_other (S + 2 * i + 2) (fun j hj => by omega), h2_even i hi, hAW]
  have h3_odd : ∀ i, i < W + 1 → F3 (S + 2 * i + 1) = (T + C).testBit i := by
    intro i hi
    exact (h3_other (S + 2 * i + 1) (fun j hj => by omega)).trans (h2_odd i hi)
  have h3_cin : F3 S = false :=
    (h3_other S (fun j hj => by omega)).trans h2_cin
  have h3_flag : F3 (S + 2 * (W + 1) + 1) = false :=
    (h3_other (S + 2 * (W + 1) + 1) (fun j hj => by omega)).trans h2_flag
  have h3_out : ∀ q, q < S ∨ S + 2 * (W + 1) + 2 ≤ q → F3 q = f q := by
    intro q hq
    rw [h3_other q (fun j hj => by omega), h2_frame q (by omega),
        h1_other q (fun j hj => by omega)]
  -- ===== Stage 4: flagScratch ⊕= [T + C < A]. =====
  have h4 : F4 = update F3 (S + 2 * (W + 1) + 1)
      (xor (F3 (S + 2 * (W + 1) + 1)) (decide (T + C < A))) := by
    rw [hF4]
    exact regCompareXor_state_general (W + 1) S (S + 2 * (W + 1) + 1) (T + C) A F3
      hC hA' (Or.inr (by omega)) h3_cin h3_odd h3_even
  -- ===== Stage 5 (the trailing X) + conclusion. =====
  constructor
  · rw [update_eq, h4, update_eq, h3_flag, Bool.false_xor]
    by_cases h : T + C < A
    · have h' : ¬(A ≤ T + C) := by omega
      simp [h, h']
    · have h' : A ≤ T + C := by omega
      simp [h, h']
  · intro q hq
    rw [update_neq _ _ _ _ (by omega : q ≠ S + 2 * (W + 1) + 1), h4,
        update_neq _ _ _ _ (by omega : q ≠ S + 2 * (W + 1) + 1)]
    exact h3_out q hq

/-! ## §5. The phase unitary and its diagonal theorem. -/

/-- **The flag compare-phase unitary**: marshal ; CZ(ctrl, flagScratch) ;
reverse marshal.  A genuine `BaseUCom dim` circuit — the only non-classical
gate is the single CZ. -/
noncomputable def flagComparePhaseU (dim W C : Nat) (ctrlWire : Nat)
    (srcPos tgtPos : Nat → Nat) (S : Nat) : BaseUCom dim :=
  UCom.seq (Gate.toUCom dim (flagCompareMarshal W C srcPos tgtPos S))
    (UCom.seq (BaseUCom.CZ ctrlWire (S + 2 * (W + 1) + 1))
      (Gate.toUCom dim (Gate.reverse (flagCompareMarshal W C srcPos tgtPos S))))

/-- **HEADLINE — the diagonal-phase theorem.**  On any computational basis
state `|f⟩` whose scratch block `[S, S + 2*(W+1) + 2)` is clean and whose
source/target registers hold `A`/`T`,

    `flagComparePhaseU |f⟩ = (−1)^{ f ctrlWire ∧ [A ≤ T + C] } |f⟩`.

Exact phase convention: the comparison is `decide (A ≤ T + C)`
(equivalently `A < T + C + 1`, equivalently `¬ (T + C < A)`). -/
theorem flagComparePhaseU_diagonal (dim W C : Nat) (ctrlWire : Nat)
    (srcPos tgtPos : Nat → Nat) (S : Nat)
    (f : Nat → Bool) (A T : Nat)
    (hA : A < 2 ^ W) (hT : T < 2 ^ W) (hC : T + C < 2 ^ (W + 1))
    (hdim : S + 2 * (W + 1) + 2 ≤ dim)
    (hctrl_dim : ctrlWire < dim)
    (hctrl_out : ctrlWire < S ∨ S + 2 * (W + 1) + 2 ≤ ctrlWire)
    (hsrc_dim : ∀ i, i < W → srcPos i < dim)
    (htgt_dim : ∀ i, i < W → tgtPos i < dim)
    (hsrc_out : ∀ i, i < W → srcPos i < S ∨ S + 2 * (W + 1) + 2 ≤ srcPos i)
    (htgt_out : ∀ i, i < W → tgtPos i < S ∨ S + 2 * (W + 1) + 2 ≤ tgtPos i)
    (hsrc : ∀ i, i < W → f (srcPos i) = A.testBit i)
    (htgt : ∀ i, i < W → f (tgtPos i) = T.testBit i)
    (hclean : ∀ q, S ≤ q → q < S + 2 * (W + 1) + 2 → f q = false) :
    uc_eval (flagComparePhaseU dim W C ctrlWire srcPos tgtPos S) * f_to_vec dim f
      = (if f ctrlWire && decide (A ≤ T + C) then (-1 : ℂ) else 1)
          • f_to_vec dim f := by
  have hwt : Gate.WellTyped dim (flagCompareMarshal W C srcPos tgtPos S) :=
    flagCompareMarshal_wellTyped W C srcPos tgtPos S dim hdim
      hsrc_dim htgt_dim hsrc_out htgt_out
  have hwt_rev : Gate.WellTyped dim
      (Gate.reverse (flagCompareMarshal W C srcPos tgtPos S)) :=
    reverse_wellTyped (flagCompareMarshal W C srcPos tgtPos S) dim hwt
  obtain ⟨hflag_val, hframe⟩ :=
    flagCompareMarshal_apply W C srcPos tgtPos S f A T hA hT hC
      hsrc_out htgt_out hsrc htgt hclean
  show uc_eval (UCom.seq (Gate.toUCom dim (flagCompareMarshal W C srcPos tgtPos S))
        (UCom.seq (BaseUCom.CZ ctrlWire (S + 2 * (W + 1) + 1))
          (Gate.toUCom dim (Gate.reverse (flagCompareMarshal W C srcPos tgtPos S)))))
      * f_to_vec dim f
    = (if f ctrlWire && decide (A ≤ T + C) then (-1 : ℂ) else 1) • f_to_vec dim f
  rw [uc_eval_seq, uc_eval_seq]
  simp only [Matrix.mul_assoc]
  rw [uc_eval_toUCom_acts_on_basis dim (flagCompareMarshal W C srcPos tgtPos S) hwt f]
  rw [f_to_vec_CZ dim ctrlWire (S + 2 * (W + 1) + 1) hctrl_dim (by omega) (by omega)
      (Gate.applyNat (flagCompareMarshal W C srcPos tgtPos S) f)]
  rw [Matrix.mul_smul]
  rw [uc_eval_toUCom_acts_on_basis dim
      (Gate.reverse (flagCompareMarshal W C srcPos tgtPos S)) hwt_rev
      (Gate.applyNat (flagCompareMarshal W C srcPos tgtPos S) f)]
  rw [applyNat_reverse_cancel (flagCompareMarshal W C srcPos tgtPos S) dim hwt f]
  rw [hflag_val, hframe ctrlWire hctrl_out]

/-! ## §6. Kernel-cleanness gates. -/

#verify_clean FormalRV.Shor.FlagComparePhase.regCopy_at_other
#verify_clean FormalRV.Shor.FlagComparePhase.regCopy_at_dst
#verify_clean FormalRV.Shor.FlagComparePhase.regCopy_wellTyped
#verify_clean FormalRV.Shor.FlagComparePhase.cuccaro_addConstGate_state_general
#verify_clean FormalRV.Shor.FlagComparePhase.flagCompareMarshal_wellTyped
#verify_clean FormalRV.Shor.FlagComparePhase.flagCompareMarshal_apply
#verify_clean FormalRV.Shor.FlagComparePhase.flagComparePhaseU_diagonal

end FormalRV.Shor.FlagComparePhase
