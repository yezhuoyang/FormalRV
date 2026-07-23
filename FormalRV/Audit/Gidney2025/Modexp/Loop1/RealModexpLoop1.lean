/-
  FormalRV.Audit.Gidney2025.RealModexpLoop1
  ==============================================================================
  MILESTONE 2, piece 1 (finished) -- the FULL returns-clean of the value-correct
  measured lookup-add step `gidneyLookupAddStep`, and the UNCONDITIONAL loop1 fold.
  (arXiv:2505.15917)

  ## What this file closes (the S1 honest stop of `RealModexpFold`)

  `RealModexpFold.rowLoop1V_accumulates` was stated WITH an explicit per-step
  hypothesis `hstep` -- the FULL returns-clean characterization of
  `gidneyLookupAddStep` (S1): only the target VALUE was proven
  (`gidneyLookupAddStep_target_val`); the full-state returns-clean (every scratch /
  address / control register preserved-or-cleaned) was the missing per-step lemma.

  This file DISCHARGES S1 by proving the full returns-clean, then uses it to make
  the loop1 fold UNCONDITIONAL.  Concretely:

    * `gidneyLookupAddStep_target_bit` -- the per-bit target = `(s + T v).testBit i`
      (re-derived as a standalone theorem from the same `hA` / adder-correctness
      logic that `gidneyLookupAddStep_target_val` uses internally);
    * `gidneyLookupAddStep_read_clean` -- the read register comes back `false`
      (the final `mz`-clear zeroes every `read_idx`);
    * `gidneyLookupAddStep_carry_clean` -- every carry ancilla comes back `false`
      (the measured adder releases them; `mz` preserves them);
    * `gidneyLookupAddStep_frame_high` -- every high index NOT a lookup ancilla is
      preserved (load frame + adder high-frame + `mz` preserve) -- in particular the
      address and control registers are UNTOUCHED;
    * `gidneyLookupAddStep_anc_clean` -- every lookup AND-ancilla comes back `false`
      (Babbush merged-AND `mz`-uncompute; adder/`mz` preserve).

  From these, `LoopStepInv` (the clean Gidney-layout invariant: accumulator encoded,
  control set, address = `v`, ancillas clean) is PRESERVED by one step with the
  accumulator advancing by `T v` (mod `2^32`) -- `LoopStepInv_step`.  Feeding that to
  `RealModexpFold.accumulating_fold_bridge` gives the UNCONDITIONAL loop1 fold
  `rowLoop1V_accumulates_uncond`: the whole `rowLoop1V` accumulates
  `Sum_k Tfam_k[v]` (mod `2^32`) with NO hypothesis on the step behaviour.

  ## Honest scope (unchanged from `RealModexpFold`)

  The accumulated value is `Sum_k Tfam_k[v]` at the FIXED address `v`
  (`gidneyLookupAddStep` reads the fixed `gLookAddr n`) -- this is NOT yet the
  windowed dlog sum `Sum_k D_k[window_k(e)]`, which needs per-window addressing (see
  `RealModexpFold` module header, S2).  This file closes S1 (the per-step returns-
  clean); it does NOT resolve S2 (per-window addressing) nor the full modexp value.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Value.RealModexpValue
import FormalRV.Audit.Gidney2025.Modexp.Fold.RealModexpFold

namespace FormalRV.Audit.Gidney2025.RealModexpLoop1

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.WindowedCircuit
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.GidneyMeasuredLookupAdd
open FormalRV.Audit.Gidney2025.ToffoliReproduction
open FormalRV.Audit.Gidney2025.RealModexpValue
open FormalRV.Audit.Gidney2025.RealModexpFold

/-============================================================================
  PART 0 -- A bounded `EGate` leaves HIGH indices untouched (local copy).
  (Mirror of `EGate.applyNat_congr_lt`; a private re-proof to avoid a heavy import.)
============================================================================-/

private theorem gateGeFrame (B : Nat) :
    ∀ (g : Gate), Gate.boundedBy B g → ∀ (f : Nat → Bool) (q : Nat), B ≤ q →
      Gate.applyNat g f q = f q := by
  intro g
  induction g with
  | I => intro _ f q _; rfl
  | X p =>
      intro hb f q hq
      have hp : p < B := hb
      simp only [Gate.applyNat_X]
      exact update_neq _ _ _ _ (by omega)
  | CX c t =>
      intro hb f q hq
      obtain ⟨_, ht⟩ := hb
      simp only [Gate.applyNat_CX]
      exact update_neq _ _ _ _ (by omega)
  | CCX a b c =>
      intro hb f q hq
      obtain ⟨_, _, hc⟩ := hb
      simp only [Gate.applyNat_CCX]
      exact update_neq _ _ _ _ (by omega)
  | seq g₁ g₂ ih₁ ih₂ =>
      intro hb f q hq
      obtain ⟨hb₁, hb₂⟩ := hb
      show Gate.applyNat g₂ (Gate.applyNat g₁ f) q = f q
      rw [ih₂ hb₂ _ q hq, ih₁ hb₁ f q hq]

private theorem egateGeFrame (B : Nat) :
    ∀ (eg : EGate), EGate.boundedBy B eg → ∀ (f : Nat → Bool) (q : Nat), B ≤ q →
      EGate.applyNat eg f q = f q := by
  intro eg
  induction eg with
  | base g => intro hb f q hq; exact gateGeFrame B g hb f q hq
  | mz p =>
      intro hb f q hq
      have hp : p < B := hb
      show Function.update f p false q = f q
      exact Function.update_of_ne (by omega) _ _
  | seq a b iha ihb =>
      intro hb f q hq
      obtain ⟨hba, hbb⟩ := hb
      show EGate.applyNat b (EGate.applyNat a f) q = f q
      rw [ihb hbb _ q hq, iha hba f q hq]

/-============================================================================
  PART 1 -- The post-LOAD state on the adder block (re-derived helper).
  The load `gidneyLookupLoad w n T` on a clean input equals `adder_input_F (n+2)
  (T v) s` on every adder-block position -- exactly the internal `hA` of
  `gidneyLookupAddStep_target_val`.
============================================================================-/

/-- The load produces `adder_input_F (n+2) (T v) s` on the adder block.  (Standalone
    copy of the internal `hA` from `gidneyLookupAddStep_target_val`.) -/
theorem gidneyLookupLoad_block (w n v s : Nat) (T : Nat → Nat) (f : Nat → Bool)
    (hw : 0 < w) (hv : v < 2 ^ w)
    (hblock : ∀ q, q < adder_n_qubits (n + 2) → f q = adder_input_F (n + 2) 0 s q)
    (hctrl : f (gLookCtrl w n) = true)
    (haddr : ∀ i, i < w → f (gLookAddr n i) = v.testBit i)
    (hanc : ∀ i, i < w → f (gLookAnc w n i) = false) :
    ∀ q, q < adder_n_qubits (n + 2) →
      EGate.applyNat (gidneyLookupLoad w n T) f q = adder_input_F (n + 2) (T v) s q := by
  -- the address register decodes to `v`
  have hdec : decodeReg (gLookAddr n) w f = v := by
    rw [FormalRV.Shor.WindowedCircuit.decodeReg_eq_mod_of_testBit (gLookAddr n) w v f haddr,
      Nat.mod_eq_of_lt hv]
  -- disjointness side-conditions for the selection lemma
  have hpos_inj : ∀ j k, j < n + 2 → k < n + 2 → read_idx j = read_idx k → j = k := by
    intro j k _ _ h; simp only [read_idx] at h; omega
  have hc_inj : ∀ i i', gLookAnc w n i = gLookAnc w n i' → i = i' := by
    intro i i' h; simp only [gLookAnc] at h; omega
  have h_anc_out : ∀ i j, i < w → j < n + 2 → gLookAnc w n i ≠ read_idx j := by
    intro i j _ hj; simp only [gLookAnc, read_idx, adder_n_qubits]; omega
  have h_anc_addr : ∀ i i', i < w → i' < w → gLookAnc w n i ≠ gLookAddr n i' := by
    intro i i' _ hi'; simp only [gLookAnc, gLookAddr]; omega
  have h_addr_out : ∀ i j, i < w → j < n + 2 → gLookAddr n i ≠ read_idx j := by
    intro i j _ hj; simp only [gLookAddr, read_idx, adder_n_qubits]; omega
  have h_ctrl_out : ∀ j, j < n + 2 → gLookCtrl w n ≠ read_idx j := by
    intro j hj; simp only [gLookCtrl, read_idx, adder_n_qubits]; omega
  have h_ctrl_anc : ∀ i, i < w → gLookCtrl w n ≠ gLookAnc w n i := by
    intro i hi; simp only [gLookCtrl, gLookAnc]; omega
  have hsel := unaryQROMPos_selects_word (gLookAddr n) (gLookAnc w n) read_idx (n + 2) T
    hpos_inj hc_inj w (gLookCtrl w n) 0 f h_anc_out h_anc_addr h_addr_out h_ctrl_out h_ctrl_anc hanc
  intro q hq
  unfold gidneyLookupLoad
  by_cases hr : ∃ j, j < n + 2 ∧ q = read_idx j
  · obtain ⟨j, hj, rfl⟩ := hr
    have hfr : f (read_idx j) = false := by
      rw [hblock (read_idx j) hq]
      unfold adder_input_F read_idx
      rw [show (3 * j) % 3 = 0 from by omega, show (3 * j) / 3 = j from by omega]
      simp [Nat.zero_testBit]
    have hrhs : adder_input_F (n + 2) (T v) s (read_idx j) = (T v).testBit j := by
      unfold adder_input_F read_idx
      rw [show (3 * j) % 3 = 0 from by omega, show (3 * j) / 3 = j from by omega]
      simp [hj]
    rw [hsel j hj, hctrl, Bool.true_and, Nat.zero_add, hdec, hfr, Bool.false_xor, hrhs]
  · push Not at hr
    rw [unaryQROMPos_frame (gLookAddr n) (gLookAnc w n) read_idx (n + 2) T w (gLookCtrl w n) 0 f q
          hr (fun i _ => by simp only [gLookAnc]; omega),
        hblock q hq]
    exact adder_input_F_read_indep (n + 2) 0 (T v) s q hr

/-============================================================================
  PART 2 -- The full returns-clean of the step, position by position.
============================================================================-/

/-- **★ PER-BIT TARGET VALUE.**  Each target bit of the step output is the faithful
    sum bit `(s + T v).testBit i`.  (The `hbits` internal to
    `gidneyLookupAddStep_target_val`, promoted to a standalone theorem.) -/
theorem gidneyLookupAddStep_target_bit (w n v s : Nat) (T : Nat → Nat) (f : Nat → Bool)
    (hw : 0 < w) (hv : v < 2 ^ w) (hs : s < 2 ^ (n + 2)) (hTv : T v < 2 ^ (n + 2))
    (hblock : ∀ q, q < adder_n_qubits (n + 2) → f q = adder_input_F (n + 2) 0 s q)
    (hctrl : f (gLookCtrl w n) = true)
    (haddr : ∀ i, i < w → f (gLookAddr n i) = v.testBit i)
    (hanc : ∀ i, i < w → f (gLookAnc w n i) = false) :
    ∀ i, i < n + 2 →
      EGate.applyNat (gidneyLookupAddStep w n T) f (target_idx i) = (s + T v).testBit i := by
  have hA := gidneyLookupLoad_block w n v s T f hw hv hblock hctrl haddr hanc
  intro i hi
  have htidx : target_idx i < adder_n_qubits (n + 2) := by
    simp only [target_idx, adder_n_qubits]; omega
  have hmz : EGate.applyNat (gidneyLookupAddStep w n T) f (target_idx i)
      = EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
          (EGate.applyNat (gidneyLookupLoad w n T) f) (target_idx i) := by
    show EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
        (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
          (EGate.applyNat (gidneyLookupLoad w n T) f)) (target_idx i)
      = EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
          (EGate.applyNat (gidneyLookupLoad w n T) f) (target_idx i)
    apply applyNat_mzList_preserves
    intro hmem
    obtain ⟨j, _, hjeq⟩ := List.mem_map.mp hmem
    simp only [target_idx, read_idx] at hjeq; omega
  rw [hmz,
      EGate.applyNat_congr_lt (adder_n_qubits (n + 2)) (gidneyAdderMeasured (n + 2) 0)
        (gidneyAdderMeasured_boundedBy n 0) (EGate.applyNat (gidneyLookupLoad w n T) f)
        (adder_input_F (n + 2) (T v) s) hA (target_idx i) htidx,
      (gidneyAdderMeasured_correct n (T v) s 0 hTv hs i hi).1, adder_sum_bit_classical,
      Nat.add_comm (T v) s]

/-- **★ READ REGISTER CLEAN.**  Every read position comes back `false` -- the final
    `mz`-clear zeroes each `read_idx`. -/
theorem gidneyLookupAddStep_read_clean (w n : Nat) (T : Nat → Nat) (f : Nat → Bool) :
    ∀ j, j < n + 2 →
      EGate.applyNat (gidneyLookupAddStep w n T) f (read_idx j) = false := by
  intro j hj
  show EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
        (EGate.applyNat (gidneyLookupLoad w n T) f)) (read_idx j) = false
  apply applyNat_mzList_clears
  apply List.mem_map.mpr
  exact ⟨j, List.mem_range.mpr hj, rfl⟩

/-- **★ CARRY REGISTER CLEAN.**  Every carry ancilla comes back `false` -- the
    measured adder releases them; the `mz`-clear preserves them (carry ∉ read). -/
theorem gidneyLookupAddStep_carry_clean (w n v s : Nat) (T : Nat → Nat) (f : Nat → Bool)
    (hw : 0 < w) (hv : v < 2 ^ w) (hs : s < 2 ^ (n + 2)) (hTv : T v < 2 ^ (n + 2))
    (hblock : ∀ q, q < adder_n_qubits (n + 2) → f q = adder_input_F (n + 2) 0 s q)
    (hctrl : f (gLookCtrl w n) = true)
    (haddr : ∀ i, i < w → f (gLookAddr n i) = v.testBit i)
    (hanc : ∀ i, i < w → f (gLookAnc w n i) = false) :
    ∀ i, i < n + 2 →
      EGate.applyNat (gidneyLookupAddStep w n T) f (carry_idx i) = false := by
  have hA := gidneyLookupLoad_block w n v s T f hw hv hblock hctrl haddr hanc
  intro i hi
  have hcidx : carry_idx i < adder_n_qubits (n + 2) := by
    simp only [carry_idx, adder_n_qubits]; omega
  have hmz : EGate.applyNat (gidneyLookupAddStep w n T) f (carry_idx i)
      = EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
          (EGate.applyNat (gidneyLookupLoad w n T) f) (carry_idx i) := by
    show EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
        (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
          (EGate.applyNat (gidneyLookupLoad w n T) f)) (carry_idx i)
      = EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
          (EGate.applyNat (gidneyLookupLoad w n T) f) (carry_idx i)
    apply applyNat_mzList_preserves
    intro hmem
    obtain ⟨j, _, hjeq⟩ := List.mem_map.mp hmem
    simp only [carry_idx, read_idx] at hjeq; omega
  rw [hmz,
      EGate.applyNat_congr_lt (adder_n_qubits (n + 2)) (gidneyAdderMeasured (n + 2) 0)
        (gidneyAdderMeasured_boundedBy n 0) (EGate.applyNat (gidneyLookupLoad w n T) f)
        (adder_input_F (n + 2) (T v) s) hA (carry_idx i) hcidx]
  exact (gidneyAdderMeasured_correct n (T v) s 0 hTv hs i hi).2

/-- **★ HIGH FRAME.**  Every index at or above the adder block that is NOT a lookup
    AND-ancilla is UNTOUCHED: load frame (address/control/ancilla not on the word,
    not below) + adder high-frame + `mz` preserve.  In particular the address and
    control registers are preserved. -/
theorem gidneyLookupAddStep_frame_high (w n : Nat) (T : Nat → Nat) (f : Nat → Bool)
    (p : Nat) (hp : adder_n_qubits (n + 2) ≤ p)
    (hpanc : ∀ i, i < w → p ≠ gLookAnc w n i) :
    EGate.applyNat (gidneyLookupAddStep w n T) f p = f p := by
  show EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
        (EGate.applyNat (gidneyLookupLoad w n T) f)) p = f p
  rw [applyNat_mzList_preserves]
  · rw [egateGeFrame (adder_n_qubits (n + 2)) (gidneyAdderMeasured (n + 2) 0)
        (gidneyAdderMeasured_boundedBy n 0) _ p hp]
    unfold gidneyLookupLoad
    apply unaryQROMPos_frame
    · intro j hj; simp only [read_idx, adder_n_qubits] at hp ⊢; omega
    · intro i hi; exact hpanc i hi
  · intro hmem
    obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hj
    simp only [read_idx, adder_n_qubits] at hp hjeq; omega

/-- **★ ANCILLA CLEAN.**  Every lookup AND-ancilla comes back `false` -- the Babbush
    merged-AND `mz`-uncompute; the adder high-frame + `mz`-clear preserve them. -/
theorem gidneyLookupAddStep_anc_clean (w n : Nat) (T : Nat → Nat) (f : Nat → Bool) :
    ∀ i, i < w →
      EGate.applyNat (gidneyLookupAddStep w n T) f (gLookAnc w n i) = false := by
  have hc_inj : ∀ i i', gLookAnc w n i = gLookAnc w n i' → i = i' := by
    intro i i' h; simp only [gLookAnc] at h; omega
  intro i hi
  have hge : adder_n_qubits (n + 2) ≤ gLookAnc w n i := by
    simp only [gLookAnc]; omega
  show EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
        (EGate.applyNat (gidneyLookupLoad w n T) f)) (gLookAnc w n i) = false
  rw [applyNat_mzList_preserves]
  · rw [egateGeFrame (adder_n_qubits (n + 2)) (gidneyAdderMeasured (n + 2) 0)
        (gidneyAdderMeasured_boundedBy n 0) _ (gLookAnc w n i) hge]
    show EGate.applyNat (unaryQROMPos (gLookAddr n) (gLookAnc w n) read_idx (n + 2) T w
        (gLookCtrl w n) 0) f (gLookAnc w n i) = false
    exact unaryQROMPos_anc_cleared (gLookAddr n) (gLookAnc w n) read_idx (n + 2) T hc_inj
      w (gLookCtrl w n) 0 f i hi
  · intro hmem
    obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hj
    simp only [read_idx, gLookAnc, adder_n_qubits] at hjeq; omega

/-============================================================================
  PART 3 -- The clean-state loop invariant, and its one-step preservation.
============================================================================-/

/-- The clean Gidney-layout invariant for one loop1 body: the adder block equals
    `adder_input_F (n+2) 0 s` (accumulator `s` in the target register, read/carry
    clean), the root control is set, the address register holds `v`, and the lookup
    AND-ancillas are clean. -/
def LoopStepInv (w n v s : Nat) (f : Nat → Bool) : Prop :=
  (∀ q, q < adder_n_qubits (n + 2) → f q = adder_input_F (n + 2) 0 s q)
  ∧ f (gLookCtrl w n) = true
  ∧ (∀ i, i < w → f (gLookAddr n i) = v.testBit i)
  ∧ (∀ i, i < w → f (gLookAnc w n i) = false)

/-- **★ ONE-STEP PRESERVATION.**  From a clean encoded input with reduced
    accumulator `s < 2^(n+2)`, ONE measured lookup-add step advances the accumulator
    to `(s + T v) % 2^(n+2)` (still reduced) AND re-establishes the clean invariant:
    the target holds the reduced sum, read/carry come back clean, the address and
    control are untouched, and the ancillas come back clean.  This is the FULL
    returns-clean (S1 of `RealModexpFold`). -/
theorem LoopStepInv_step (w n v : Nat) (T : Nat → Nat)
    (hw : 0 < w) (hv : v < 2 ^ w) (hTv : T v < 2 ^ (n + 2)) :
    ∀ s f, s < 2 ^ (n + 2) → LoopStepInv w n v s f →
      LoopStepInv w n v ((s + T v) % 2 ^ (n + 2))
          (EGate.applyNat (gidneyLookupAddStep w n T) f)
        ∧ ((s + T v) % 2 ^ (n + 2)) < 2 ^ (n + 2) := by
  intro s f hs hInv
  obtain ⟨hblock, hctrl, haddr, hanc⟩ := hInv
  have hpow : 0 < 2 ^ (n + 2) := by positivity
  have hmod : (s + T v) % 2 ^ (n + 2) < 2 ^ (n + 2) := Nat.mod_lt _ hpow
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hmod⟩
  · -- adder block re-encodes `adder_input_F (n+2) 0 ((s + T v) % 2^(n+2))`.
    intro q hq
    have hqtot : q < 3 * (n + 2) + 2 := by simpa only [adder_n_qubits] using hq
    by_cases hqreg : q < 3 * (n + 2)
    · -- REGISTER positions (`q < 3*(n+2)`): read / target / carry all with `q/3 < n+2`.
      have hqlt : q / 3 < n + 2 := by omega
      rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 from by omega) with h | h | h
      · -- read position: value clean = false; RHS read bit of addend 0 = false
        have hqr : q = read_idx (q / 3) := by simp only [read_idx]; omega
        rw [hqr, gidneyLookupAddStep_read_clean w n T f (q / 3) hqlt]
        unfold adder_input_F read_idx
        rw [show (3 * (q / 3)) % 3 = 0 from by omega, show (3 * (q / 3)) / 3 = q / 3 from by omega]
        simp [Nat.zero_testBit]
      · -- target position: sum bit
        have hqt : q = target_idx (q / 3) := by simp only [target_idx]; omega
        rw [hqt, gidneyLookupAddStep_target_bit w n v s T f hw hv hs hTv hblock hctrl haddr hanc
          (q / 3) hqlt]
        unfold adder_input_F target_idx
        rw [show (3 * (q / 3) + 1) % 3 = 1 from by omega,
            show (3 * (q / 3) + 1) / 3 = q / 3 from by omega]
        simp only [hqlt, decide_true, Bool.true_and]
        rw [Nat.testBit_mod_two_pow]
        simp only [hqlt, decide_true, Bool.true_and]
      · -- carry position: value clean = false; RHS carry = false
        have hqc : q = carry_idx (q / 3) := by simp only [carry_idx]; omega
        rw [hqc, gidneyLookupAddStep_carry_clean w n v s T f hw hv hs hTv hblock hctrl haddr hanc
          (q / 3) hqlt]
        unfold adder_input_F carry_idx
        rw [show (3 * (q / 3) + 2) % 3 = 2 from by omega]
    · -- SLACK positions `3*(n+2) ≤ q < 3*(n+2)+2` (the adder's two untouched ancillas):
      -- FRAMED by the whole step, and `adder_input_F` there is `false` for any accumulator.
      have hqge : 3 * (n + 2) ≤ q := by omega
      -- the step frames q: mz preserves, adder (tight bound) frames, load frames.
      have hframe : EGate.applyNat (gidneyLookupAddStep w n T) f q = f q := by
        show EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
            (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
              (EGate.applyNat (gidneyLookupLoad w n T) f)) q = f q
        rw [applyNat_mzList_preserves]
        · rw [egateGeFrame (3 * (n + 2)) (gidneyAdderMeasured (n + 2) 0)
              (gidneyAdderMeasured_boundedBy_tight n 0) _ q hqge]
          unfold gidneyLookupLoad
          apply unaryQROMPos_frame
          · intro j hj; simp only [read_idx]; omega
          · intro i hi; simp only [gLookAnc, adder_n_qubits]; omega
        · intro hmem
          obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hmem
          rw [List.mem_range] at hj
          simp only [read_idx] at hjeq; omega
      rw [hframe, hblock q hq]
      -- both sides are the slack-position value = false
      have hslack : ∀ (m : Nat), adder_input_F (n + 2) 0 m q = false := by
        intro m
        rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 from by omega) with h | h | h
        · unfold adder_input_F
          rw [h]
          have : ¬ q / 3 < n + 2 := by omega
          simp [this]
        · unfold adder_input_F
          rw [h]
          have : ¬ q / 3 < n + 2 := by omega
          simp [this]
        · unfold adder_input_F; rw [h]
      rw [hslack s, hslack ((s + T v) % 2 ^ (n + 2))]
  · -- control untouched
    have hge : adder_n_qubits (n + 2) ≤ gLookCtrl w n := by simp only [gLookCtrl]; omega
    rw [gidneyLookupAddStep_frame_high w n T f (gLookCtrl w n) hge
      (fun i hi => by simp only [gLookCtrl, gLookAnc]; omega)]
    exact hctrl
  · -- address untouched
    intro i hi
    have hge : adder_n_qubits (n + 2) ≤ gLookAddr n i := by simp only [gLookAddr]; omega
    rw [gidneyLookupAddStep_frame_high w n T f (gLookAddr n i) hge
      (fun i' _ => by simp only [gLookAddr, gLookAnc]; omega)]
    exact haddr i hi
  · -- ancillas clean
    intro i hi
    exact gidneyLookupAddStep_anc_clean w n T f i hi

/-============================================================================
  PART 4 -- The UNCONDITIONAL loop1 fold (S1 discharged).
============================================================================-/

/-- **★ UNCONDITIONAL loop1 ROW accumulation.**  With ONLY the per-window table
    bound `Tfam k v < 2^32`, the whole value-correct loop1 row `rowLoop1V` maps every
    clean encoded input (accumulator `s < 2^32`, address = `v`, control set, ancillas
    clean) to a clean encoded state whose accumulator holds
    `(s + Sum_{k} Tfam_k[v]) mod 2^32`.  NO per-step hypothesis -- the returns-clean
    (S1) is proven, not assumed. -/
theorem rowLoop1V_accumulates_uncond
    (Tfam : Nat → Nat → Nat) (v : Nat)
    (hv : v < 2 ^ rsa2048_w1)
    (hbound : ∀ k, Tfam k v < 2 ^ 32) :
    ∀ s f, s < 2 ^ 32 → LoopStepInv rsa2048_w1 30 v s f →
      LoopStepInv rsa2048_w1 30 v
          ((s + (Finset.range ((rsa2048_P_actual + 1) * rsa2048_W1)).sum (fun k => Tfam k v))
            % 2 ^ 32)
          (EGate.applyNat (rowLoop1V Tfam) f) := by
  intro s f hs hInv
  -- The bundled invariant `Inv s f := LoopStepInv ... s f ∧ s < 2^32`.
  have hbridge := accumulating_fold_bridge
    (fun s' f' => LoopStepInv rsa2048_w1 30 v s' f' ∧ s' < 2 ^ 32)
    (fun k => gidneyLookupAddStep rsa2048_w1 30 (Tfam k))
    (fun k => Tfam k v) (2 ^ 32)
    (fun _ _ h => h.2)
    (by
      intro k s' f' h
      have hstep := LoopStepInv_step rsa2048_w1 30 v (Tfam k) (by decide) hv (hbound k) s' f'
        h.2 h.1
      -- n+2 = 32
      have h32 : (30 : Nat) + 2 = 32 := by norm_num
      rw [h32] at hstep
      exact ⟨hstep.1, hstep.2⟩)
    ((rsa2048_P_actual + 1) * rsa2048_W1) s f ⟨hInv, hs⟩
  unfold rowLoop1V
  exact hbridge.1

/-============================================================================
  PART 5 -- Non-vacuity: the clean invariant is satisfiable.
============================================================================-/

/-- Non-vacuity of `LoopStepInv`: the literal clean Gidney-layout encoding of an
    accumulator `s` (adder block `= adder_input_F (n+2) 0 s`, control set, address
    `= v`, ancillas clean) satisfies the invariant.  So the fold hypotheses are not
    vacuous. -/
theorem LoopStepInv_witness (w n v s : Nat) :
    LoopStepInv w n v s
      (fun q =>
        if q < adder_n_qubits (n + 2) then adder_input_F (n + 2) 0 s q
        else if q = gLookCtrl w n then true
        else if ∃ i, i < w ∧ q = gLookAddr n i then v.testBit ((q - adder_n_qubits (n + 2)))
        else false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq; dsimp only; rw [if_pos hq]
  · -- control: q = gLookCtrl, not below block (2*w vs nothing), not an address
    have hge : ¬ gLookCtrl w n < adder_n_qubits (n + 2) := by simp only [gLookCtrl]; omega
    dsimp only; rw [if_neg hge, if_pos rfl]
  · -- address bit i
    intro i hi
    have hge : ¬ gLookAddr n i < adder_n_qubits (n + 2) := by simp only [gLookAddr]; omega
    have hne : gLookAddr n i ≠ gLookCtrl w n := by simp only [gLookAddr, gLookCtrl]; omega
    have hex : ∃ i', i' < w ∧ gLookAddr n i = gLookAddr n i' := ⟨i, hi, rfl⟩
    dsimp only; rw [if_neg hge, if_neg hne, if_pos hex]
    congr 1
    simp only [gLookAddr]; omega
  · -- ancilla clean = false
    intro i hi
    have hge : ¬ gLookAnc w n i < adder_n_qubits (n + 2) := by simp only [gLookAnc]; omega
    have hnec : gLookAnc w n i ≠ gLookCtrl w n := by simp only [gLookAnc, gLookCtrl]; omega
    have hnaddr : ¬ ∃ i', i' < w ∧ gLookAnc w n i = gLookAddr n i' := by
      push Not
      intro i' hi'; simp only [gLookAnc, gLookAddr]; omega
    dsimp only; rw [if_neg hge, if_neg hnec, if_neg hnaddr]

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1.gidneyLookupLoad_block
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1.gidneyLookupAddStep_target_bit
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1.gidneyLookupAddStep_read_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1.gidneyLookupAddStep_carry_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1.gidneyLookupAddStep_frame_high
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1.gidneyLookupAddStep_anc_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1.LoopStepInv_step
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1.rowLoop1V_accumulates_uncond
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1.LoopStepInv_witness

end FormalRV.Audit.Gidney2025.RealModexpLoop1
