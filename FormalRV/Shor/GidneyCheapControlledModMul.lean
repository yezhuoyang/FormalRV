/-
  FormalRV.Shor.GidneyCheapControlledModMul — the SOURCE-register CONTROLLED measured Gidney
  keystone modular register-adder, with SEMANTIC value laws (control-true / control-false) and
  resource counts, reusing the existing measured-adder infrastructure (nothing rebuilt).
  ════════════════════════════════════════════════════════════════════════════════════════════

  `gidneyAdderMeasuredControlled` does NOT control an already-loaded read register — it expects the
  addend in a DEDICATED SOURCE register `srcA_idx ctrl i = ctrl + 1 + i`, with `read_idx` clean, and
  the control bit at qubit `ctrl`.  Its mask `ctrlMaskRead ctrl` copies the source word into the clean
  read register under the control (`ctrlMaskRead_eq_adder_input`).  So the controlled keystone is

      cGidneyModAddRegMeasured bits p ctrl  =  ctrlMaskRead ctrl (bits+1) ; gidneyModAddRegMeasured bits p

  — the mask, then the EXISTING keystone `gidneyModAddRegMeasured`.  On the source input
  `ctrlAdder_input_F (bits+1) biased x ctrl cval` (biased addend `biased = 2^(bits+1)−(p−b)` in the
  source register, read clean, target `x`), with the control STRICTLY ABOVE the flag ancilla
  (`adder_n_qubits (bits+1) + 1 ≤ ctrl`):
    • cval = 1  ⟹  target `(x + b) % p`  (reuse `gidneyModAddRegMeasured_correct`);
    • cval = 0  ⟹  target `x`            (reuse the read-`0` identity below).
  Both leave read/carry/flag clean.

  This file proves: the mask-then-keystone normalization (`rfl`); the read-`0` identity for
  `gidneyModAddRegMeasured` (a direct adaptation of `gidneyModAddRegMeasured_correct` with biased
  addend `0` — no fixup, since `x < 2^bits`); the control-true and control-false value laws; and the
  T/Toffoli counts (reusing `tcount_gidneyModAddRegMeasured` + `tcount_ctrlMaskRead`).

  NOT built here (see `cGcStep` plan): the whole controlled window step / multiplier / QPE stage.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Arithmetic.ModularAdder.GidneyModAddReg
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderCorrectness
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderResource
import FormalRV.Shor.GidneyCheapModMul
import FormalRV.Verifier

namespace FormalRV.Shor.GidneyCheapControlledModMul

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Arithmetic.ModularAdder.GidneyModAddReg
open FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup
open FormalRV.Shor.GidneyRunwayMul
open FormalRV.Shor.GidneyCheapModMul (tcount_gidneyModAddRegMeasured)

/-! ## §1. The mask-then-keystone controlled modular adder (Task 2: exact reuse). -/

/-- **The SOURCE-register CONTROLLED keystone measured modular register-adder** — the mask
    `ctrlMaskRead ctrl (bits+1)` (copies the source word into the clean read register under the
    control) followed by the EXISTING keystone `gidneyModAddRegMeasured bits p`.  Input format is
    `ctrlAdder_input_F` (biased addend in `srcA_idx ctrl i`, read clean, target `x`, control bit at
    `ctrl` strictly above the flag).  We do NOT rebuild the measured adder or keystone. -/
def cGidneyModAddRegMeasured (bits p ctrl : Nat) : EGate :=
  EGate.seq (EGate.base (ctrlMaskRead ctrl (bits + 1))) (gidneyModAddRegMeasured bits p)

/-- **Normalization (Task 2): `rfl`.**  `cGidneyModAddRegMeasured` IS mask-then-existing-keystone. -/
theorem cGidneyModAddRegMeasured_eq_mask_then_modAdd (bits p ctrl : Nat) :
    cGidneyModAddRegMeasured bits p ctrl
      = EGate.seq (EGate.base (ctrlMaskRead ctrl (bits + 1))) (gidneyModAddRegMeasured bits p) := rfl

/-- Basis action: apply the mask, then the keystone (`rfl`). -/
theorem cGidneyModAddRegMeasured_applyNat (bits p ctrl : Nat) (f : Nat → Bool) (q : Nat) :
    EGate.applyNat (cGidneyModAddRegMeasured bits p ctrl) f q
      = EGate.applyNat (gidneyModAddRegMeasured bits p)
          (Gate.applyNat (ctrlMaskRead ctrl (bits + 1)) f) q := rfl

/-! ## §2. The read-`0` identity for `gidneyModAddRegMeasured` (Task 3). -/

/-- **★ READ-ZERO IDENTITY ★** — `gidneyModAddRegMeasured bits p` on the clean input
    `adder_input_F (bits+1) 0 x` (read `0`, target `x`, `x < p ≤ 2^bits`) leaves the target `x`:
    the front add adds `0`, the overflow flag `Q` stays `0` (since `x < 2^bits`), so the conditional
    `+p` does nothing.  Low target bits are `x.testBit i`, the top target/underflow bit and the flag
    are `false`, and read/carry are clean.  NOT covered by `gidneyModAddRegMeasured_correct` (whose
    bias `0` would need `b = p − 2^(bits+1) < 0`); proved by adapting its proof with biased addend `0`.
    (`0 < p` is NOT needed here — it follows from `x < p`; the overflow flag never fires.) -/
theorem gidneyModAddRegMeasured_read_zero (bits p x : Nat) (hbits : 1 ≤ bits)
    (hpH : p ≤ 2 ^ bits) (hx : x < p) :
    gidney_target_val bits
        (EGate.applyNat (gidneyModAddRegMeasured bits p) (adder_input_F (bits + 1) 0 x)) = x
    ∧ (∀ i, i < bits → EGate.applyNat (gidneyModAddRegMeasured bits p)
        (adder_input_F (bits + 1) 0 x) (target_idx i) = x.testBit i)
    ∧ EGate.applyNat (gidneyModAddRegMeasured bits p)
        (adder_input_F (bits + 1) 0 x) (target_idx bits) = false
    ∧ EGate.applyNat (gidneyModAddRegMeasured bits p)
        (adder_input_F (bits + 1) 0 x) (adder_n_qubits (bits + 1)) = false
    ∧ (∀ i, i < bits + 1 → EGate.applyNat (gidneyModAddRegMeasured bits p)
        (adder_input_F (bits + 1) 0 x) (read_idx i) = false)
    ∧ (∀ i, i < bits + 1 → EGate.applyNat (gidneyModAddRegMeasured bits p)
        (adder_input_F (bits + 1) 0 x) (carry_idx i) = false) := by
  obtain ⟨n, rfl⟩ : ∃ n, bits = n + 1 := ⟨bits - 1, by omega⟩
  set W := n + 2 with hW
  set H := 2 ^ (n + 1) with hH
  set flagIdx := adder_n_qubits W with hflagIdx
  have hxlt : x < 2 ^ W := by
    rw [hW]; calc x < p := hx
      _ ≤ 2 ^ (n + 1) := hpH
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hplt : p < 2 ^ W := by
    rw [hW]; calc p ≤ 2 ^ (n + 1) := hpH
      _ < 2 ^ (n + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hxH : x < H := by rw [hH]; exact lt_of_lt_of_le hx hpH
  set v1 := (x + 0) % 2 ^ W with hv1def
  have hv1_eq : v1 = x := by rw [hv1def, Nat.add_zero, Nat.mod_eq_of_lt hxlt]
  have hv1lt : v1 < 2 ^ W := by rw [hv1_eq]; exact hxlt
  have hflag_ge : adder_n_qubits W ≤ flagIdx := le_of_eq hflagIdx.symm
  -- ===== FRONT stage A : add read (= 0) into target =====
  set sA := EGate.applyNat (gidneyAdderMeasured W 0) (adder_input_F W 0 x) with hsA
  have hsA_tgt : ∀ i, i < W → sA (target_idx i) = v1.testBit i := by
    intro i hi
    rw [hsA, (gidneyAdderMeasured_correct n 0 x 0 (by exact Nat.two_pow_pos _) hxlt i hi).1,
        adder_sum_bit_classical, hv1_eq, Nat.zero_add]
  have hsA_carry : ∀ i, i < W → sA (carry_idx i) = false := fun i hi => by
    rw [hsA]; exact (gidneyAdderMeasured_correct n 0 x 0 (by exact Nat.two_pow_pos _) hxlt i hi).2
  have hsA_ge : ∀ q, 3 * W ≤ q → sA q = adder_input_F W 0 x q := by
    intro q hq
    rw [hsA]
    exact FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.EGate_boundedBy_preserves_ge (3 * W)
      (gidneyAdderMeasured W 0) (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_boundedBy_tight n 0)
      (adder_input_F W 0 x) q hq
  -- ===== FRONT stage B : measure-clear the read register =====
  set s1 := EGate.applyNat (mzList ((List.range W).map read_idx)) sA with hs1
  have notin_read : ∀ q : Nat, (∀ i, i < W → q ≠ read_idx i) → q ∉ (List.range W).map read_idx := by
    intro q hq hmem
    obtain ⟨i, hir, hqi⟩ := List.mem_map.mp hmem
    exact hq i (List.mem_range.mp hir) hqi.symm
  have hs1_block : ∀ q, q < adder_n_qubits W → s1 q = adder_input_F W 0 v1 q := by
    intro q hq
    have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases h3 with h | h | h
    · have hqr : q = read_idx (q / 3) := by simp only [read_idx]; omega
      by_cases hjW : q / 3 < W
      · rw [hqr, hs1, applyNat_mzList_clears _ sA
              (List.mem_map.mpr ⟨q / 3, List.mem_range.mpr hjW, rfl⟩), adder_input_F_at_read]; simp
      · have hjeq : q / 3 = W := by simp only [adder_n_qubits] at hq; omega
        rw [hqr, hs1, applyNat_mzList_preserves _ sA
              (notin_read _ (fun i hi => by simp only [read_idx]; omega)),
            hsA_ge _ (by rw [hjeq]; simp only [read_idx]; omega),
            adder_input_F_at_read, adder_input_F_at_read]
    · have hqt : q = target_idx (q / 3) := by simp only [target_idx]; omega
      by_cases hjW : q / 3 < W
      · rw [hqt, hs1, applyNat_mzList_preserves _ sA
              (notin_read _ (fun i _ => by simp only [target_idx, read_idx]; omega)),
            hsA_tgt _ hjW, adder_input_F_at_target, decide_eq_true hjW, Bool.true_and]
      · have hjeq : q / 3 = W := by simp only [adder_n_qubits] at hq; omega
        rw [hqt, hs1, applyNat_mzList_preserves _ sA
              (notin_read _ (fun i _ => by simp only [target_idx, read_idx]; omega)),
            hsA_ge _ (by rw [hjeq]; simp only [target_idx]; omega),
            adder_input_F_at_target, adder_input_F_at_target]; simp [hjeq]
    · have hqc : q = carry_idx (q / 3) := by simp only [carry_idx]; omega
      have hjW : q / 3 < W := by simp only [adder_n_qubits] at hq; omega
      rw [hqc, hs1, applyNat_mzList_preserves _ sA
            (notin_read _ (fun i _ => by simp only [carry_idx, read_idx]; omega)),
          hsA_carry _ hjW, adder_input_F_at_carry]
  have hs1_tgt : ∀ i, i < W → s1 (target_idx i) = v1.testBit i := by
    intro i hi
    rw [hs1, applyNat_mzList_preserves _ sA
          (notin_read _ (fun j _ => by simp only [target_idx, read_idx]; omega)), hsA_tgt i hi]
  have hs1_flag : s1 flagIdx = false := by
    rw [hs1, applyNat_mzList_preserves _ sA
          (notin_read _ (fun i hi => by rw [hflagIdx]; simp only [read_idx, adder_n_qubits]; omega)),
        hsA_ge _ (by rw [hflagIdx]; simp only [adder_n_qubits]; omega)]
    simp only [adder_input_F, flagIdx, adder_n_qubits, show (3 * W + 2) % 3 = 2 by omega]
  -- ===== stage 2 : copy Q into the flag =====
  set s2 := Gate.applyNat (Gate.CX (target_idx (n + 1)) flagIdx) s1 with hs2
  have htgt_ne_flag : target_idx (n + 1) ≠ flagIdx := by
    rw [hflagIdx]; simp only [target_idx, adder_n_qubits]; omega
  have hs2_flag : s2 flagIdx = decide (H ≤ v1) := by
    rw [hs2, Gate.applyNat_CX, update_eq, hs1_flag, Bool.false_xor, hs1_tgt (n + 1) (by omega)]
    exact testBit_top_eq_threshold (n + 1) v1 (by rw [← hW]; exact hv1lt)
  have hs2_flag_false : s2 flagIdx = false := by
    rw [hs2_flag, hv1_eq]; exact decide_eq_false (by omega)
  have hs2_block : ∀ q, q < adder_n_qubits W → s2 q = adder_input_F W 0 v1 q := fun q hq => by
    rw [hs2, Gate.applyNat_CX, update_neq _ _ _ _ (by rw [hflagIdx]; omega)]; exact hs1_block q hq
  -- ===== stage 3 : conditional +p (does nothing, flag = 0) =====
  obtain ⟨hb3, _hb3flag⟩ := conditionalAddP_bundle n p v1 flagIdx s2 hflag_ge hs2_block hplt hv1lt
  set s3 := EGate.applyNat (conditionalAddP W flagIdx p) s2 with hs3
  have hcond0 : (if s2 flagIdx then p else 0) = 0 := by simp [hs2_flag_false]
  -- ===== stage 4 : measure-clear the flag ; assemble =====
  have hgate : EGate.applyNat (gidneyModAddRegMeasured (n + 1) p) (adder_input_F W 0 x)
        = Function.update s3 flagIdx false := by
    show Function.update
          (EGate.applyNat (conditionalAddP W flagIdx p)
            (Gate.applyNat (Gate.CX (target_idx (n + 1)) flagIdx)
              (EGate.applyNat (mzList ((List.range W).map read_idx))
                (EGate.applyNat (gidneyAdderMeasured W 0) (adder_input_F W 0 x)))))
          flagIdx false = _
    rw [hs3, hs2, hs1, hsA]
  have hflag_ne_tgt : ∀ i, i < n + 1 → flagIdx ≠ target_idx i := by
    intro i hi; rw [hflagIdx]; unfold target_idx adder_n_qubits; omega
  have hflag_ne_tgt2 : ∀ i, i < n + 2 → flagIdx ≠ target_idx i := by
    intro i hi; rw [hflagIdx]; simp only [target_idx, adder_n_qubits]; omega
  have hflag_ne_read : ∀ i, i < n + 2 → flagIdx ≠ read_idx i := by
    intro i hi; rw [hflagIdx]; simp only [read_idx, adder_n_qubits]; omega
  have hflag_ne_carry : ∀ i, i < n + 2 → flagIdx ≠ carry_idx i := by
    intro i hi; rw [hflagIdx]; simp only [carry_idx, adder_n_qubits]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgate]
    have hdecode : gidney_target_val (n + 1) (Function.update s3 flagIdx false) = x % 2 ^ (n + 1) := by
      apply gidney_target_val_low (n + 1) x
      intro i hi
      rw [Function.update_of_ne (hflag_ne_tgt i hi).symm, (hb3 i (by omega)).1, hcond0,
          Nat.add_zero, hv1_eq]
    rw [hdecode, Nat.mod_eq_of_lt (by rw [← hH]; exact hxH)]
  · intro i hi
    rw [hgate, Function.update_of_ne (hflag_ne_tgt2 i (by omega)).symm, (hb3 i (by omega)).1,
        hcond0, Nat.add_zero, hv1_eq]
  · rw [hgate, Function.update_of_ne htgt_ne_flag, (hb3 (n + 1) (by omega)).1, hcond0,
        Nat.add_zero, hv1_eq]
    exact Nat.testBit_lt_two_pow (by rw [← hH]; exact hxH)
  · rw [hgate, Function.update_self]
  · intro i hi
    rw [hgate, Function.update_of_ne (hflag_ne_read i hi).symm, (hb3 i hi).2.1]
  · intro i hi
    rw [hgate, Function.update_of_ne (hflag_ne_carry i hi).symm, (hb3 i hi).2.2]

/-! ## §3. The source-register controlled modular-add value laws (Task 4). -/

/-- The masked source input, on the whole keystone footprint `q < adder_n_qubits (bits+1) + 1`,
    equals `adder_input_F (bits+1) (if cval = 1 then biased else 0) x` — the block via
    `ctrlMaskRead_eq_adder_input`, the flag ancilla via `ctrlMaskRead_preserves_non_read` (both
    `false`).  This is the bridge from the source input to the plain keystone's input format. -/
private theorem mask_agree (n p b x ctrl cval : Nat)
    (hctrl : adder_n_qubits (n + 2) + 1 ≤ ctrl) :
    ∀ q, q < adder_n_qubits (n + 2) + 1 →
      Gate.applyNat (ctrlMaskRead ctrl (n + 2))
          (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl cval) q
        = adder_input_F (n + 2) (if cval = 1 then 2 ^ (n + 2) - (p - b) else 0) x q := by
  intro q hq
  by_cases hqb : q < adder_n_qubits (n + 2)
  · exact ctrlMaskRead_eq_adder_input n (2 ^ (n + 2) - (p - b)) x ctrl cval (by omega) q hqb
  · have hqf : q = adder_n_qubits (n + 2) := by omega
    rw [hqf, ctrlMaskRead_preserves_non_read ctrl (n + 2) _ (adder_n_qubits (n + 2))
          (fun j hj => by simp only [read_idx, adder_n_qubits]; omega)]
    have hflagfalse : ∀ A : Nat, adder_input_F (n + 2) A x (adder_n_qubits (n + 2)) = false := by
      intro A; simp only [adder_input_F, adder_n_qubits, show (3 * (n + 2) + 2) % 3 = 2 by omega]
    rw [hflagfalse]
    show ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl cval (adder_n_qubits (n + 2)) = false
    unfold ctrlAdder_input_F
    rw [if_neg (by simp only [adder_n_qubits] at hctrl ⊢; omega),
        if_neg (by simp only [adder_n_qubits] at hctrl ⊢; omega)]
    exact hflagfalse 0

/-- Transport: on the keystone footprint, the controlled keystone on the source input equals the
    plain keystone on `adder_input_F (bits+1) (if cval then biased else 0) x`. -/
private theorem cGidney_transport (n p b x ctrl cval : Nat)
    (hctrl : adder_n_qubits (n + 2) + 1 ≤ ctrl) :
    ∀ q, q < adder_n_qubits (n + 2) + 1 →
      EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
          (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl cval) q
        = EGate.applyNat (gidneyModAddRegMeasured (n + 1) p)
            (adder_input_F (n + 2) (if cval = 1 then 2 ^ (n + 2) - (p - b) else 0) x) q := by
  intro q hq
  rw [cGidneyModAddRegMeasured_applyNat]
  exact EGate.applyNat_congr_lt (adder_n_qubits (n + 2) + 1) (gidneyModAddRegMeasured (n + 1) p)
    (gidneyModAddRegMeasured_boundedBy n p) _ _ (mask_agree n p b x ctrl cval hctrl) q hq

/-- **★ CONTROL-TRUE value law ★** — `cval = 1`: the source-register controlled keystone computes
    `target := (x + b) % p`, with the top/flag/read/carry ancillas clean. -/
theorem cGidneyModAddRegMeasured_correct_true (n p b x ctrl : Nat)
    (hp : 0 < p) (hpH : p ≤ 2 ^ (n + 1)) (hx : x < p) (hb : b < p)
    (hctrl : adder_n_qubits (n + 2) + 1 ≤ ctrl) :
    gidney_target_val (n + 1)
        (EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
          (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 1)) = (x + b) % p
    ∧ (∀ i, i < n + 1 → EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
        (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 1) (target_idx i)
          = ((x + b) % p).testBit i)
    ∧ EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
        (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 1) (target_idx (n + 1)) = false
    ∧ EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
        (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 1) (adder_n_qubits (n + 2)) = false
    ∧ (∀ i, i < n + 2 → EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
        (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 1) (read_idx i) = false)
    ∧ (∀ i, i < n + 2 → EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
        (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 1) (carry_idx i) = false) := by
  have htr : ∀ q, q < adder_n_qubits (n + 2) + 1 →
      EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
          (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 1) q
        = EGate.applyNat (gidneyModAddRegMeasured (n + 1) p)
            (adder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x) q := fun q hq => by
    have h := cGidney_transport n p b x ctrl 1 hctrl q hq
    simpa using h
  obtain ⟨hval, htop, hflag, hbitsC, hread, hcarry⟩ :=
    gidneyModAddRegMeasured_correct (n + 1) p b x (by omega) hp hpH hx hb
  have hpb : ∀ i, i < n + 1 →
      EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
        (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 1) (target_idx i)
        = ((x + b) % p).testBit i := by
    intro i hi
    rw [htr (target_idx i) (by simp only [target_idx, adder_n_qubits]; omega)]; exact hbitsC i hi
  have hlt : (x + b) % p < 2 ^ (n + 1) := lt_of_lt_of_le (Nat.mod_lt _ hp) hpH
  refine ⟨?_, hpb, ?_, ?_, ?_, ?_⟩
  · rw [gidney_target_val_low (n + 1) ((x + b) % p) _ hpb, Nat.mod_eq_of_lt hlt]
  · rw [htr (target_idx (n + 1)) (by simp only [target_idx, adder_n_qubits]; omega)]; exact htop
  · rw [htr (adder_n_qubits (n + 2)) (by omega)]; exact hflag
  · intro i hi
    rw [htr (read_idx i) (by simp only [read_idx, adder_n_qubits]; omega)]; exact hread i hi
  · intro i hi
    rw [htr (carry_idx i) (by simp only [carry_idx, adder_n_qubits]; omega)]; exact hcarry i hi

/-- **★ CONTROL-FALSE value law ★** — `cval = 0`: the source-register controlled keystone leaves
    `target := x` UNCHANGED, with the top/flag/read/carry ancillas clean.  (The mask copies nothing,
    so the keystone runs on read `= 0` — the read-`0` identity.) -/
theorem cGidneyModAddRegMeasured_correct_false (n p b x ctrl : Nat)
    (hpH : p ≤ 2 ^ (n + 1)) (hx : x < p)
    (hctrl : adder_n_qubits (n + 2) + 1 ≤ ctrl) :
    gidney_target_val (n + 1)
        (EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
          (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 0)) = x
    ∧ (∀ i, i < n + 1 → EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
        (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 0) (target_idx i) = x.testBit i)
    ∧ EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
        (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 0) (target_idx (n + 1)) = false
    ∧ EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
        (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 0) (adder_n_qubits (n + 2)) = false
    ∧ (∀ i, i < n + 2 → EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
        (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 0) (read_idx i) = false)
    ∧ (∀ i, i < n + 2 → EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
        (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 0) (carry_idx i) = false) := by
  have htr : ∀ q, q < adder_n_qubits (n + 2) + 1 →
      EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
          (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 0) q
        = EGate.applyNat (gidneyModAddRegMeasured (n + 1) p) (adder_input_F (n + 2) 0 x) q :=
    fun q hq => by have h := cGidney_transport n p b x ctrl 0 hctrl q hq; simpa using h
  obtain ⟨hval, hbitsZ, htop, hflag, hread, hcarry⟩ :=
    gidneyModAddRegMeasured_read_zero (n + 1) p x (by omega) hpH hx
  have hpb : ∀ i, i < n + 1 →
      EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl)
        (ctrlAdder_input_F (n + 2) (2 ^ (n + 2) - (p - b)) x ctrl 0) (target_idx i) = x.testBit i := by
    intro i hi
    rw [htr (target_idx i) (by simp only [target_idx, adder_n_qubits]; omega)]; exact hbitsZ i hi
  have hlt : x < 2 ^ (n + 1) := lt_of_lt_of_le hx hpH
  refine ⟨?_, hpb, ?_, ?_, ?_, ?_⟩
  · rw [gidney_target_val_low (n + 1) x _ hpb, Nat.mod_eq_of_lt hlt]
  · rw [htr (target_idx (n + 1)) (by simp only [target_idx, adder_n_qubits]; omega)]; exact htop
  · rw [htr (adder_n_qubits (n + 2)) (by omega)]; exact hflag
  · intro i hi
    rw [htr (read_idx i) (by simp only [read_idx, adder_n_qubits]; omega)]; exact hread i hi
  · intro i hi
    rw [htr (carry_idx i) (by simp only [carry_idx, adder_n_qubits]; omega)]; exact hcarry i hi

/-! ## §3½. Preservation / frame lemmas for `cGidneyModAddRegMeasured` (Task 3 hygiene) — needed to
    uncompute the source lookup and to compose a controlled step. -/

/-- **Frame:** the controlled keystone fixes every index at or above `adder_n_qubits (bits+1) + 1`
    (its whole footprint = the adder block plus the flag ancilla).  The mask only writes `read_idx`
    (all strictly below the block) and the keystone is bounded by the flag `+ 1`; both preserve high
    indices.  Generic case for "index outside read/target/carry/flag, disjoint from the mask". -/
theorem cGidneyModAddRegMeasured_frame_ge (n p ctrl q : Nat)
    (hq : adder_n_qubits (n + 2) + 1 ≤ q) (f : Nat → Bool) :
    EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl) f q = f q := by
  rw [cGidneyModAddRegMeasured_applyNat,
      EGate_boundedBy_preserves_ge (adder_n_qubits (n + 2) + 1) (gidneyModAddRegMeasured (n + 1) p)
        (gidneyModAddRegMeasured_boundedBy n p) _ q hq]
  exact ctrlMaskRead_preserves_non_read ctrl (n + 2) f q
    (fun j hj => by simp only [read_idx, adder_n_qubits] at hq ⊢; omega)

/-- **Control qubit preserved** — with the control strictly above the flag it is left untouched
    (it is only ever a CONTROL of the mask cascade / conditional add, never a target). -/
theorem cGidneyModAddRegMeasured_ctrl_preserved (n p ctrl : Nat)
    (hctrl : adder_n_qubits (n + 2) + 1 ≤ ctrl) (f : Nat → Bool) :
    EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl) f ctrl = f ctrl :=
  cGidneyModAddRegMeasured_frame_ge n p ctrl ctrl hctrl f

/-- **Source word preserved** — every source-register bit `srcA_idx ctrl i = ctrl + 1 + i` is left
    untouched (the mask reads it as a control; the keystone sits strictly below it).  This is exactly
    what lets a Bennett second read uncompute the source lookup after the modular add. -/
theorem cGidneyModAddRegMeasured_src_preserved (n p ctrl i : Nat)
    (hctrl : adder_n_qubits (n + 2) + 1 ≤ ctrl) (f : Nat → Bool) :
    EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl) f (srcA_idx ctrl i)
      = f (srcA_idx ctrl i) :=
  cGidneyModAddRegMeasured_frame_ge n p ctrl (srcA_idx ctrl i) (by simp only [srcA_idx]; omega) f

/-- **Footprint congruence** — the controlled keystone's OUTPUT on the accumulator footprint
    (`q < adder_n_qubits (bits+1) + 1`) depends only on the INPUT over its read footprint: the adder
    block + flag (`< B`), the control qubit `ctrl`, and the source register `srcA_idx ctrl i`
    (`i < bits+1`).  This bridges a QROM-loaded state (which equals `ctrlAdder_input_F` only on that
    footprint, not globally) into the literal-input value laws. -/
theorem cGidneyModAddRegMeasured_footprint_congr (n p ctrl : Nat) (f₁ f₂ : Nat → Bool)
    (hctrl : adder_n_qubits (n + 2) + 1 ≤ ctrl)
    (hlow : ∀ q, q < adder_n_qubits (n + 2) + 1 → f₁ q = f₂ q)
    (hc : f₁ ctrl = f₂ ctrl)
    (hsrc : ∀ i, i < n + 2 → f₁ (srcA_idx ctrl i) = f₂ (srcA_idx ctrl i)) :
    ∀ q, q < adder_n_qubits (n + 2) + 1 →
      EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl) f₁ q
        = EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl) f₂ q := by
  have hctrl_ne : ∀ j, j < n + 2 → ctrl ≠ read_idx j :=
    fun j hj => by simp only [read_idx, adder_n_qubits] at hctrl ⊢; omega
  have hsrc_ne : ∀ i j, j < n + 2 → srcA_idx ctrl i ≠ read_idx j :=
    fun i j hj => by simp only [srcA_idx, read_idx, adder_n_qubits] at hctrl ⊢; omega
  have hagree : ∀ q', q' < adder_n_qubits (n + 2) + 1 →
      Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₁ q'
        = Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₂ q' := by
    intro q' hq'
    by_cases hqr : ∃ i, i < n + 2 ∧ q' = read_idx i
    · obtain ⟨i, hi, rfl⟩ := hqr
      rw [ctrlMaskRead_read ctrl (n + 2) hctrl_ne hsrc_ne f₁ i hi,
          ctrlMaskRead_read ctrl (n + 2) hctrl_ne hsrc_ne f₂ i hi,
          hlow (read_idx i) (by simp only [read_idx, adder_n_qubits]; omega), hc, hsrc i hi]
    · simp only [not_exists, not_and] at hqr
      rw [ctrlMaskRead_preserves_non_read ctrl (n + 2) f₁ q' hqr,
          ctrlMaskRead_preserves_non_read ctrl (n + 2) f₂ q' hqr]
      exact hlow q' hq'
  intro q hq
  rw [cGidneyModAddRegMeasured_applyNat, cGidneyModAddRegMeasured_applyNat]
  exact EGate.applyNat_congr_lt (adder_n_qubits (n + 2) + 1) (gidneyModAddRegMeasured (n + 1) p)
    (gidneyModAddRegMeasured_boundedBy n p) _ _ hagree q hq

/-- **Slack preservation** — the controlled keystone is the identity on the two "slack slots"
    `{3·(bits+1), 3·(bits+1)+1}` strictly between the adder's tight bound and the flag ancilla.  The
    mask writes only `read_idx i` (`i < bits+1`, all `< 3·(bits+1)`), and the keystone preserves the
    slots (`gidneyModAddRegMeasured_preserves_slack`).  Pins the slots the value laws leave free. -/
theorem cGidneyModAddRegMeasured_preserves_slack (n p ctrl q : Nat)
    (hlo : 3 * (n + 2) ≤ q) (hhi : q < adder_n_qubits (n + 2)) (f : Nat → Bool) :
    EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl) f q = f q := by
  rw [cGidneyModAddRegMeasured_applyNat, gidneyModAddRegMeasured_preserves_slack n p q hlo hhi]
  exact ctrlMaskRead_preserves_non_read ctrl (n + 2) f q (fun j hj => by simp only [read_idx]; omega)

/-! ## §4. Resource counts (Task 5: reuse `tcount_gidneyModAddRegMeasured`). -/

/-- **T-count `21·(bits+1)`** — mask `7·(bits+1)` (`tcount_ctrlMaskRead`) + keystone `14·(bits+1)`
    (`tcount_gidneyModAddRegMeasured`), reusing the existing counts (no keystone re-expansion). -/
theorem tcount_cGidneyModAddRegMeasured (n p ctrl : Nat) :
    EGate.tcount (cGidneyModAddRegMeasured (n + 1) p ctrl) = 21 * (n + 2) := by
  show Gate.tcount (ctrlMaskRead ctrl (n + 2)) + EGate.tcount (gidneyModAddRegMeasured (n + 1) p)
      = 21 * (n + 2)
  rw [tcount_ctrlMaskRead, tcount_gidneyModAddRegMeasured]; ring

/-- **Toffoli count `3·(bits+1)`** — mask `(bits+1)` + keystone `2·(bits+1)`. -/
theorem toffoli_cGidneyModAddRegMeasured (n p ctrl : Nat) :
    EGate.toffoli (cGidneyModAddRegMeasured (n + 1) p ctrl) = 3 * (n + 2) := by
  unfold EGate.toffoli
  rw [tcount_cGidneyModAddRegMeasured, show 21 * (n + 2) = 3 * (n + 2) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-! ## §5. `cGcStep` DESIGN NOTE (not built here — value laws first, as required).

The controlled window step is NOT built here (this file stops at the proved value laws).  Its honest
shape, given the source-register input format above:
  • the lookup must write the biased word into the SOURCE register `srcA_idx ctrl i` (NOT `read_idx`);
  • `cGidneyModAddRegMeasured … ctrl` then moves it into the accumulator (control-true / control-false
    laws above give `acc ↦ (acc + T[v]) % N` resp. `acc ↦ acc`);
  • the source lookup must be uncomputed / measurement-cleaned;
  • the external QPE control `ctrl` (strictly above the flag) stays DISTINCT from the Babbush root
    control `gcCtrl`; when `ctrl = j` is a QPE qubit, `ctrl` and `srcA_idx ctrl i` must be proved
    disjoint from the QPE/data/ancilla registers (a flexible `ctrlMaskReadAt`/source-index variant,
    or a local control ancilla with a restored CNOT from `j`). -/

end FormalRV.Shor.GidneyCheapControlledModMul

-- ✅ NORMALIZATION: the controlled keystone IS mask ; existing keystone (rfl):
#verify_clean FormalRV.Shor.GidneyCheapControlledModMul.cGidneyModAddRegMeasured_eq_mask_then_modAdd
-- ✅ READ-ZERO IDENTITY: `gidneyModAddRegMeasured` on read=0 leaves target x, ancillas clean:
#verify_clean FormalRV.Shor.GidneyCheapControlledModMul.gidneyModAddRegMeasured_read_zero
-- ✅ CONTROL-TRUE value law: source-register controlled keystone, cval=1 ⟹ target (x+b)%p:
#verify_clean FormalRV.Shor.GidneyCheapControlledModMul.cGidneyModAddRegMeasured_correct_true
-- ✅ CONTROL-FALSE value law: cval=0 ⟹ target x (unchanged), ancillas clean:
#verify_clean FormalRV.Shor.GidneyCheapControlledModMul.cGidneyModAddRegMeasured_correct_false
-- ✅ exposed public frame lemma for the mask cascade (Task 1 hygiene):
#verify_clean FormalRV.Arithmetic.MeasuredAdder.ctrlMaskRead_preserves_non_read
-- ✅ preservation / frame lemmas (control qubit + source word preserved; generic high-index frame):
#verify_clean FormalRV.Shor.GidneyCheapControlledModMul.cGidneyModAddRegMeasured_frame_ge
#verify_clean FormalRV.Shor.GidneyCheapControlledModMul.cGidneyModAddRegMeasured_ctrl_preserved
#verify_clean FormalRV.Shor.GidneyCheapControlledModMul.cGidneyModAddRegMeasured_src_preserved
#verify_clean FormalRV.Shor.GidneyCheapControlledModMul.cGidneyModAddRegMeasured_preserves_slack
-- ✅ footprint congruence: output on the accumulator footprint depends only on {block+flag, ctrl, src}:
#verify_clean FormalRV.Shor.GidneyCheapControlledModMul.cGidneyModAddRegMeasured_footprint_congr
-- ✅ resource counts (reuse tcount_gidneyModAddRegMeasured + tcount_ctrlMaskRead):
#verify_clean FormalRV.Shor.GidneyCheapControlledModMul.tcount_cGidneyModAddRegMeasured
#verify_clean FormalRV.Shor.GidneyCheapControlledModMul.toffoli_cGidneyModAddRegMeasured
