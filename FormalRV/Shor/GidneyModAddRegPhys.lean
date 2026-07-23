/-
  FormalRV.Shor.GidneyModAddRegPhys — the concrete PHYSICAL skeleton of the CONTROLLED measured
  modular adder `cGidneyModAddRegMeasured bits p ctrl`, with EXACTLY TWO residual physical
  channels.
  ════════════════════════════════════════════════════════════════════════════════════════════

  A Gidney-based semantic fill-in beyond QianXu/CainXu's specified construction (conservative,
  NOT paper-resource-faithful unless a later resource bridge is proved).  The skeleton
  `cGidneyModAddRegMeasuredPhysWithResiduals` mirrors the `EGate` seq-structure of

    cGidneyModAddRegMeasured bits p ctrl
      = ctrlMaskRead ctrl (bits+1)
        ; ((gidneyAdderMeasured (bits+1) 0 ; mzList read) ; CX (target_idx bits) flag)
        ; ((prepareMaskedP flag (bits+1) p ; gidneyAdderMeasured (bits+1) 0
            ; prepareMaskedP flag (bits+1) p) ; EGate.mz flag)

  seq-for-seq: every base gate becomes `Com.embedU (Gate.toUCom dim ·)`, and BOTH measured-adder
  carry sweeps become the CLOSED phase-perfect `gidneyAdderMeasuredPhys`, discharged CONCRETELY
  here via the block-local adder headline `gidneyAdderMeasuredPhys_outer_on_block` (the carry
  `mz` sites are class (a) of the `MeasuredAdderCarryPhys` measurement-site classification —
  ANDN-uncompute, per-branch cleanliness DERIVED, no cross-branch agreement).  EXACTLY TWO
  residual channels remain, matching classes (b) and (d) of that classification:

    • `readWordClearPhys` — realizes the read-word `mzList ((List.range (bits+1)).map read_idx)`
      (class (b): at fire time the read word holds the loaded BIASED ADDEND — a DATA WORD, not an
      AND of live wires);
    • `flagClearPhys` — realizes the final flag `EGate.mz (adder_n_qubits (bits+1))`
      (class (d): the wire holds the data-dependent underflow comparison bit).

  Neither is an AND of live wires, so neither folds into the `measANDNUncompute` model — they are
  taken as hypotheses on the two CONCRETE branch states they fire on (`h_readclear` /
  `h_flagclear`), NOT as an arbitrary `adderPhys`-style abstraction of the whole gate.  Does NOT
  modify `EGate.toCom`.

  §6 COMPOSES THIS INTO THE FULL PHYSICAL `cGcStep`: `cGcStepPhysFull` plugs this skeleton (at the
  local control `cGcLocalCtrl`, p = N) into `cGcStepPhysWithAdder`'s lookup–adder–lookup frame, and
  `cGcStepPhys_outer_with_two_residuals` proves the WHOLE physical controlled windowed step
  coherent — both Babbush lookups (phase-perfect, NO address agreement) and BOTH measured-adder
  carry sweeps discharged concretely — with ONLY the same two residual channels, restated verbatim
  on the exact post-lookup intermediate states.  A Gidney-based fill-in beyond QianXu/CainXu;
  NOT paper-resource-faithful.

  THE HEADLINE `cGidneyModAddRegMeasuredPhysWithResiduals_outer`: on two branches `f₁`/`f₂` whose
  adder block / flag / control / source registers agree with independently-encoded controlled
  inputs (block clean with target `xᵢ`, source loaded with the biased addend `baᵢ`, control bit
  `cvalᵢ` — the two branches fully INDEPENDENT), the physical skeleton transports the
  off-diagonal outer product `|f₁⟩⟨f₂|` to the EXACT Boolean post-state outer product
  `|applyNat (cGidneyModAddRegMeasured (n+1) p ctrl) f₁⟩⟨… f₂|`.  All interior seam facts (mask
  action on the block, BOTH adder entries in encoded block shape, flag copy, masked
  prepare/unprepare) are DERIVED (`modAdd_seam`) — the only hypotheses about measurements are the
  two residual channels above.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.MeasuredAdderCarryPhys
import FormalRV.Shor.GidneyCheapControlledModMul
import FormalRV.Shor.GidneyControlledStepPhys
import FormalRV.Shor.MeasuredANDWordPhys
import FormalRV.Shor.MeasuredPhaseFnUncompute
import FormalRV.Shor.FlagComparePhase
import FormalRV.Verifier

namespace FormalRV.Shor.GidneyModAddRegPhys

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup
open FormalRV.Shor.GidneyRunwayMul
open FormalRV.Shor.GidneyCheapControlledModMul
open FormalRV.Shor.MeasuredAdderCarryPhys
open FormalRV.Shor.MeasuredStageCoherence
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyControlledStep
open FormalRV.Shor.GidneyControlledStepCoherence
open FormalRV.Shor.GidneyControlledStepPhys
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.MeasuredPhaseFnUncompute (measPhaseFnUncompute measPhaseFnUncompute_outer)
open FormalRV.Shor.FlagComparePhase (flagComparePhaseU flagComparePhaseU_diagonal)
open Matrix

/-! ## §1. Small `adder_input_F` helpers (slack rows + addend congruence). -/

/-- `adder_input_F m a b` vanishes on the two SLACK slots `{3m, 3m+1}` strictly between the
    tight adder bound `3m` and the flag ancilla `adder_n_qubits m = 3m+2` (row index `m` is out
    of range for both the read and the target word). -/
theorem adder_input_F_slack (m a b q : Nat) (hlo : 3 * m ≤ q) (hhi : q < adder_n_qubits m) :
    adder_input_F m a b q = false := by
  have hhi' : q < 3 * m + 2 := hhi
  by_cases h : q = 3 * m
  · have hq : q = read_idx m := by simp only [read_idx]; omega
    rw [hq, adder_input_F_at_read, decide_eq_false (by omega), Bool.false_and]
  · have hq : q = target_idx m := by simp only [target_idx]; omega
    rw [hq, adder_input_F_at_target, decide_eq_false (by omega), Bool.false_and]

/-- `adder_input_F` depends on its ADDEND argument only through the addend's low `m` bits:
    two addends with the same `testBit` below `m` produce the same encoded input everywhere. -/
theorem adder_input_F_addend_congr (m a a' b : Nat)
    (h : ∀ j, j < m → a.testBit j = a'.testBit j) (q : Nat) :
    adder_input_F m a b q = adder_input_F m a' b q := by
  have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases h3 with hm | hm | hm
  · have hq : q = read_idx (q / 3) := by simp only [read_idx]; omega
    rw [hq, adder_input_F_at_read, adder_input_F_at_read]
    by_cases hj : q / 3 < m
    · rw [h (q / 3) hj]
    · rw [decide_eq_false hj, Bool.false_and, Bool.false_and]
  · have hq : q = target_idx (q / 3) := by simp only [target_idx]; omega
    rw [hq, adder_input_F_at_target, adder_input_F_at_target]
  · have hq : q = carry_idx (q / 3) := by simp only [carry_idx]; omega
    rw [hq, adder_input_F_at_carry, adder_input_F_at_carry]

/-! ## §2. Well-typedness of the two unitary cascades (local proofs by induction — no heavy
    import needed for `ctrlMaskRead`'s WellTyped). -/

/-- The controlled-mask CCX cascade `ctrlMaskRead ctrl k` is well-typed at any `dim` that
    contains the control, the source word and the adder block (control strictly above the flag,
    as the controlled keystone requires). -/
theorem ctrlMaskRead_wellTyped_of (dim ctrl n : Nat)
    (hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ ctrl) (hctrl_lt : ctrl < dim)
    (hsrc_lt : ∀ i, i < n + 2 → srcA_idx ctrl i < dim) :
    ∀ k, k ≤ n + 2 → Gate.WellTyped dim (ctrlMaskRead ctrl k) := by
  have hctrl_ge' : 3 * (n + 2) + 2 + 1 ≤ ctrl := hctrl_ge
  intro k
  induction k with
  | zero =>
      intro _
      show 0 < dim
      omega
  | succ m ih =>
      intro hm
      have hs : ctrl + 1 + m < dim := by
        have h := hsrc_lt m (by omega)
        simpa only [srcA_idx] using h
      show Gate.WellTyped dim (Gate.seq (ctrlMaskRead ctrl m)
        (Gate.CCX ctrl (srcA_idx ctrl m) (read_idx m)))
      refine ⟨ih (by omega), ?_⟩
      simp only [Gate.WellTyped, srcA_idx, read_idx]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The masked-constant CX cascade `prepareMaskedP (adder_n_qubits (n+2)) k p` is well-typed at
    any `dim` strictly above the flag ancilla. -/
theorem prepareMaskedP_wellTyped_of (dim n p : Nat)
    (hflag_lt : adder_n_qubits (n + 2) < dim) :
    ∀ k, k ≤ n + 2 → Gate.WellTyped dim (prepareMaskedP (adder_n_qubits (n + 2)) k p) := by
  have hflag' : 3 * (n + 2) + 2 < dim := hflag_lt
  intro k
  induction k with
  | zero =>
      intro _
      show 0 < dim
      omega
  | succ m ih =>
      intro hm
      show Gate.WellTyped dim (Gate.seq (prepareMaskedP (adder_n_qubits (n + 2)) m p)
        (if p.testBit m then Gate.CX (adder_n_qubits (n + 2)) (read_idx m) else Gate.I))
      refine ⟨ih (by omega), ?_⟩
      by_cases hpw : p.testBit m
      · simp only [hpw, if_true, Gate.WellTyped, adder_n_qubits, read_idx]
        refine ⟨?_, ?_, ?_⟩ <;> omega
      · simp only [hpw, Bool.false_eq_true, if_false]
        show 0 < dim
        omega

/-! ## §3. The physical skeleton — mirrors `cGidneyModAddRegMeasured`'s `EGate` seq-structure
    EXACTLY (so the final Boolean post-state is DEFEQ), with the two residual channels as
    explicit `BaseCom` parameters. -/

/-- **The physical CONTROLLED measured modular adder, with EXACTLY TWO residual channels.**
    Mirror of `cGidneyModAddRegMeasured bits p ctrl` gate-for-gate: the mask / flag-copy CX /
    masked prepare / masked unprepare are `Com.embedU` of the SAME base gates; the two
    `gidneyAdderMeasured (bits+1) 0` occurrences are the CLOSED phase-perfect
    `gidneyAdderMeasuredPhys dim (bits+1)` (every carry `mz` realised as `measANDNUncompute`);
    the read-word `mzList` (class (b)) and the final flag `mz` (class (d)) remain as the two
    residual physical channels `readWordClearPhys` / `flagClearPhys`. -/
noncomputable def cGidneyModAddRegMeasuredPhysWithResiduals (dim bits p ctrl : Nat)
    (readWordClearPhys flagClearPhys : BaseCom dim) : BaseCom dim :=
  Com.useq (Com.embedU (Gate.toUCom dim (ctrlMaskRead ctrl (bits + 1))))
    (Com.useq
      (Com.useq
        (Com.useq (gidneyAdderMeasuredPhys dim (bits + 1)) readWordClearPhys)
        (Com.embedU (Gate.toUCom dim
          (Gate.CX (target_idx bits) (adder_n_qubits (bits + 1))))))
      (Com.useq
        (Com.useq
          (Com.useq
            (Com.embedU (Gate.toUCom dim
              (prepareMaskedP (adder_n_qubits (bits + 1)) (bits + 1) p)))
            (gidneyAdderMeasuredPhys dim (bits + 1)))
          (Com.embedU (Gate.toUCom dim
            (prepareMaskedP (adder_n_qubits (bits + 1)) (bits + 1) p))))
        flagClearPhys))

/-! ## §4. The per-branch SEAM facts — both adder entries are in encoded BLOCK shape.

    `modAdd_seam` derives, for ONE branch `f` (source-encoded controlled input: block clean with
    target `x`, flag `0`, control bit `decide (cval = 1)`, source word `ba`), the two block-shape
    facts the block-local adder headline consumes:

      S1 = mask ∘ f          agrees on the block with `adder_input_F (n+2) (if cval=1 then ba
                             else 0) x`  — first adder entry;
      S5 = prep∘CX∘mzList∘adder∘mask ∘ f
                             agrees on the block with `adder_input_F (n+2) pm v1` where
                             `v1 = (mask + x) % 2^(n+2)` and `pm = if v1.testBit (n+1) then
                             p % 2^(n+2) else 0` — second adder entry.

    Everything is derived from PUBLIC lemmas: `ctrlMaskRead_read` / `ctrlMaskRead_preserves_non_read`
    (mask action), `EGate.applyNat_congr_lt` + `gidneyAdderMeasured_boundedBy` +
    `gidneyAdderMeasured_correct` (first add, transported to the live branch state),
    `applyNat_mzList_clears/preserves` (read clear), `prepareMaskedP_eq_adder_input`
    (masked prepare).  NO cross-branch agreement anywhere — the seam is per-branch. -/

theorem modAdd_seam (n p ctrl x ba cval : Nat) (f : Nat → Bool)
    (hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ ctrl)
    (hx : x < 2 ^ (n + 2)) (hba : ba < 2 ^ (n + 2))
    (hblk : ∀ k, k < adder_n_qubits (n + 2) → f k = adder_input_F (n + 2) 0 x k)
    (hflag : f (adder_n_qubits (n + 2)) = false)
    (hctrlv : f ctrl = decide (cval = 1))
    (hsrc : ∀ i, i < n + 2 → f (srcA_idx ctrl i) = ba.testBit i) :
    (∀ k, k < adder_n_qubits (n + 2) →
      Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f k
        = adder_input_F (n + 2) (if cval = 1 then ba else 0) x k)
    ∧ (∀ k, k < adder_n_qubits (n + 2) →
      Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
          (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
            (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
              (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f)))) k
        = adder_input_F (n + 2)
            (if (((if cval = 1 then ba else 0) + x) % 2 ^ (n + 2)).testBit (n + 1)
             then p % 2 ^ (n + 2) else 0)
            (((if cval = 1 then ba else 0) + x) % 2 ^ (n + 2)) k) := by
  have hctrl_ge' : 3 * (n + 2) + 2 + 1 ≤ ctrl := hctrl_ge
  -- wire disjointness for the mask cascade / read-list
  have hdisj_ctrl : ∀ j, j < n + 2 → ctrl ≠ read_idx j := by
    intro j hj; simp only [read_idx]; omega
  have hdisj_src : ∀ i j, j < n + 2 → srcA_idx ctrl i ≠ read_idx j := by
    intro i j hj; simp only [srcA_idx, read_idx]; omega
  have notin_read : ∀ q : Nat, (∀ i, i < n + 2 → q ≠ read_idx i) →
      q ∉ (List.range (n + 2)).map read_idx := by
    intro q hq hmem
    obtain ⟨i, hir, hqi⟩ := List.mem_map.mp hmem
    exact hq i (List.mem_range.mp hir) hqi.symm
  -- the gated addend, the first-add value and the gated fixup constant
  set mask := if cval = 1 then ba else 0 with hmask
  have hmask_lt : mask < 2 ^ (n + 2) := by
    rw [hmask]; split
    · exact hba
    · exact Nat.two_pow_pos _
  set v1 := (mask + x) % 2 ^ (n + 2) with hv1
  set pm := if v1.testBit (n + 1) then p % 2 ^ (n + 2) else 0 with hpm
  -- ══ S1 : the mask writes `ctrl ∧ src` into the clean read word — block = encoded (mask, x) ══
  have hS1blk : ∀ k, k < adder_n_qubits (n + 2) →
      Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f k = adder_input_F (n + 2) mask x k := by
    intro k hk
    have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases h3 with h | h | h
    · have hkr : k = read_idx (k / 3) := by simp only [read_idx]; omega
      by_cases hjW : k / 3 < n + 2
      · rw [hkr, ctrlMaskRead_read ctrl (n + 2) hdisj_ctrl hdisj_src f (k / 3) hjW,
            hblk (read_idx (k / 3)) (by simp only [read_idx, adder_n_qubits]; omega),
            adder_input_F_at_read, adder_input_F_at_read, hctrlv, hsrc (k / 3) hjW, hmask]
        by_cases hc : cval = 1 <;> simp [hc, hjW, Nat.zero_testBit]
      · have hk' : k < 3 * (n + 2) + 2 := hk
        have hkeq : k / 3 = n + 2 := by omega
        rw [hkr, ctrlMaskRead_preserves_non_read ctrl (n + 2) f (read_idx (k / 3))
              (fun j hj => by simp only [read_idx]; omega),
            hblk (read_idx (k / 3)) (by rw [← hkr]; exact hk),
            adder_input_F_at_read, adder_input_F_at_read, hkeq,
            decide_eq_false (show ¬(n + 2 < n + 2) by omega), Bool.false_and, Bool.false_and]
    · have hkt : k = target_idx (k / 3) := by simp only [target_idx]; omega
      rw [hkt, ctrlMaskRead_preserves_non_read ctrl (n + 2) f (target_idx (k / 3))
            (fun j hj => by simp only [target_idx, read_idx]; omega),
          hblk (target_idx (k / 3)) (by rw [← hkt]; exact hk),
          adder_input_F_at_target, adder_input_F_at_target]
    · have hkc : k = carry_idx (k / 3) := by simp only [carry_idx]; omega
      rw [hkc, ctrlMaskRead_preserves_non_read ctrl (n + 2) f (carry_idx (k / 3))
            (fun j hj => by simp only [carry_idx, read_idx]; omega),
          hblk (carry_idx (k / 3)) (by rw [← hkc]; exact hk),
          adder_input_F_at_carry, adder_input_F_at_carry]
  have hS1flag : Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f (adder_n_qubits (n + 2)) = false := by
    rw [ctrlMaskRead_preserves_non_read ctrl (n + 2) f (adder_n_qubits (n + 2))
          (fun j hj => by simp only [adder_n_qubits, read_idx]; omega), hflag]
  -- name the intermediate states (folds the goal too)
  set S1 := Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f with hS1def
  set S2 := EGate.applyNat (gidneyAdderMeasured (n + 2) 0) S1 with hS2def
  set S3 := EGate.applyNat (mzList ((List.range (n + 2)).map read_idx)) S2 with hS3def
  set S4 := Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2))) S3 with hS4def
  -- ══ S2 : first measured add — block facts transported from the ENCODED run ══
  have htrans : ∀ q, q < adder_n_qubits (n + 2) →
      S2 q = EGate.applyNat (gidneyAdderMeasured (n + 2) 0) (adder_input_F (n + 2) mask x) q := by
    intro q hq
    rw [hS2def]
    exact EGate.applyNat_congr_lt (adder_n_qubits (n + 2)) (gidneyAdderMeasured (n + 2) 0)
      (gidneyAdderMeasured_boundedBy n 0) S1 (adder_input_F (n + 2) mask x) hS1blk q hq
  have hS2_tgt : ∀ i, i < n + 2 → S2 (target_idx i) = v1.testBit i := by
    intro i hi
    rw [htrans (target_idx i) (by simp only [target_idx, adder_n_qubits]; omega),
        (gidneyAdderMeasured_correct n mask x 0 hmask_lt hx i hi).1]
    simp only [adder_sum_bit_classical]
    rw [hv1, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  have hS2_carry : ∀ i, i < n + 2 → S2 (carry_idx i) = false := by
    intro i hi
    rw [htrans (carry_idx i) (by simp only [carry_idx, adder_n_qubits]; omega)]
    exact (gidneyAdderMeasured_correct n mask x 0 hmask_lt hx i hi).2
  have hS2_hi : ∀ q, 3 * (n + 2) ≤ q → S2 q = S1 q := by
    intro q hq
    rw [hS2def]
    exact FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.EGate_boundedBy_preserves_ge
      (3 * (n + 2)) (gidneyAdderMeasured (n + 2) 0)
      (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_boundedBy_tight n 0) S1 q hq
  -- ══ S3 : read word measure-cleared — block back to the clean shape `adder_input_F 0 v1` ══
  have hS3blk : ∀ q, q < adder_n_qubits (n + 2) → S3 q = adder_input_F (n + 2) 0 v1 q := by
    intro q hq
    by_cases hq3 : q < 3 * (n + 2)
    · have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases h3 with h | h | h
      · have hqr : q = read_idx (q / 3) := by simp only [read_idx]; omega
        have hjW : q / 3 < n + 2 := by omega
        rw [hqr, hS3def, applyNat_mzList_clears _ S2
              (List.mem_map.mpr ⟨q / 3, List.mem_range.mpr hjW, rfl⟩),
            adder_input_F_at_read, Nat.zero_testBit, Bool.and_false]
      · have hqt : q = target_idx (q / 3) := by simp only [target_idx]; omega
        have hjW : q / 3 < n + 2 := by omega
        rw [hqt, hS3def, applyNat_mzList_preserves _ S2
              (notin_read _ (fun i _ => by simp only [target_idx, read_idx]; omega)),
            hS2_tgt (q / 3) hjW, adder_input_F_at_target, decide_eq_true hjW, Bool.true_and]
      · have hqc : q = carry_idx (q / 3) := by simp only [carry_idx]; omega
        have hjW : q / 3 < n + 2 := by omega
        rw [hqc, hS3def, applyNat_mzList_preserves _ S2
              (notin_read _ (fun i _ => by simp only [carry_idx, read_idx]; omega)),
            hS2_carry (q / 3) hjW, adder_input_F_at_carry]
    · have hnr : ∀ i, i < n + 2 → q ≠ read_idx i := by
        intro i hi; simp only [read_idx]; omega
      rw [hS3def, applyNat_mzList_preserves _ S2 (notin_read _ hnr),
          hS2_hi q (by omega), hS1blk q hq,
          adder_input_F_slack (n + 2) mask x q (by omega) hq,
          adder_input_F_slack (n + 2) 0 v1 q (by omega) hq]
  have hS3_tgt_top : S3 (target_idx (n + 1)) = v1.testBit (n + 1) := by
    rw [hS3blk (target_idx (n + 1)) (by simp only [target_idx, adder_n_qubits]; omega),
        adder_input_F_at_target, decide_eq_true (by omega), Bool.true_and]
  have hS3flag : S3 (adder_n_qubits (n + 2)) = false := by
    rw [hS3def, applyNat_mzList_preserves _ S2
          (notin_read _ (fun i hi => by simp only [adder_n_qubits, read_idx]; omega)),
        hS2_hi (adder_n_qubits (n + 2)) (by simp only [adder_n_qubits]; omega), hS1flag]
  -- ══ S4 : flag copy — the flag now holds the underflow bit `v1.testBit (n+1)`, block fixed ══
  have hS4blk : ∀ q, q < adder_n_qubits (n + 2) → S4 q = adder_input_F (n + 2) 0 v1 q := by
    intro q hq
    rw [hS4def, Gate.applyNat_CX, update_neq _ _ _ _ (by omega : q ≠ adder_n_qubits (n + 2))]
    exact hS3blk q hq
  have hS4flag : S4 (adder_n_qubits (n + 2)) = v1.testBit (n + 1) := by
    rw [hS4def, Gate.applyNat_CX, update_eq, hS3flag, Bool.false_xor, hS3_tgt_top]
  -- ══ S5 : masked prepare — block = encoded (pm, v1), the SECOND adder entry shape ══
  have hS5blk : ∀ k, k < adder_n_qubits (n + 2) →
      Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p) S4 k
        = adder_input_F (n + 2) pm v1 k := by
    intro k hk
    rw [prepareMaskedP_eq_adder_input (n + 2) p v1 (adder_n_qubits (n + 2)) S4 le_rfl hS4blk k hk,
        hS4flag]
    exact adder_input_F_addend_congr (n + 2) (if v1.testBit (n + 1) then p else 0) pm v1
      (fun j hj => by
        rw [hpm]
        by_cases hb : v1.testBit (n + 1)
        · rw [if_pos hb, if_pos hb, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
        · rw [if_neg hb, if_neg hb]) k
  exact ⟨hS1blk, hS5blk⟩

/-! ## §5. THE HEADLINE — the physical skeleton is phase-perfect on off-diagonals, both carry
    sweeps discharged concretely, EXACTLY TWO residual channels. -/

/-- **★ THE HEADLINE ★** — on two INDEPENDENT branches in source-encoded controlled-input shape
    (adder block clean with target `xᵢ`, flag `0`, control bit `cvalᵢ` at `ctrl` strictly above
    the flag, source word `baᵢ` — arbitrary elsewhere, NO cross-branch agreement), the physical
    skeleton `cGidneyModAddRegMeasuredPhysWithResiduals dim (n+1) p ctrl` maps `|f₁⟩⟨f₂|` to
    `|applyNat (cGidneyModAddRegMeasured (n+1) p ctrl) f₁⟩⟨… f₂|` — the EXACT Boolean post-state
    of the controlled measured modular adder on each branch.

    BOTH measured-adder carry sweeps are discharged CONCRETELY by
    `gidneyAdderMeasuredPhys_outer_on_block` (block shapes derived by `modAdd_seam`); the ONLY
    residual hypotheses are the TWO non-AND measurement channels: `h_readclear` (the read-word
    `mzList` — a data word) and `h_flagclear` (the final flag `mz` — the data-dependent underflow
    bit), each stated on the CONCRETE branch states it fires on. -/
theorem cGidneyModAddRegMeasuredPhysWithResiduals_outer
    (dim n p ctrl x₁ ba₁ cval₁ x₂ ba₂ cval₂ : Nat)
    (readWordClearPhys flagClearPhys : BaseCom dim) (f₁ f₂ : Nat → Bool)
    (hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ ctrl) (hctrl_lt : ctrl < dim)
    (hsrc_lt : ∀ i, i < n + 2 → srcA_idx ctrl i < dim)
    (hx₁ : x₁ < 2 ^ (n + 2)) (hba₁ : ba₁ < 2 ^ (n + 2)) (hcv₁ : cval₁ = 0 ∨ cval₁ = 1)
    (hx₂ : x₂ < 2 ^ (n + 2)) (hba₂ : ba₂ < 2 ^ (n + 2)) (hcv₂ : cval₂ = 0 ∨ cval₂ = 1)
    (hblk₁ : ∀ k, k < adder_n_qubits (n + 2) → f₁ k = adder_input_F (n + 2) 0 x₁ k)
    (hblk₂ : ∀ k, k < adder_n_qubits (n + 2) → f₂ k = adder_input_F (n + 2) 0 x₂ k)
    (hflag₁ : f₁ (adder_n_qubits (n + 2)) = false)
    (hflag₂ : f₂ (adder_n_qubits (n + 2)) = false)
    (hctrlv₁ : f₁ ctrl = decide (cval₁ = 1)) (hctrlv₂ : f₂ ctrl = decide (cval₂ = 1))
    (hsrc₁ : ∀ i, i < n + 2 → f₁ (srcA_idx ctrl i) = ba₁.testBit i)
    (hsrc₂ : ∀ i, i < n + 2 → f₂ (srcA_idx ctrl i) = ba₂.testBit i)
    -- residual channel (b): the read-word `mzList` clear, on the two post-first-add states
    (h_readclear : c_eval readWordClearPhys
        (f_to_vec dim (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
            (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₁))
          * (f_to_vec dim (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
              (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₂)))ᴴ)
      = f_to_vec dim (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
            (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
              (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₁)))
        * (f_to_vec dim (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
            (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
              (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₂))))ᴴ)
    -- residual channel (d): the final flag `mz`, on the two post-unprepare states
    (h_flagclear : c_eval flagClearPhys
        (f_to_vec dim (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
            (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
              (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
                (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                  (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                    (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                      (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₁)))))))
          * (f_to_vec dim (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
              (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
                  (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                    (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                        (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₂))))))))ᴴ)
      = f_to_vec dim (Function.update
            (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
              (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
                  (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                    (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                        (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₁)))))))
            (adder_n_qubits (n + 2)) false)
        * (f_to_vec dim (Function.update
            (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
              (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
                  (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                    (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                        (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₂)))))))
            (adder_n_qubits (n + 2)) false))ᴴ) :
    c_eval (cGidneyModAddRegMeasuredPhysWithResiduals dim (n + 1) p ctrl
        readWordClearPhys flagClearPhys)
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl) f₁)
        * (f_to_vec dim (EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl) f₂))ᴴ := by
  have _ := hcv₁
  have _ := hcv₂
  have hctrl_ge' : 3 * (n + 2) + 2 + 1 ≤ ctrl := hctrl_ge
  have hdim : adder_n_qubits (n + 2) ≤ dim := by
    show 3 * (n + 2) + 2 ≤ dim
    omega
  -- well-typedness of the three unitary layers
  have hwt_mask : Gate.WellTyped dim (ctrlMaskRead ctrl (n + 2)) :=
    ctrlMaskRead_wellTyped_of dim ctrl n hctrl_ge hctrl_lt hsrc_lt (n + 2) le_rfl
  have hwt_cx : Gate.WellTyped dim (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2))) := by
    simp only [Gate.WellTyped, target_idx, adder_n_qubits]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hwt_prep : Gate.WellTyped dim (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p) :=
    prepareMaskedP_wellTyped_of dim n p (by show 3 * (n + 2) + 2 < dim; omega) (n + 2) le_rfl
  -- per-branch seam facts (block shapes at BOTH adder entries)
  obtain ⟨hS1blk₁, hS5blk₁⟩ :=
    modAdd_seam n p ctrl x₁ ba₁ cval₁ f₁ hctrl_ge hx₁ hba₁ hblk₁ hflag₁ hctrlv₁ hsrc₁
  obtain ⟨hS1blk₂, hS5blk₂⟩ :=
    modAdd_seam n p ctrl x₂ ba₂ cval₂ f₂ hctrl_ge hx₂ hba₂ hblk₂ hflag₂ hctrlv₂ hsrc₂
  -- operand bounds for the two block-local adder invocations
  have hmask₁ : (if cval₁ = 1 then ba₁ else 0) < 2 ^ (n + 2) := by
    split
    · exact hba₁
    · exact Nat.two_pow_pos _
  have hmask₂ : (if cval₂ = 1 then ba₂ else 0) < 2 ^ (n + 2) := by
    split
    · exact hba₂
    · exact Nat.two_pow_pos _
  have hv1₁ : ((if cval₁ = 1 then ba₁ else 0) + x₁) % 2 ^ (n + 2) < 2 ^ (n + 2) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have hv1₂ : ((if cval₂ = 1 then ba₂ else 0) + x₂) % 2 ^ (n + 2) < 2 ^ (n + 2) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpm : ∀ v : Nat,
      (if v.testBit (n + 1) then p % 2 ^ (n + 2) else 0) < 2 ^ (n + 2) := by
    intro v
    split
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact Nat.two_pow_pos _
  have hpm₁ := hpm (((if cval₁ = 1 then ba₁ else 0) + x₁) % 2 ^ (n + 2))
  have hpm₂ := hpm (((if cval₂ = 1 then ba₂ else 0) + x₂) % 2 ^ (n + 2))
  -- unfold the skeleton, then discharge stage by stage
  show c_eval
      (Com.useq (Com.embedU (Gate.toUCom dim (ctrlMaskRead ctrl (n + 2))))
        (Com.useq
          (Com.useq
            (Com.useq (gidneyAdderMeasuredPhys dim (n + 2)) readWordClearPhys)
            (Com.embedU (Gate.toUCom dim
              (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2))))))
          (Com.useq
            (Com.useq
              (Com.useq
                (Com.embedU (Gate.toUCom dim
                  (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)))
                (gidneyAdderMeasuredPhys dim (n + 2)))
              (Com.embedU (Gate.toUCom dim
                (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p))))
            flagClearPhys)))
      (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ) = _
  simp only [c_eval_useq]
  -- stage 1: the mask (unitary base gate)
  rw [embedU_toUCom_outer dim (ctrlMaskRead ctrl (n + 2)) hwt_mask f₁ f₂]
  -- stage 2: FIRST measured adder — carry sweep discharged by the block-local headline
  rw [gidneyAdderMeasuredPhys_outer_on_block dim n
        (if cval₁ = 1 then ba₁ else 0) x₁ (if cval₂ = 1 then ba₂ else 0) x₂
        (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₁)
        (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₂)
        hdim hmask₁ hx₁ hmask₂ hx₂ hS1blk₁ hS1blk₂]
  -- stage 3: residual channel (b) — the read-word clear
  rw [h_readclear]
  -- stage 4: the flag-copy CX (unitary base gate)
  rw [embedU_toUCom_outer dim (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2))) hwt_cx]
  -- stage 5: the masked prepare (unitary base gate)
  rw [embedU_toUCom_outer dim (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p) hwt_prep]
  -- stage 6: SECOND measured adder — carry sweep discharged by the block-local headline
  rw [gidneyAdderMeasuredPhys_outer_on_block dim n
        (if (((if cval₁ = 1 then ba₁ else 0) + x₁) % 2 ^ (n + 2)).testBit (n + 1)
         then p % 2 ^ (n + 2) else 0)
        (((if cval₁ = 1 then ba₁ else 0) + x₁) % 2 ^ (n + 2))
        (if (((if cval₂ = 1 then ba₂ else 0) + x₂) % 2 ^ (n + 2)).testBit (n + 1)
         then p % 2 ^ (n + 2) else 0)
        (((if cval₂ = 1 then ba₂ else 0) + x₂) % 2 ^ (n + 2))
        _ _ hdim hpm₁ hv1₁ hpm₂ hv1₂ hS5blk₁ hS5blk₂]
  -- stage 7: the masked UN-prepare (unitary base gate)
  rw [embedU_toUCom_outer dim (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p) hwt_prep]
  -- stage 8: residual channel (d) — the final flag clear
  rw [h_flagclear]
  -- the accumulated Boolean chain IS `applyNat (cGidneyModAddRegMeasured (n+1) p ctrl)` (defeq)
  rfl

/-! ## §6. THE cGcStep-LEVEL COMPOSITION — the FULL physical controlled windowed step.

    `cGcStepPhysFull` is the actual physical `cGcStep` skeleton: `cGcStepPhysWithAdder`'s
    lookup–adder–lookup frame (`GidneyControlledStepPhys`) with the adder slot filled by THIS
    file's `cGidneyModAddRegMeasuredPhysWithResiduals` at the concrete step layout
    (control = `cGcLocalCtrl`, modulus = `N`).  `cGcStepPhys_outer_with_two_residuals` then
    discharges EVERYTHING concretely — both Babbush lookups (phase-perfect, NO address
    branch-agreement, via `cGcStepLookupPhys_outer_on_clean`) and BOTH measured-adder carry
    sweeps (ANDN model, cleanliness derived, via the §5 headline) — leaving ONLY the read-word
    `mzList` clear and the final flag `EGate.mz` as named residual channel hypotheses on the
    EXACT intermediate states they fire on.  Gidney-based fill-in beyond QianXu/CainXu; NOT
    paper-resource-faithful. -/

/-- The biased addend is strictly below the adder width `2^(bits+1)` whenever `N > 0`: the
    stored word is `2^(bits+1) − (N − T[v])` with `0 < N − T[v]`, since `T[v] = … % N < N`. -/
theorem biasedTableValue_lt (a N bits w j v : Nat) (hN : 0 < N) :
    biasedTableValue a N bits w j v < 2 ^ (bits + 1) := by
  have hT : WindowedArith.tableValue a N w j v < N := by
    unfold WindowedArith.tableValue
    exact Nat.mod_lt _ hN
  have hp : 0 < 2 ^ (bits + 1) := Nat.two_pow_pos _
  simp only [biasedTableValue]
  omega

/-- **The post-first-lookup branch state is in source-encoded controlled-input shape.**  On one
    branch `f` in `cGcStep` input shape (adder block clean with target `x`, flag `0`, Babbush
    root ON, local control bit `cval`, source word and AND-ancillas clean), the Babbush lookup
    `cGcStepLookup` (i) frames the whole adder block, the flag and the local control
    (`unaryQROMPos_frame` — every lookup wire sits at/above `gcYBase (n+1) = adder_n_qubits (n+2)
    + 1`, strictly above every block wire), and (ii) loads the BIASED addend
    `biasedTableValue a N (n+1) w j (decodeReg (gcAIdxAt w (n+1) j) w f)` into the source word
    (`unaryQROMPos_selects_word` at root `gcCtrl` = ON, source clean) — EXACTLY the input shape
    `cGidneyModAddRegMeasuredPhysWithResiduals_outer` consumes.  Per-branch: NO cross-branch
    (address) agreement anywhere. -/
theorem cGcStep_postLookup_encoded (w n a N numWin j x cval : Nat) (f : Nat → Bool)
    (hj : j < numWin)
    (hblk : ∀ k, k < adder_n_qubits (n + 2) → f k = adder_input_F (n + 2) 0 x k)
    (hflag : f (adder_n_qubits (n + 2)) = false)
    (hroot : f (gcCtrl w (n + 1) numWin) = true)
    (hctrlv : f (cGcLocalCtrl w (n + 1) numWin) = decide (cval = 1))
    (hsrc : ∀ i, i < n + 2 → f (srcA_idx (cGcLocalCtrl w (n + 1) numWin) i) = false)
    (hcanc : ∀ i, i < w → f (gcCAnc w (n + 1) numWin i) = false) :
    (∀ k, k < adder_n_qubits (n + 2) →
      EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f k = adder_input_F (n + 2) 0 x k)
    ∧ EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f (adder_n_qubits (n + 2)) = false
    ∧ EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f (cGcLocalCtrl w (n + 1) numWin)
        = decide (cval = 1)
    ∧ (∀ i, i < n + 2 →
        EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f
            (srcA_idx (cGcLocalCtrl w (n + 1) numWin) i)
          = (biasedTableValue a N (n + 1) w j
              (decodeReg (gcAIdxAt w (n + 1) j) w f)).testBit i) := by
  have hjw : j * w + w ≤ numWin * w := by
    calc j * w + w = (j + 1) * w := by ring
      _ ≤ numWin * w := Nat.mul_le_mul_right w hj
  have hpos_inj : ∀ p q, p < n + 1 + 1 → q < n + 1 + 1 →
      srcA_idx (cGcLocalCtrl w (n + 1) numWin) p = srcA_idx (cGcLocalCtrl w (n + 1) numWin) q →
      p = q := by
    intro p q _ _ h; simp only [srcA_idx] at h; omega
  have hc_inj : ∀ i i', gcCAnc w (n + 1) numWin i = gcCAnc w (n + 1) numWin i' → i = i' := by
    intro i i' h; simp only [gcCAnc] at h; omega
  have h_anc_out : ∀ i jj, i < w → jj < n + 1 + 1 →
      gcCAnc w (n + 1) numWin i ≠ srcA_idx (cGcLocalCtrl w (n + 1) numWin) jj := by
    intro i jj hi hjj; simp only [gcCAnc, srcA_idx, cGcLocalCtrl, gcCtrl]; omega
  have h_anc_addr : ∀ i i', i < w → i' < w →
      gcCAnc w (n + 1) numWin i ≠ gcAIdxAt w (n + 1) j i' := by
    intro i i' _ hi'; simp only [gcCAnc, gcAIdxAt]; omega
  have h_addr_out : ∀ i jj, i < w → jj < n + 1 + 1 →
      gcAIdxAt w (n + 1) j i ≠ srcA_idx (cGcLocalCtrl w (n + 1) numWin) jj := by
    intro i jj hi hjj; simp only [gcAIdxAt, srcA_idx, cGcLocalCtrl, gcCtrl]; omega
  have h_ctrl_out : ∀ jj, jj < n + 1 + 1 →
      gcCtrl w (n + 1) numWin ≠ srcA_idx (cGcLocalCtrl w (n + 1) numWin) jj := by
    intro jj hjj; simp only [gcCtrl, srcA_idx, cGcLocalCtrl]; omega
  have h_ctrl_anc : ∀ i, i < w → gcCtrl w (n + 1) numWin ≠ gcCAnc w (n + 1) numWin i := by
    intro i hi; simp only [gcCtrl, gcCAnc]; omega
  simp only [cGcStepLookup]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (i) the adder BLOCK is framed: every lookup wire is ≥ gcYBase > every block wire
    intro k hk
    have hk3 : k < 3 * (n + 2) + 2 := hk
    rw [unaryQROMPos_frame (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
          (biasedTableValue a N (n + 1) w j) w (gcCtrl w (n + 1) numWin) 0 f k
          (fun jj _ => by
            simp only [srcA_idx, cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega)
          (fun i _ => by simp only [gcCAnc, gcYBase, adder_n_qubits]; omega)]
    exact hblk k hk
  · -- (i') the FLAG is framed (flag = adder_n_qubits (n+2) < gcYBase ≤ every lookup wire)
    rw [unaryQROMPos_frame (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
          (biasedTableValue a N (n + 1) w j) w (gcCtrl w (n + 1) numWin) 0 f
          (adder_n_qubits (n + 2))
          (fun jj _ => by
            simp only [srcA_idx, cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega)
          (fun i _ => by simp only [gcCAnc, gcYBase, adder_n_qubits]; omega)]
    exact hflag
  · -- (i'') the LOCAL CONTROL is framed (cGcLocalCtrl = gcCtrl + 1 ∉ source word ∪ AND-ancillas)
    rw [unaryQROMPos_frame (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
          (biasedTableValue a N (n + 1) w j) w (gcCtrl w (n + 1) numWin) 0 f
          (cGcLocalCtrl w (n + 1) numWin)
          (fun jj _ => by simp only [srcA_idx]; omega)
          (fun i hi => by simp only [cGcLocalCtrl, gcCtrl, gcCAnc]; omega)]
    exact hctrlv
  · -- (ii) the loaded SOURCE word: root ON + clean source ⇒ the biased addend's bits
    intro i hi
    rw [unaryQROMPos_selects_word (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
          (biasedTableValue a N (n + 1) w j) hpos_inj hc_inj w (gcCtrl w (n + 1) numWin) 0 f
          h_anc_out h_anc_addr h_addr_out h_ctrl_out h_ctrl_anc hcanc i hi,
        hsrc i hi, hroot, Bool.false_xor, Bool.true_and, Nat.zero_add]

/-- **The FULL physical controlled windowed step** — `cGcStepPhysWithAdder`'s
    lookup–adder–lookup frame with the adder slot filled by the CONCRETE
    `cGidneyModAddRegMeasuredPhysWithResiduals` at the step layout (control = `cGcLocalCtrl`,
    modulus = `N`): both Babbush lookups are the phase-perfect `cGcStepLookupPhys`, both
    measured-adder carry sweeps are the closed `gidneyAdderMeasuredPhys`, and the ONLY remaining
    physical parameters are the two residual channels `readWordClearPhys` / `flagClearPhys`
    (per adder pass: the read-word `mzList` clear and the final flag `mz`). -/
noncomputable def cGcStepPhysFull (dim w bits a N numWin j : Nat)
    (readWordClearPhys flagClearPhys : BaseCom dim) : BaseCom dim :=
  cGcStepPhysWithAdder dim w bits a N numWin j
    (cGidneyModAddRegMeasuredPhysWithResiduals dim bits N (cGcLocalCtrl w bits numWin)
      readWordClearPhys flagClearPhys)

/-- **★ THE cGcStep-LEVEL HEADLINE ★** — the ACTUAL physical `cGcStep` skeleton
    `cGcStepPhysFull` transports the off-diagonal outer product `|f₁⟩⟨f₂|` of two INDEPENDENT
    branches in step-input shape to the EXACT Boolean post-state outer product
    `|applyNat (cGcStep w (n+1) a N numWin j) f₁⟩⟨… f₂|`, with EVERYTHING discharged concretely
    EXCEPT the two named residual channels:

      • BOTH Babbush lookups: phase-perfect via `cGcStepLookupPhys_outer_on_clean` — NO
        `gcAIdxAt` (address) branch-agreement hypothesis, post-adder `gcCAnc` cleanliness
        DERIVED inside the plug theorem (`frame_ge` + `anc_cleared`), not assumed;
      • BOTH measured-adder carry sweeps: the closed ANDN-uncompute channel
        `gidneyAdderMeasuredPhys_outer_on_block`, block shapes DERIVED per branch
        (`cGcStep_postLookup_encoded` feeding `modAdd_seam`) — the loaded biased addend and its
        width bound come from `unaryQROMPos_selects_word` + `biasedTableValue_lt` (whence
        `hN : 0 < N`);
      • ONLY residuals: `h_readclear` (the read-word `mzList` — a loaded DATA word, class (b))
        and `h_flagclear` (the final flag `EGate.mz` — the data-dependent underflow bit, class
        (d)), stated VERBATIM on the exact intermediate states they fire on (innermost:
        `EGate.applyNat (cGcStepLookup …) fₖ`, the post-first-lookup branches).

    A Gidney-based semantic fill-in beyond QianXu/CainXu's specified construction;
    NOT paper-resource-faithful (conservative two-lookup accounting). -/
theorem cGcStepPhys_outer_with_two_residuals (dim w n a N numWin j : Nat)
    (x₁ cval₁ x₂ cval₂ : Nat)
    (readWordClearPhys flagClearPhys : BaseCom dim) (f₁ f₂ : Nat → Bool)
    (hw : 0 < w) (hj : j < numWin) (hdim0 : 0 < dim) (hN : 0 < N)
    (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (hx₁ : x₁ < 2 ^ (n + 2)) (hx₂ : x₂ < 2 ^ (n + 2))
    (hcv₁ : cval₁ = 0 ∨ cval₁ = 1) (hcv₂ : cval₂ = 0 ∨ cval₂ = 1)
    -- input block/register hypotheses (per branch; branches fully INDEPENDENT):
    (hblk₁ : ∀ k, k < adder_n_qubits (n + 2) → f₁ k = adder_input_F (n + 2) 0 x₁ k)
    (hblk₂ : ∀ k, k < adder_n_qubits (n + 2) → f₂ k = adder_input_F (n + 2) 0 x₂ k)
    (hflag₁ : f₁ (adder_n_qubits (n + 2)) = false)
    (hflag₂ : f₂ (adder_n_qubits (n + 2)) = false)
    (hroot₁ : f₁ (gcCtrl w (n + 1) numWin) = true)
    (hroot₂ : f₂ (gcCtrl w (n + 1) numWin) = true)
    (hctrlv₁ : f₁ (cGcLocalCtrl w (n + 1) numWin) = decide (cval₁ = 1))
    (hctrlv₂ : f₂ (cGcLocalCtrl w (n + 1) numWin) = decide (cval₂ = 1))
    (hsrc₁ : ∀ i, i < n + 2 → f₁ (srcA_idx (cGcLocalCtrl w (n + 1) numWin) i) = false)
    (hsrc₂ : ∀ i, i < n + 2 → f₂ (srcA_idx (cGcLocalCtrl w (n + 1) numWin) i) = false)
    (hcanc₁ : ∀ i, i < w → f₁ (gcCAnc w (n + 1) numWin i) = false)
    (hcanc₂ : ∀ i, i < w → f₂ (gcCAnc w (n + 1) numWin i) = false)
    -- residual channel (b): the read-word `mzList` clear, on the two post-first-add states of
    -- the adder pass entered from the post-first-lookup branches
    (h_readclear : c_eval readWordClearPhys
        (f_to_vec dim (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
            (Gate.applyNat (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 2))
              (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁)))
          * (f_to_vec dim (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
              (Gate.applyNat (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 2))
                (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂))))ᴴ)
      = f_to_vec dim (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
            (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
              (Gate.applyNat (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 2))
                (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁))))
        * (f_to_vec dim (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
            (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
              (Gate.applyNat (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 2))
                (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂)))))ᴴ)
    -- residual channel (d): the final flag `mz`, on the two post-unprepare states of the same
    -- adder pass
    (h_flagclear : c_eval flagClearPhys
        (f_to_vec dim (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
            (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
              (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                  (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                    (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                      (Gate.applyNat (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 2))
                        (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁))))))))
          * (f_to_vec dim (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
              (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                  (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                    (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                        (Gate.applyNat (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 2))
                          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂)))))))))ᴴ)
      = f_to_vec dim (Function.update
            (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
              (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                  (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                    (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                        (Gate.applyNat (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 2))
                          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁))))))))
            (adder_n_qubits (n + 2)) false)
        * (f_to_vec dim (Function.update
            (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
              (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                  (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                    (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                        (Gate.applyNat (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 2))
                          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂))))))))
            (adder_n_qubits (n + 2)) false))ᴴ) :
    c_eval (cGcStepPhysFull dim w (n + 1) a N numWin j readWordClearPhys flagClearPhys)
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (cGcStep w (n + 1) a N numWin j) f₁)
        * (f_to_vec dim (EGate.applyNat (cGcStep w (n + 1) a N numWin j) f₂))ᴴ := by
  -- per-branch: the post-first-lookup states are in source-encoded controlled-input shape
  obtain ⟨hblkL₁, hflagL₁, hctrlvL₁, hsrcL₁⟩ :=
    cGcStep_postLookup_encoded w n a N numWin j x₁ cval₁ f₁ hj
      hblk₁ hflag₁ hroot₁ hctrlv₁ hsrc₁ hcanc₁
  obtain ⟨hblkL₂, hflagL₂, hctrlvL₂, hsrcL₂⟩ :=
    cGcStep_postLookup_encoded w n a N numWin j x₂ cval₂ f₂ hj
      hblk₂ hflag₂ hroot₂ hctrlv₂ hsrc₂ hcanc₂
  -- layout bounds for the modular-adder skeleton at the step control
  have hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ cGcLocalCtrl w (n + 1) numWin := by
    simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega
  have hctrl_lt : cGcLocalCtrl w (n + 1) numWin < dim := by
    simp only [cGcLocalCtrl]; omega
  have hsrc_lt : ∀ i, i < n + 2 → srcA_idx (cGcLocalCtrl w (n + 1) numWin) i < dim := by
    intro i hi; simp only [srcA_idx, cGcLocalCtrl]; omega
  -- the loaded biased addends are below the adder width
  have hba₁ : biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f₁)
      < 2 ^ (n + 2) := biasedTableValue_lt a N (n + 1) w j _ hN
  have hba₂ : biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f₂)
      < 2 ^ (n + 2) := biasedTableValue_lt a N (n + 1) w j _ hN
  -- the adder slot: the §5 headline at the two post-first-lookup branches
  have h_adder := cGidneyModAddRegMeasuredPhysWithResiduals_outer dim n N
    (cGcLocalCtrl w (n + 1) numWin)
    x₁ (biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f₁)) cval₁
    x₂ (biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f₂)) cval₂
    readWordClearPhys flagClearPhys
    (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁)
    (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂)
    hctrl_ge hctrl_lt hsrc_lt hx₁ hba₁ hcv₁ hx₂ hba₂ hcv₂
    hblkL₁ hblkL₂ hflagL₁ hflagL₂ hctrlvL₁ hctrlvL₂ hsrcL₁ hsrcL₂
    h_readclear h_flagclear
  -- plug into the lookup–adder–lookup frame (cGcStepAdder is DEFEQ to the keystone at this ctrl)
  show c_eval (cGcStepPhysWithAdder dim w (n + 1) a N numWin j
      (cGidneyModAddRegMeasuredPhysWithResiduals dim (n + 1) N
        (cGcLocalCtrl w (n + 1) numWin) readWordClearPhys flagClearPhys))
      (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ) = _
  exact cGcStepPhysWithAdder_outer_of_cGcStepAdder dim w n a N numWin j
    (cGidneyModAddRegMeasuredPhysWithResiduals dim (n + 1) N
      (cGcLocalCtrl w (n + 1) numWin) readWordClearPhys flagClearPhys)
    hw hj hdim0 hdim f₁ f₂ hcanc₁ hcanc₂ h_adder

/-! ## §7. CLOSING the read-word residual — the read word at `mzList` fire time is a PLAIN AND
    of two LIVE wires.

    The class-(b) narrative ("the read word holds the loaded biased addend — a DATA word") is
    true of the UNCONTROLLED `gidneyModAddRegMeasured`, but in THIS controlled skeleton the read
    word is written by the mask `ctrl ∧ srcA` and the measured adder RESTORES the read register
    to that input (`gidneyAdderMeasured_read`), while `ctrl` and the source word sit strictly
    ABOVE the adder block and are untouched.  So at the read-word `mzList` fire time each read
    bit is `S2 (read_idx i) = S2 ctrl && S2 (srcA_idx ctrl i)` — a plain AND of two LIVE wires —
    and the physical clear is a cascade of the ORIGINAL Gidney measured-AND uncompute
    (`MeasuredANDWordPhys.measANDWordClearPhys`), NOT a `measWordUncompute`/`phaseLookup`-style
    lookup-word channel.  This section derives that seam fact and plugs the cascade into both
    headlines, leaving ONLY the flag `mz` as a residual channel. -/

open FormalRV.Shor.MeasuredANDWordPhys (measANDWordClearPhys measANDWordClearPhys_outer)

/-- **The S2-level AND shape of the read word.**  At the read-word `mzList` fire time — the
    post-FIRST-adder state `S2 = adder ∘ mask ∘ f` — each read bit holds the RESTORED mask word:

      `S2 (read_idx i) = S2 ctrl && S2 (srcA_idx ctrl i)`,

    a PLAIN AND of two LIVE wires: the measured adder restores the read register to its input
    `mask = ctrl ∧ srcA` (`gidneyAdderMeasured_read`, transported to the live branch state by
    `EGate.applyNat_congr_lt` + the `modAdd_seam` block shape), while `ctrl` and the source word
    are framed — above the adder's tight footprint `3(n+2)`
    (`EGate_boundedBy_preserves_ge` + `gidneyAdderMeasured_boundedBy_tight`) and not read wires
    (`ctrlMaskRead_preserves_non_read`).  Per branch; NO cross-branch agreement. -/
theorem modAdd_seam_S2_read_AND (n ctrl x ba cval : Nat) (f : Nat → Bool)
    (hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ ctrl)
    (hx : x < 2 ^ (n + 2)) (hba : ba < 2 ^ (n + 2))
    (hblk : ∀ k, k < adder_n_qubits (n + 2) → f k = adder_input_F (n + 2) 0 x k)
    (hflag : f (adder_n_qubits (n + 2)) = false)
    (hctrlv : f ctrl = decide (cval = 1))
    (hsrc : ∀ i, i < n + 2 → f (srcA_idx ctrl i) = ba.testBit i) :
    ∀ i, i < n + 2 →
      EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
          (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f) (read_idx i)
        = (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
              (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f) ctrl
           && EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
              (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f) (srcA_idx ctrl i)) := by
  intro i hi
  have hctrl_ge' : 3 * (n + 2) + 2 + 1 ≤ ctrl := hctrl_ge
  -- the first-adder ENTRY block shape, from the existing seam (p is irrelevant here)
  have hS1blk :=
    (modAdd_seam n 0 ctrl x ba cval f hctrl_ge hx hba hblk hflag hctrlv hsrc).1
  set mask := if cval = 1 then ba else 0 with hmask
  have hmask_lt : mask < 2 ^ (n + 2) := by
    rw [hmask]; split
    · exact hba
    · exact Nat.two_pow_pos _
  set S1 := Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f with hS1def
  -- the read bit: transported to the encoded run, where the adder RESTORES read = mask
  have hread : EGate.applyNat (gidneyAdderMeasured (n + 2) 0) S1 (read_idx i)
      = mask.testBit i := by
    rw [EGate.applyNat_congr_lt (adder_n_qubits (n + 2)) (gidneyAdderMeasured (n + 2) 0)
          (gidneyAdderMeasured_boundedBy n 0) S1 (adder_input_F (n + 2) mask x) hS1blk
          (read_idx i) (by simp only [read_idx, adder_n_qubits]; omega)]
    exact gidneyAdderMeasured_read n mask x 0 hmask_lt hx i hi
  -- ctrl and the source word: above the adder's tight bound, not read wires — fully framed
  have hframe : ∀ q, 3 * (n + 2) ≤ q → (∀ j, j < n + 2 → q ≠ read_idx j) →
      EGate.applyNat (gidneyAdderMeasured (n + 2) 0) S1 q = f q := by
    intro q hq hqr
    rw [FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.EGate_boundedBy_preserves_ge
          (3 * (n + 2)) (gidneyAdderMeasured (n + 2) 0)
          (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_boundedBy_tight n 0) S1 q hq,
        hS1def]
    exact ctrlMaskRead_preserves_non_read ctrl (n + 2) f q hqr
  have hctrl_val : EGate.applyNat (gidneyAdderMeasured (n + 2) 0) S1 ctrl
      = decide (cval = 1) := by
    rw [hframe ctrl (by omega) (fun j hj => by simp only [read_idx]; omega), hctrlv]
  have hsrc_val : EGate.applyNat (gidneyAdderMeasured (n + 2) 0) S1 (srcA_idx ctrl i)
      = ba.testBit i := by
    rw [hframe (srcA_idx ctrl i) (by simp only [srcA_idx]; omega)
          (fun j hj => by simp only [srcA_idx, read_idx]; omega),
        hsrc i hi]
  rw [hread, hctrl_val, hsrc_val, hmask]
  by_cases hcv : cval = 1
  · rw [if_pos hcv, decide_eq_true hcv, Bool.true_and]
  · rw [if_neg hcv, Nat.zero_testBit, decide_eq_false hcv, Bool.false_and]

/-- **The controlled measured modular adder with the read-word residual CLOSED**: the
    `readWordClearPhys` slot of the two-residual skeleton is filled by the measured-AND
    word-clear cascade `measANDWordClearPhys` (per bit: the ORIGINAL Gidney
    `measANDUncompute ctrl (srcA_idx ctrl i) (read_idx i)`), leaving ONLY the flag channel. -/
noncomputable def cGidneyModAddRegMeasuredPhysFlagOnly (dim bits p ctrl : Nat)
    (flagClearPhys : BaseCom dim) : BaseCom dim :=
  cGidneyModAddRegMeasuredPhysWithResiduals dim bits p ctrl
    (measANDWordClearPhys dim ctrl (srcA_idx ctrl) read_idx (bits + 1)) flagClearPhys

/-- **★ THE HEADLINE, READ-WORD RESIDUAL CLOSED ★** — same statement as
    `cGidneyModAddRegMeasuredPhysWithResiduals_outer` but with `h_readclear` DISCHARGED:
    `modAdd_seam_S2_read_AND` shows the read word at fire time is the plain AND
    `S2 ctrl && S2 (srcA_idx ctrl i)` of two live wires, so the measured-AND word-clear cascade
    realizes the read-word `mzList` phase-perfectly (`measANDWordClearPhys_outer`).  ONLY the
    final flag `mz` (class (d) — the data-dependent underflow bit) remains as a residual
    channel hypothesis. -/
theorem cGidneyModAddRegMeasuredPhysFlagOnly_outer
    (dim n p ctrl x₁ ba₁ cval₁ x₂ ba₂ cval₂ : Nat)
    (flagClearPhys : BaseCom dim) (f₁ f₂ : Nat → Bool)
    (hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ ctrl) (hctrl_lt : ctrl < dim)
    (hsrc_lt : ∀ i, i < n + 2 → srcA_idx ctrl i < dim)
    (hx₁ : x₁ < 2 ^ (n + 2)) (hba₁ : ba₁ < 2 ^ (n + 2)) (hcv₁ : cval₁ = 0 ∨ cval₁ = 1)
    (hx₂ : x₂ < 2 ^ (n + 2)) (hba₂ : ba₂ < 2 ^ (n + 2)) (hcv₂ : cval₂ = 0 ∨ cval₂ = 1)
    (hblk₁ : ∀ k, k < adder_n_qubits (n + 2) → f₁ k = adder_input_F (n + 2) 0 x₁ k)
    (hblk₂ : ∀ k, k < adder_n_qubits (n + 2) → f₂ k = adder_input_F (n + 2) 0 x₂ k)
    (hflag₁ : f₁ (adder_n_qubits (n + 2)) = false)
    (hflag₂ : f₂ (adder_n_qubits (n + 2)) = false)
    (hctrlv₁ : f₁ ctrl = decide (cval₁ = 1)) (hctrlv₂ : f₂ ctrl = decide (cval₂ = 1))
    (hsrc₁ : ∀ i, i < n + 2 → f₁ (srcA_idx ctrl i) = ba₁.testBit i)
    (hsrc₂ : ∀ i, i < n + 2 → f₂ (srcA_idx ctrl i) = ba₂.testBit i)
    -- residual channel (d): the final flag `mz`, on the two post-unprepare states
    (h_flagclear : c_eval flagClearPhys
        (f_to_vec dim (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
            (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
              (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
                (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                  (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                    (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                      (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₁)))))))
          * (f_to_vec dim (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
              (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
                  (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                    (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                        (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₂))))))))ᴴ)
      = f_to_vec dim (Function.update
            (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
              (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
                  (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                    (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                        (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₁)))))))
            (adder_n_qubits (n + 2)) false)
        * (f_to_vec dim (Function.update
            (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
              (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
                  (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                    (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                        (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₂)))))))
            (adder_n_qubits (n + 2)) false))ᴴ) :
    c_eval (cGidneyModAddRegMeasuredPhysFlagOnly dim (n + 1) p ctrl flagClearPhys)
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl) f₁)
        * (f_to_vec dim (EGate.applyNat (cGidneyModAddRegMeasured (n + 1) p ctrl) f₂))ᴴ := by
  have hctrl_ge' : 3 * (n + 2) + 2 + 1 ≤ ctrl := hctrl_ge
  -- wire bounds/disjointness for the measured-AND word-clear cascade
  have hcLt : ∀ i, i < n + 2 → read_idx i < dim := by
    intro i hi; simp only [read_idx]; omega
  have hCB : ∀ i j, i < n + 2 → j < n + 2 → read_idx i ≠ srcA_idx ctrl j := by
    intro i j hi hj; simp only [read_idx, srcA_idx]; omega
  have hCC : ∀ i j, i < n + 2 → j < n + 2 → i ≠ j → read_idx i ≠ read_idx j := by
    intro i j _ _ hij; simp only [read_idx]; omega
  have hCctrl : ∀ i, i < n + 2 → read_idx i ≠ ctrl := by
    intro i hi; simp only [read_idx]; omega
  have hBctrl : ∀ i, i < n + 2 → srcA_idx ctrl i ≠ ctrl := by
    intro i hi; simp only [srcA_idx]; omega
  -- the S2-level AND shape on each branch (the read word is RESTORED to ctrl ∧ srcA)
  have hand₁ := modAdd_seam_S2_read_AND n ctrl x₁ ba₁ cval₁ f₁
    hctrl_ge hx₁ hba₁ hblk₁ hflag₁ hctrlv₁ hsrc₁
  have hand₂ := modAdd_seam_S2_read_AND n ctrl x₂ ba₂ cval₂ f₂
    hctrl_ge hx₂ hba₂ hblk₂ hflag₂ hctrlv₂ hsrc₂
  -- the read-word residual channel, DISCHARGED by the measured-AND word-clear cascade
  have h_readclear := measANDWordClearPhys_outer dim ctrl (srcA_idx ctrl) read_idx (n + 2)
    hctrl_lt hsrc_lt hcLt hCB hCC hCctrl hBctrl
    (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
      (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₁))
    (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
      (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f₂))
    hand₁ hand₂
  exact cGidneyModAddRegMeasuredPhysWithResiduals_outer dim n p ctrl x₁ ba₁ cval₁ x₂ ba₂ cval₂
    (measANDWordClearPhys dim ctrl (srcA_idx ctrl) read_idx (n + 2)) flagClearPhys f₁ f₂
    hctrl_ge hctrl_lt hsrc_lt hx₁ hba₁ hcv₁ hx₂ hba₂ hcv₂
    hblk₁ hblk₂ hflag₁ hflag₂ hctrlv₁ hctrlv₂ hsrc₁ hsrc₂ h_readclear h_flagclear

/-- **The FULL physical controlled windowed step with the read-word residual CLOSED**:
    `cGcStepPhysFull` with the `readWordClearPhys` slot filled by the measured-AND word-clear
    cascade at the step layout (control = `cGcLocalCtrl`), leaving ONLY the flag channel. -/
noncomputable def cGcStepPhysFlagOnly (dim w bits a N numWin j : Nat)
    (flagClearPhys : BaseCom dim) : BaseCom dim :=
  cGcStepPhysFull dim w bits a N numWin j
    (measANDWordClearPhys dim (cGcLocalCtrl w bits numWin)
      (srcA_idx (cGcLocalCtrl w bits numWin)) read_idx (bits + 1))
    flagClearPhys

/-- **★ THE cGcStep-LEVEL HEADLINE, READ-WORD RESIDUAL CLOSED ★** — same statement as
    `cGcStepPhys_outer_with_two_residuals` but with `h_readclear` DISCHARGED: the post-lookup
    branch shapes (`cGcStep_postLookup_encoded`) feed `modAdd_seam_S2_read_AND`, so each read
    bit at fire time is the plain AND `S2 (cGcLocalCtrl) && S2 (srcA_idx …)` of two live wires
    and the measured-AND word-clear cascade realizes the read-word `mzList` phase-perfectly.
    ONLY the final flag `mz` remains as a residual channel hypothesis, restated VERBATIM on the
    exact post-unprepare intermediate states.  A Gidney-based semantic fill-in beyond
    QianXu/CainXu; NOT paper-resource-faithful. -/
theorem cGcStepPhys_outer_with_flag_residual_only (dim w n a N numWin j : Nat)
    (x₁ cval₁ x₂ cval₂ : Nat)
    (flagClearPhys : BaseCom dim) (f₁ f₂ : Nat → Bool)
    (hw : 0 < w) (hj : j < numWin) (hdim0 : 0 < dim) (hN : 0 < N)
    (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (hx₁ : x₁ < 2 ^ (n + 2)) (hx₂ : x₂ < 2 ^ (n + 2))
    (hcv₁ : cval₁ = 0 ∨ cval₁ = 1) (hcv₂ : cval₂ = 0 ∨ cval₂ = 1)
    -- input block/register hypotheses (per branch; branches fully INDEPENDENT):
    (hblk₁ : ∀ k, k < adder_n_qubits (n + 2) → f₁ k = adder_input_F (n + 2) 0 x₁ k)
    (hblk₂ : ∀ k, k < adder_n_qubits (n + 2) → f₂ k = adder_input_F (n + 2) 0 x₂ k)
    (hflag₁ : f₁ (adder_n_qubits (n + 2)) = false)
    (hflag₂ : f₂ (adder_n_qubits (n + 2)) = false)
    (hroot₁ : f₁ (gcCtrl w (n + 1) numWin) = true)
    (hroot₂ : f₂ (gcCtrl w (n + 1) numWin) = true)
    (hctrlv₁ : f₁ (cGcLocalCtrl w (n + 1) numWin) = decide (cval₁ = 1))
    (hctrlv₂ : f₂ (cGcLocalCtrl w (n + 1) numWin) = decide (cval₂ = 1))
    (hsrc₁ : ∀ i, i < n + 2 → f₁ (srcA_idx (cGcLocalCtrl w (n + 1) numWin) i) = false)
    (hsrc₂ : ∀ i, i < n + 2 → f₂ (srcA_idx (cGcLocalCtrl w (n + 1) numWin) i) = false)
    (hcanc₁ : ∀ i, i < w → f₁ (gcCAnc w (n + 1) numWin i) = false)
    (hcanc₂ : ∀ i, i < w → f₂ (gcCAnc w (n + 1) numWin i) = false)
    -- residual channel (d): the final flag `mz`, on the two post-unprepare states of the
    -- adder pass entered from the post-first-lookup branches
    (h_flagclear : c_eval flagClearPhys
        (f_to_vec dim (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
            (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
              (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                  (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                    (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                      (Gate.applyNat (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 2))
                        (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁))))))))
          * (f_to_vec dim (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
              (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                  (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                    (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                        (Gate.applyNat (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 2))
                          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂)))))))))ᴴ)
      = f_to_vec dim (Function.update
            (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
              (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                  (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                    (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                        (Gate.applyNat (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 2))
                          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁))))))))
            (adder_n_qubits (n + 2)) false)
        * (f_to_vec dim (Function.update
            (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
              (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                  (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
                    (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                      (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                        (Gate.applyNat (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 2))
                          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂))))))))
            (adder_n_qubits (n + 2)) false))ᴴ) :
    c_eval (cGcStepPhysFlagOnly dim w (n + 1) a N numWin j flagClearPhys)
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (cGcStep w (n + 1) a N numWin j) f₁)
        * (f_to_vec dim (EGate.applyNat (cGcStep w (n + 1) a N numWin j) f₂))ᴴ := by
  -- layout bounds at the step control
  have hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ cGcLocalCtrl w (n + 1) numWin := by
    simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega
  have hctrl_ge' : 3 * (n + 2) + 2 + 1 ≤ cGcLocalCtrl w (n + 1) numWin := hctrl_ge
  have hctrl_lt : cGcLocalCtrl w (n + 1) numWin < dim := by
    simp only [cGcLocalCtrl]; omega
  have hsrc_lt : ∀ i, i < n + 2 → srcA_idx (cGcLocalCtrl w (n + 1) numWin) i < dim := by
    intro i hi; simp only [srcA_idx, cGcLocalCtrl]; omega
  -- per-branch: the post-first-lookup states are in source-encoded controlled-input shape
  obtain ⟨hblkL₁, hflagL₁, hctrlvL₁, hsrcL₁⟩ :=
    cGcStep_postLookup_encoded w n a N numWin j x₁ cval₁ f₁ hj
      hblk₁ hflag₁ hroot₁ hctrlv₁ hsrc₁ hcanc₁
  obtain ⟨hblkL₂, hflagL₂, hctrlvL₂, hsrcL₂⟩ :=
    cGcStep_postLookup_encoded w n a N numWin j x₂ cval₂ f₂ hj
      hblk₂ hflag₂ hroot₂ hctrlv₂ hsrc₂ hcanc₂
  -- the loaded biased addends are below the adder width
  have hba₁ : biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f₁)
      < 2 ^ (n + 2) := biasedTableValue_lt a N (n + 1) w j _ hN
  have hba₂ : biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f₂)
      < 2 ^ (n + 2) := biasedTableValue_lt a N (n + 1) w j _ hN
  -- the S2-level AND shape on the post-lookup branches (read word RESTORED to ctrl ∧ srcA)
  have hand₁ := modAdd_seam_S2_read_AND n (cGcLocalCtrl w (n + 1) numWin) x₁
    (biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f₁)) cval₁
    (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁)
    hctrl_ge hx₁ hba₁ hblkL₁ hflagL₁ hctrlvL₁ hsrcL₁
  have hand₂ := modAdd_seam_S2_read_AND n (cGcLocalCtrl w (n + 1) numWin) x₂
    (biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f₂)) cval₂
    (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂)
    hctrl_ge hx₂ hba₂ hblkL₂ hflagL₂ hctrlvL₂ hsrcL₂
  -- wire bounds/disjointness for the word-clear cascade at the step control
  have hcLt : ∀ i, i < n + 2 → read_idx i < dim := by
    intro i hi; simp only [read_idx]; omega
  have hCB : ∀ i i', i < n + 2 → i' < n + 2 →
      read_idx i ≠ srcA_idx (cGcLocalCtrl w (n + 1) numWin) i' := by
    intro i i' hi hi'; simp only [read_idx, srcA_idx]; omega
  have hCC : ∀ i i', i < n + 2 → i' < n + 2 → i ≠ i' → read_idx i ≠ read_idx i' := by
    intro i i' _ _ hii'; simp only [read_idx]; omega
  have hCctrl : ∀ i, i < n + 2 → read_idx i ≠ cGcLocalCtrl w (n + 1) numWin := by
    intro i hi; simp only [read_idx]; omega
  have hBctrl : ∀ i, i < n + 2 →
      srcA_idx (cGcLocalCtrl w (n + 1) numWin) i ≠ cGcLocalCtrl w (n + 1) numWin := by
    intro i hi; simp only [srcA_idx]; omega
  -- the read-word residual channel, DISCHARGED by the measured-AND word-clear cascade
  have h_readclear := measANDWordClearPhys_outer dim (cGcLocalCtrl w (n + 1) numWin)
    (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) read_idx (n + 2)
    hctrl_lt hsrc_lt hcLt hCB hCC hCctrl hBctrl
    (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
      (Gate.applyNat (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 2))
        (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁)))
    (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
      (Gate.applyNat (ctrlMaskRead (cGcLocalCtrl w (n + 1) numWin) (n + 2))
        (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂)))
    hand₁ hand₂
  exact cGcStepPhys_outer_with_two_residuals dim w n a N numWin j x₁ cval₁ x₂ cval₂
    (measANDWordClearPhys dim (cGcLocalCtrl w (n + 1) numWin)
      (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) read_idx (n + 2))
    flagClearPhys f₁ f₂ hw hj hdim0 hN hdim hx₁ hx₂ hcv₁ hcv₂
    hblk₁ hblk₂ hflag₁ hflag₂ hroot₁ hroot₂ hctrlv₁ hctrlv₂ hsrc₁ hsrc₂ hcanc₁ hcanc₂
    h_readclear h_flagclear

/-! ## §8. THE FLAG SEAM — the Boolean value on the flag wire at its `EGate.mz` fire time.

    `modAdd_seam_S7_flag` derives, on the EXACT post-unprepare chain the residual channel
    `h_flagclear` fires on (S7 = prep ∘ adder ∘ prep ∘ CX ∘ mzList ∘ adder ∘ mask ∘ f), the
    value the flag wire holds: the top bit `v1.testBit (n+1)` of the first-add value
    `v1 = ((if cval = 1 then ba else 0) + x) % 2^(n+2)`.  The flag starts `false` (input
    hypothesis), is framed by the mask (`ctrlMaskRead_preserves_non_read`), by BOTH adders
    (`gidneyAdderMeasured_boundedBy_tight` + `EGate_boundedBy_preserves_ge`: the flag
    `adder_n_qubits (n+2) = 3(n+2)+2` sits at/above the tight footprint `3(n+2)`), by the
    read-word `mzList` (the flag is not a read wire) and by both masked prepares
    (`prepareMaskedP_preserves_outside`: they write read wires only); it is SET exactly once,
    by the flag-copy CX, to the S3 top target bit (the transported
    `gidneyAdderMeasured_correct` target value).  Per branch; NO cross-branch agreement.

    `flag_eq_le_comparison` is the pure-Nat IN-SPEC identity: with the biased addend
    `2^W − (N − b)`, that top bit IS the comparison `b ≤ (x + b) % N` (no underflow of the
    biased add ⟺ the mod-`N` sum did not wrap ⟺ the final sum still dominates `b`).
    `modAdd_seam_S7_flag_comparison` ties the two at the biased-addend instantiation
    (`ba := 2^(n+2) − (N' − b)`, `cval = 1`) the mod-`N` runs use. -/

/-- **The S7-level flag value.**  At the final flag `EGate.mz` fire time — the post-unprepare
    state S7, VERBATIM the state the residual channel `h_flagclear` of
    `cGidneyModAddRegMeasuredPhysWithResiduals_outer` fires on — the flag wire
    `adder_n_qubits (n+2)` holds the UNDERFLOW BIT of the first (biased) add:

      `v1.testBit (n+1)`  where  `v1 = ((if cval = 1 then ba else 0) + x) % 2^(n+2)`. -/
theorem modAdd_seam_S7_flag (n p ctrl x ba cval : Nat) (f : Nat → Bool)
    (hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ ctrl)
    (hx : x < 2 ^ (n + 2)) (hba : ba < 2 ^ (n + 2))
    (hblk : ∀ k, k < adder_n_qubits (n + 2) → f k = adder_input_F (n + 2) 0 x k)
    (hflag : f (adder_n_qubits (n + 2)) = false)
    (hctrlv : f ctrl = decide (cval = 1))
    (hsrc : ∀ i, i < n + 2 → f (srcA_idx ctrl i) = ba.testBit i) :
    Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
        (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
          (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
            (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
              (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                  (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f))))))
        (adder_n_qubits (n + 2))
      = (((if cval = 1 then ba else 0) + x) % 2 ^ (n + 2)).testBit (n + 1) := by
  have hctrl_ge' : 3 * (n + 2) + 2 + 1 ≤ ctrl := hctrl_ge
  -- the flag wire is never a read wire (of the mask cascade, the mzList, or the prepares)
  have hflag_read : ∀ i, i < n + 2 → adder_n_qubits (n + 2) ≠ read_idx i := by
    intro i hi; simp only [adder_n_qubits, read_idx]; omega
  have notin_read : ∀ q : Nat, (∀ i, i < n + 2 → q ≠ read_idx i) →
      q ∉ (List.range (n + 2)).map read_idx := by
    intro q hq hmem
    obtain ⟨i, hir, hqi⟩ := List.mem_map.mp hmem
    exact hq i (List.mem_range.mp hir) hqi.symm
  -- the S1 block shape from the existing seam (first adder entry = encoded (mask, x))
  have hS1blk := (modAdd_seam n p ctrl x ba cval f hctrl_ge hx hba hblk hflag hctrlv hsrc).1
  set mask := if cval = 1 then ba else 0 with hmask
  have hmask_lt : mask < 2 ^ (n + 2) := by
    rw [hmask]; split
    · exact hba
    · exact Nat.two_pow_pos _
  set v1 := (mask + x) % 2 ^ (n + 2) with hv1
  -- name the intermediate states (folds the goal too)
  set S1 := Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f with hS1def
  set S2 := EGate.applyNat (gidneyAdderMeasured (n + 2) 0) S1 with hS2def
  set S3 := EGate.applyNat (mzList ((List.range (n + 2)).map read_idx)) S2 with hS3def
  set S4 := Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2))) S3 with hS4def
  set S5 := Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p) S4 with hS5def
  set S6 := EGate.applyNat (gidneyAdderMeasured (n + 2) 0) S5 with hS6def
  -- S1: the flag starts false — the mask cascade writes read wires only
  have hS1flag : S1 (adder_n_qubits (n + 2)) = false := by
    rw [hS1def, ctrlMaskRead_preserves_non_read ctrl (n + 2) f (adder_n_qubits (n + 2))
          (fun j hj => by simp only [adder_n_qubits, read_idx]; omega), hflag]
  -- S2: the first adder frames the flag (tight footprint 3(n+2) ≤ flag)
  have hS2flag : S2 (adder_n_qubits (n + 2)) = false := by
    rw [hS2def,
        FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.EGate_boundedBy_preserves_ge
          (3 * (n + 2)) (gidneyAdderMeasured (n + 2) 0)
          (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_boundedBy_tight n 0) S1
          (adder_n_qubits (n + 2)) (by simp only [adder_n_qubits]; omega)]
    exact hS1flag
  -- S2: the top target bit holds `v1.testBit (n+1)` — transported to the ENCODED run
  have htrans : S2 (target_idx (n + 1))
      = EGate.applyNat (gidneyAdderMeasured (n + 2) 0) (adder_input_F (n + 2) mask x)
          (target_idx (n + 1)) := by
    rw [hS2def]
    exact EGate.applyNat_congr_lt (adder_n_qubits (n + 2)) (gidneyAdderMeasured (n + 2) 0)
      (gidneyAdderMeasured_boundedBy n 0) S1 (adder_input_F (n + 2) mask x) hS1blk
      (target_idx (n + 1)) (by simp only [target_idx, adder_n_qubits]; omega)
  have hS2_tgt_top : S2 (target_idx (n + 1)) = v1.testBit (n + 1) := by
    rw [htrans, (gidneyAdderMeasured_correct n mask x 0 hmask_lt hx (n + 1) (by omega)).1]
    simp only [adder_sum_bit_classical]
    rw [hv1, Nat.testBit_mod_two_pow, decide_eq_true (show n + 1 < n + 2 by omega),
        Bool.true_and]
  -- S3: the read-word measure leaves both the flag and the top target untouched
  have hS3flag : S3 (adder_n_qubits (n + 2)) = false := by
    rw [hS3def, applyNat_mzList_preserves _ S2 (notin_read _ hflag_read)]
    exact hS2flag
  have hS3_tgt_top : S3 (target_idx (n + 1)) = v1.testBit (n + 1) := by
    rw [hS3def, applyNat_mzList_preserves _ S2
          (notin_read _ (fun i _ => by simp only [target_idx, read_idx]; omega))]
    exact hS2_tgt_top
  -- S4: the flag-copy CX SETS the flag to the underflow bit
  have hS4flag : S4 (adder_n_qubits (n + 2)) = v1.testBit (n + 1) := by
    rw [hS4def, Gate.applyNat_CX, update_eq, hS3flag, Bool.false_xor, hS3_tgt_top]
  -- S5: the masked prepare writes read wires only — flag framed
  have hS5flag : S5 (adder_n_qubits (n + 2)) = v1.testBit (n + 1) := by
    rw [hS5def, prepareMaskedP_preserves_outside (adder_n_qubits (n + 2)) (n + 2) p S4
          (adder_n_qubits (n + 2)) hflag_read hflag_read]
    exact hS4flag
  -- S6: the second adder frames the flag again
  have hS6flag : S6 (adder_n_qubits (n + 2)) = v1.testBit (n + 1) := by
    rw [hS6def,
        FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.EGate_boundedBy_preserves_ge
          (3 * (n + 2)) (gidneyAdderMeasured (n + 2) 0)
          (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_boundedBy_tight n 0) S5
          (adder_n_qubits (n + 2)) (by simp only [adder_n_qubits]; omega)]
    exact hS5flag
  -- S7: the masked UN-prepare frames the flag once more — the fire-time value is the bit
  rw [prepareMaskedP_preserves_outside (adder_n_qubits (n + 2)) (n + 2) p S6
        (adder_n_qubits (n + 2)) hflag_read hflag_read]
  exact hS6flag

/-- **The pure-Nat IN-SPEC flag identity.**  With the biased addend `mask = 2^W − (N − b)`
    (`0 < N ≤ 2^(W−1)`, `b < N`, `x < N`), the top bit of the width-`W` sum
    `v1 = (mask + x) % 2^W` IS the comparison `b ≤ (x + b) % N`:

      • `x + b < N` (mod-`N` sum does not wrap): `v1 = 2^W − N + (b + x) ∈ [2^(W−1), 2^W)`,
        top bit `true`; and `(x + b) % N = x + b ≥ b` ✓;
      • `x + b ≥ N` (wraps): `v1 = b + x − N < N ≤ 2^(W−1)`, top bit `false`; and
        `(x + b) % N = x + b − N < b` (since `x < N`) ✓. -/
theorem flag_eq_le_comparison (W N b x : Nat)
    (hN : 0 < N) (hNW : N ≤ 2 ^ (W - 1)) (hb : b < N) (hx : x < N) (hW : 1 ≤ W) :
    (((2 ^ W - (N - b)) + x) % 2 ^ W).testBit (W - 1)
      = decide (b ≤ ((x + b) % N)) := by
  obtain ⟨m, rfl⟩ : ∃ m, W = m + 1 := ⟨W - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hNW ⊢
  have hK : 0 < 2 ^ m := Nat.two_pow_pos m
  have hpow : (2 : Nat) ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
  rw [hpow]
  by_cases hcase : x + b < N
  · -- no wrap: v1 = 2·2^m − N + (b+x) ∈ [2^m, 2·2^m) — top bit TRUE; b ≤ x+b ✓
    rw [Nat.mod_eq_of_lt (show 2 * 2 ^ m - (N - b) + x < 2 * 2 ^ m by omega),
        testBit_top_eq_threshold m (2 * 2 ^ m - (N - b) + x) (by rw [hpow]; omega),
        Nat.mod_eq_of_lt hcase,
        decide_eq_true (show 2 ^ m ≤ 2 * 2 ^ m - (N - b) + x by omega),
        decide_eq_true (show b ≤ x + b by omega)]
  · -- wrap: v1 = x + b − N < N ≤ 2^m — top bit FALSE; b ≤ x+b−N ⟺ N ≤ x fails (x < N) ✓
    rw [show 2 * 2 ^ m - (N - b) + x = 2 * 2 ^ m + (x + b - N) by omega,
        Nat.add_mod_left,
        Nat.mod_eq_of_lt (show x + b - N < 2 * 2 ^ m by omega),
        Nat.testBit_lt_two_pow (show x + b - N < 2 ^ m by omega),
        Nat.mod_eq_sub_mod (show N ≤ x + b by omega),
        Nat.mod_eq_of_lt (show x + b - N < N by omega),
        decide_eq_false (show ¬ b ≤ x + b - N by omega)]

/-- **The WIRE-LEVEL flag/comparison identity.**  `flag_eq_le_comparison` restated on the raw
    values a comparator fixup reads off the S7 registers — the biased addend `ba` given
    IMPLICITLY (`2^(n+2) − N ≤ ba < 2^(n+2)` with residue `ba − (2^(n+2) − N) < N`), the
    first-add value `v1 = (ba + x) % 2^(n+2)` and the S7 target value `(v1 + pm) % 2^(n+2)`:
    the fire-time flag bit IS the comparison of `ba` against the RE-BIASED final target
    value. -/
theorem flag_comparison_wirelevel (n N ba x : Nat) (hN : 0 < N) (hNW : N ≤ 2 ^ (n + 1))
    (hx : x < N) (hbias : 2 ^ (n + 2) - N ≤ ba) (hba : ba < 2 ^ (n + 2))
    (hbaN : ba - (2 ^ (n + 2) - N) < N) :
    ((ba + x) % 2 ^ (n + 2)).testBit (n + 1)
      = decide (ba ≤ ((((ba + x) % 2 ^ (n + 2))
            + (if ((ba + x) % 2 ^ (n + 2)).testBit (n + 1) then N % 2 ^ (n + 2) else 0))
              % 2 ^ (n + 2)) + (2 ^ (n + 2) - N)) := by
  have hK : (0 : Nat) < 2 ^ (n + 1) := Nat.two_pow_pos _
  have hpow : (2 : Nat) ^ (n + 2) = 2 * 2 ^ (n + 1) := by
    rw [show n + 2 = n + 1 + 1 from rfl, Nat.pow_succ]; omega
  set b := ba - (2 ^ (n + 2) - N) with hbdef
  have hba_eq : ba = 2 ^ (n + 2) - (N - b) := by omega
  have hidx : n + 2 - 1 = n + 1 := by omega
  -- the fire-time top bit IS the in-spec comparison `b ≤ (x + b) % N` (§8's identity, W := n+2)
  have hkey : ((ba + x) % 2 ^ (n + 2)).testBit (n + 1) = decide (b ≤ (x + b) % N) := by
    have h := flag_eq_le_comparison (n + 2) N b x hN (by rw [hidx]; exact hNW) hbaN hx (by omega)
    rw [hidx, ← hba_eq] at h
    exact h
  -- the S7 target value IS the in-spec mod-N sum `(x + b) % N`
  have hval : (((ba + x) % 2 ^ (n + 2))
        + (if ((ba + x) % 2 ^ (n + 2)).testBit (n + 1) then N % 2 ^ (n + 2) else 0))
          % 2 ^ (n + 2) = (x + b) % N := by
    by_cases hcase : x + b < N
    · -- no wrap: v1 = 2^(n+2) − N + (b+x), top bit SET, pm = N — the sum re-wraps to b+x
      have hv1 : (ba + x) % 2 ^ (n + 2) = 2 ^ (n + 2) - N + (b + x) := by
        rw [Nat.mod_eq_of_lt (show ba + x < 2 ^ (n + 2) by omega)]
        omega
      have htop : ((ba + x) % 2 ^ (n + 2)).testBit (n + 1) = true := by
        rw [hv1, testBit_top_eq_threshold (n + 1) (2 ^ (n + 2) - N + (b + x))
              (show 2 ^ (n + 2) - N + (b + x) < 2 ^ (n + 2) by omega)]
        exact decide_eq_true (by omega)
      rw [htop, if_pos rfl, hv1, Nat.mod_eq_of_lt (show N < 2 ^ (n + 2) by omega),
          show 2 ^ (n + 2) - N + (b + x) + N = 2 ^ (n + 2) + (b + x) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (show b + x < 2 ^ (n + 2) by omega),
          Nat.mod_eq_of_lt hcase]
      omega
    · -- wrap: v1 = x + b − N < N ≤ 2^(n+1), top bit CLEAR, pm = 0
      have hv1 : (ba + x) % 2 ^ (n + 2) = x + b - N := by
        rw [show ba + x = 2 ^ (n + 2) + (x + b - N) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (show x + b - N < 2 ^ (n + 2) by omega)]
      have htop : ((ba + x) % 2 ^ (n + 2)).testBit (n + 1) = false := by
        rw [hv1]
        exact Nat.testBit_lt_two_pow (show x + b - N < 2 ^ (n + 1) by omega)
      rw [htop, if_neg Bool.false_ne_true, Nat.add_zero, hv1,
          Nat.mod_eq_of_lt (show x + b - N < 2 ^ (n + 2) by omega),
          Nat.mod_eq_sub_mod (show N ≤ x + b by omega),
          Nat.mod_eq_of_lt (show x + b - N < N by omega)]
  -- re-bias the comparison: `b ≤ V ⟺ ba ≤ V + (2^(n+2) − N)` (ba = b + (2^(n+2) − N) exactly)
  rw [hval, hkey]
  have hgen : ∀ V : Nat, decide (b ≤ V) = decide (ba ≤ V + (2 ^ (n + 2) - N)) := by
    intro V
    by_cases hbV : b ≤ V
    · rw [decide_eq_true hbV, decide_eq_true (show ba ≤ V + (2 ^ (n + 2) - N) by omega)]
    · rw [decide_eq_false hbV, decide_eq_false (show ¬ ba ≤ V + (2 ^ (n + 2) - N) by omega)]
  exact hgen ((x + b) % N)

/-- **The `cval = 0` flag bridge**: with the ZERO gated addend the first-add value is just
    `x < N ≤ 2^(n+1)`, whose top bit is clear — on the control-off branch the flag never
    fires. -/
theorem flag_false_cval0 (n N x : Nat) (hNW : N ≤ 2 ^ (n + 1)) (hx : x < N) :
    ((0 + x) % 2 ^ (n + 2)).testBit (n + 1) = false := by
  have hpow : (2 : Nat) ^ (n + 1) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.zero_add, Nat.mod_eq_of_lt (show x < 2 ^ (n + 2) by omega)]
  exact Nat.testBit_lt_two_pow (show x < 2 ^ (n + 1) by omega)

/-- **The tying corollary** — at the biased-addend instantiation the mod-`N'` runs use
    (`ba := 2^(n+2) − (N' − b)`, `cval = 1`), the flag at its `EGate.mz` fire time holds
    EXACTLY the in-spec comparison `decide (b ≤ (x + b) % N')`: `modAdd_seam_S7_flag`
    composed with `flag_eq_le_comparison` at `W := n + 2`. -/
theorem modAdd_seam_S7_flag_comparison (n p ctrl x b N' : Nat) (f : Nat → Bool)
    (hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ ctrl)
    (hN : 0 < N') (hNW : N' ≤ 2 ^ (n + 1)) (hb : b < N') (hx : x < N')
    (hblk : ∀ k, k < adder_n_qubits (n + 2) → f k = adder_input_F (n + 2) 0 x k)
    (hflag : f (adder_n_qubits (n + 2)) = false)
    (hctrlv : f ctrl = true)
    (hsrc : ∀ i, i < n + 2 → f (srcA_idx ctrl i) = (2 ^ (n + 2) - (N' - b)).testBit i) :
    Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
        (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
          (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
            (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
              (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
                (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
                  (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f))))))
        (adder_n_qubits (n + 2))
      = decide (b ≤ ((x + b) % N')) := by
  have h2 : (0 : Nat) < 2 ^ (n + 2) := Nat.two_pow_pos _
  have hpow : (2 : Nat) ^ (n + 1) ≤ 2 ^ (n + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hx2 : x < 2 ^ (n + 2) := by omega
  have hba : 2 ^ (n + 2) - (N' - b) < 2 ^ (n + 2) := by omega
  rw [modAdd_seam_S7_flag n p ctrl x (2 ^ (n + 2) - (N' - b)) 1 f hctrl_ge hx2 hba
        hblk hflag (by rw [hctrlv]; rfl) hsrc]
  exact flag_eq_le_comparison (n + 2) N' b x hN hNW hb hx (by omega)

/-! ## §9. THE FORMAL FLAG-CLOSURE STATEMENT — residual-free `cGcStep` GIVEN a diagonal-phase
    fixup unitary (the exact missing lemma, as a theorem — not prose).

    `MeasuredPhaseFnUncompute.measPhaseFnUncompute dim U flag` closes the MEASUREMENT physics of the
    final flag `mz` generically: what remains is exhibiting a CONCRETE fixup unitary `U` that acts
    DIAGONALLY with phase `(-1)^{flag value}` on the two post-unprepare branch states.  By
    `modAdd_seam_S7_flag(_comparison)`, that value is `v1.testBit (n+1)` — in-spec, the live-register
    comparison `decide (b ≤ (x + b) % N)` — so the natural concrete `U` is a comparator-phase circuit
    over the srcA/target registers (compare into a clean carry ; Z ; uncompare).

    ⚠ COUNT GUARDRAIL (semantic vs counted object): such a comparator-phase `U` has TOFFOLI COST,
    while the counted `EGate`'s `EGate.mz` is cost-0.  When `U` is instantiated, the counted syntactic
    circuit must either be EXTENDED to include the fixup or a COUNT BRIDGE must be proved; the old
    `EGate` count does NOT automatically apply to the physical circuit.  Until then the counted object
    remains the `EGate` (`cGcStep`), tied to the physical object ONLY through these correspondence
    theorems. -/

/-- The post-unprepare state of the modular-adder pass (the state the final flag `mz` fires on),
    as a function of the pass input `f`.  Definitionally the chain appearing in `h_flagclear`. -/
def gidneyModAddS7 (n p ctrl : Nat) (f : Nat → Bool) : Nat → Bool :=
  Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
    (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
      (Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
        (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
          (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
            (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
              (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f))))))

/-- **★ RESIDUAL-FREE `cGcStep`, GIVEN A DIAGONAL-PHASE FLAG FIXUP ★** — the physical `cGcStep` with
    the flag channel instantiated as the GENERIC phase-fixup measurement
    `measPhaseFnUncompute dim U (adder_n_qubits (n+2))` is coherent, PROVIDED the fixup unitary `U`
    acts diagonally with phase `(-1)^{flag value}` on each post-unprepare branch state (`hU₁`/`hU₂`).
    This is the EXACT missing lemma for full closure: everything else — both Babbush lookups, both
    measured-adder carry sweeps, the read-word clear — is discharged concretely.  NO cross-branch
    agreement anywhere; the flag values of the two branches may differ.  `U` may depend only on the
    circuit parameters (never on the branch data). -/
theorem cGcStepPhys_outer_closed_of_flagFixup (dim w n a N numWin j : Nat)
    (x₁ cval₁ x₂ cval₂ : Nat) (U : Framework.BaseUCom dim) (f₁ f₂ : Nat → Bool)
    (hw : 0 < w) (hj : j < numWin) (hdim0 : 0 < dim) (hN : 0 < N)
    (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (hx₁ : x₁ < 2 ^ (n + 2)) (hx₂ : x₂ < 2 ^ (n + 2))
    (hcv₁ : cval₁ = 0 ∨ cval₁ = 1) (hcv₂ : cval₂ = 0 ∨ cval₂ = 1)
    (hblk₁ : ∀ k, k < adder_n_qubits (n + 2) → f₁ k = adder_input_F (n + 2) 0 x₁ k)
    (hblk₂ : ∀ k, k < adder_n_qubits (n + 2) → f₂ k = adder_input_F (n + 2) 0 x₂ k)
    (hflag₁ : f₁ (adder_n_qubits (n + 2)) = false)
    (hflag₂ : f₂ (adder_n_qubits (n + 2)) = false)
    (hroot₁ : f₁ (gcCtrl w (n + 1) numWin) = true)
    (hroot₂ : f₂ (gcCtrl w (n + 1) numWin) = true)
    (hctrlv₁ : f₁ (cGcLocalCtrl w (n + 1) numWin) = decide (cval₁ = 1))
    (hctrlv₂ : f₂ (cGcLocalCtrl w (n + 1) numWin) = decide (cval₂ = 1))
    (hsrc₁ : ∀ i, i < n + 2 → f₁ (srcA_idx (cGcLocalCtrl w (n + 1) numWin) i) = false)
    (hsrc₂ : ∀ i, i < n + 2 → f₂ (srcA_idx (cGcLocalCtrl w (n + 1) numWin) i) = false)
    (hcanc₁ : ∀ i, i < w → f₁ (gcCAnc w (n + 1) numWin i) = false)
    (hcanc₂ : ∀ i, i < w → f₂ (gcCAnc w (n + 1) numWin i) = false)
    (hU₁ : Framework.uc_eval U * f_to_vec dim
          (update (gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
            (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁)) (adder_n_qubits (n + 2)) true)
        = (if gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
              (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁) (adder_n_qubits (n + 2))
           then (-1 : ℂ) else 1)
          • f_to_vec dim (update (gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
              (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁)) (adder_n_qubits (n + 2)) true))
    (hU₂ : Framework.uc_eval U * f_to_vec dim
          (update (gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
            (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂)) (adder_n_qubits (n + 2)) true)
        = (if gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
              (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂) (adder_n_qubits (n + 2))
           then (-1 : ℂ) else 1)
          • f_to_vec dim (update (gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
              (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂)) (adder_n_qubits (n + 2)) true)) :
    c_eval (cGcStepPhysFlagOnly dim w (n + 1) a N numWin j
        (measPhaseFnUncompute dim U (adder_n_qubits (n + 2))))
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (cGcStep w (n + 1) a N numWin j) f₁)
        * (f_to_vec dim (EGate.applyNat (cGcStep w (n + 1) a N numWin j) f₂))ᴴ := by
  have hq : adder_n_qubits (n + 2) < dim := by
    have : adder_n_qubits (n + 2) + 1 ≤ gcCtrl w (n + 1) numWin := by
      simp only [gcCtrl, gcYBase, adder_n_qubits]; omega
    omega
  refine cGcStepPhys_outer_with_flag_residual_only dim w n a N numWin j x₁ cval₁ x₂ cval₂
    (measPhaseFnUncompute dim U (adder_n_qubits (n + 2))) f₁ f₂ hw hj hdim0 hN hdim hx₁ hx₂
    hcv₁ hcv₂ hblk₁ hblk₂ hflag₁ hflag₂ hroot₁ hroot₂ hctrlv₁ hctrlv₂ hsrc₁ hsrc₂ hcanc₁ hcanc₂ ?_
  have h := measPhaseFnUncompute_outer U (adder_n_qubits (n + 2)) hq
    (gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
      (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁))
    (gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
      (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂))
    hU₁ hU₂
  rw [funupd_eq_update, funupd_eq_update]
  exact h

/-! ## §10. THE FULL S7 REGISTER MAP — every register a flag-fixup comparator reads, at the
    final flag `EGate.mz` fire time.

    Companions to `modAdd_seam_S7_flag`, on the SAME hypothesis set: the source word still
    holds the biased addend `ba`, the control still holds `decide (cval = 1)`, the target word
    holds the fixed-up sum `(v1 + pm) % 2^(n+2)`, and any clean scratch band above the source
    word is still clean.  srcA/ctrl/scratch are frame-threaded through every op of the S7
    chain (`gidneyModAddS7_frame_high`); the target is the S5 block shape (`modAdd_seam`'s
    second component) pushed through the second adder's transported target correctness and the
    final masked UN-prepare (read wires only).  Per branch; NO cross-branch agreement. -/

/-- Every wire STRICTLY ABOVE the flag ancilla is framed by the WHOLE S7 chain: the mask
    cascade and both masked prepares write read wires only, both measured adders are bounded
    by their tight footprint `3(n+2) ≤ flag < q`, the read-word `mzList` fires on read wires
    only, and the flag-copy CX writes only the flag itself. -/
theorem gidneyModAddS7_frame_high (n p ctrl : Nat) (f : Nat → Bool) (q : Nat)
    (hq : adder_n_qubits (n + 2) + 1 ≤ q) :
    gidneyModAddS7 n p ctrl f q = f q := by
  have hq' : 3 * (n + 2) + 2 + 1 ≤ q := hq
  have hq_read : ∀ i, i < n + 2 → q ≠ read_idx i := by
    intro i hi; simp only [read_idx]; omega
  have hflag_read : ∀ i, i < n + 2 → adder_n_qubits (n + 2) ≠ read_idx i := by
    intro i hi; simp only [adder_n_qubits, read_idx]; omega
  have notin_read : q ∉ (List.range (n + 2)).map read_idx := by
    intro hmem
    obtain ⟨i, hir, hqi⟩ := List.mem_map.mp hmem
    exact hq_read i (List.mem_range.mp hir) hqi.symm
  simp only [gidneyModAddS7]
  rw [prepareMaskedP_preserves_outside (adder_n_qubits (n + 2)) (n + 2) p _ q
        hflag_read hq_read,
      FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.EGate_boundedBy_preserves_ge
        (3 * (n + 2)) (gidneyAdderMeasured (n + 2) 0)
        (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_boundedBy_tight n 0) _ q
        (by omega),
      prepareMaskedP_preserves_outside (adder_n_qubits (n + 2)) (n + 2) p _ q
        hflag_read hq_read,
      Gate.applyNat_CX, update_neq _ _ _ _ (by omega : q ≠ adder_n_qubits (n + 2)),
      applyNat_mzList_preserves _ _ notin_read,
      FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.EGate_boundedBy_preserves_ge
        (3 * (n + 2)) (gidneyAdderMeasured (n + 2) 0)
        (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_boundedBy_tight n 0) _ q
        (by omega),
      ctrlMaskRead_preserves_non_read ctrl (n + 2) f q hq_read]

/-- **The S7-level source word.**  At the final flag `mz` fire time the source register still
    holds the biased addend `ba` — every srcA wire sits strictly above the flag and is framed
    by the whole chain. -/
theorem modAdd_seam_S7_srcA (n p ctrl x ba cval : Nat) (f : Nat → Bool)
    (hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ ctrl)
    (hx : x < 2 ^ (n + 2)) (hba : ba < 2 ^ (n + 2))
    (hblk : ∀ k, k < adder_n_qubits (n + 2) → f k = adder_input_F (n + 2) 0 x k)
    (hflag : f (adder_n_qubits (n + 2)) = false)
    (hctrlv : f ctrl = decide (cval = 1))
    (hsrc : ∀ i, i < n + 2 → f (srcA_idx ctrl i) = ba.testBit i) :
    ∀ i, i < n + 2 → gidneyModAddS7 n p ctrl f (srcA_idx ctrl i) = ba.testBit i := by
  have _ := hx
  have _ := hba
  have _ := hblk
  have _ := hflag
  have _ := hctrlv
  have hctrl_ge' : 3 * (n + 2) + 2 + 1 ≤ ctrl := hctrl_ge
  intro i hi
  rw [gidneyModAddS7_frame_high n p ctrl f (srcA_idx ctrl i)
        (by simp only [srcA_idx, adder_n_qubits]; omega)]
  exact hsrc i hi

/-- **The S7-level control bit.**  At the final flag `mz` fire time the control wire still
    holds `decide (cval = 1)` — `ctrl` sits strictly above the flag and is framed by the whole
    chain. -/
theorem modAdd_seam_S7_ctrl (n p ctrl x ba cval : Nat) (f : Nat → Bool)
    (hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ ctrl)
    (hx : x < 2 ^ (n + 2)) (hba : ba < 2 ^ (n + 2))
    (hblk : ∀ k, k < adder_n_qubits (n + 2) → f k = adder_input_F (n + 2) 0 x k)
    (hflag : f (adder_n_qubits (n + 2)) = false)
    (hctrlv : f ctrl = decide (cval = 1))
    (hsrc : ∀ i, i < n + 2 → f (srcA_idx ctrl i) = ba.testBit i) :
    gidneyModAddS7 n p ctrl f ctrl = decide (cval = 1) := by
  have _ := hx
  have _ := hba
  have _ := hblk
  have _ := hflag
  have _ := hsrc
  rw [gidneyModAddS7_frame_high n p ctrl f ctrl hctrl_ge]
  exact hctrlv

/-- **The S7-level target word.**  At the final flag `mz` fire time the target register holds
    the SECOND add's result `(v1 + pm) % 2^(n+2)` (the fixed-up sum, with `modAdd_seam`'s exact
    value conventions `v1 = ((if cval = 1 then ba else 0) + x) % 2^(n+2)` and
    `pm = if v1.testBit (n+1) then p % 2^(n+2) else 0`): the S5 block shape is `modAdd_seam`'s
    second component, the second adder's target value is the transported
    `gidneyAdderMeasured_correct` target conjunct, and the final masked UN-prepare writes read
    wires only. -/
theorem modAdd_seam_S7_target (n p ctrl x ba cval : Nat) (f : Nat → Bool)
    (hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ ctrl)
    (hx : x < 2 ^ (n + 2)) (hba : ba < 2 ^ (n + 2))
    (hblk : ∀ k, k < adder_n_qubits (n + 2) → f k = adder_input_F (n + 2) 0 x k)
    (hflag : f (adder_n_qubits (n + 2)) = false)
    (hctrlv : f ctrl = decide (cval = 1))
    (hsrc : ∀ i, i < n + 2 → f (srcA_idx ctrl i) = ba.testBit i) :
    ∀ i, i < n + 2 →
      gidneyModAddS7 n p ctrl f (target_idx i)
        = ((((if cval = 1 then ba else 0) + x) % 2 ^ (n + 2)
            + (if (((if cval = 1 then ba else 0) + x) % 2 ^ (n + 2)).testBit (n + 1)
                then p % 2 ^ (n + 2) else 0))
              % 2 ^ (n + 2)).testBit i := by
  intro i hi
  -- the S5 block shape from the existing seam (second adder entry = encoded (pm, v1))
  have hS5blk := (modAdd_seam n p ctrl x ba cval f hctrl_ge hx hba hblk hflag hctrlv hsrc).2
  set mask := if cval = 1 then ba else 0
  set v1 := (mask + x) % 2 ^ (n + 2) with hv1
  set pm := if v1.testBit (n + 1) then p % 2 ^ (n + 2) else 0 with hpm
  have hv1_lt : v1 < 2 ^ (n + 2) := by
    rw [hv1]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpm_lt : pm < 2 ^ (n + 2) := by
    rw [hpm]
    split
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact Nat.two_pow_pos _
  -- wire disjointness: neither the target nor the flag is a read wire
  have htgt_read : ∀ j, j < n + 2 → target_idx i ≠ read_idx j := by
    intro j hj; simp only [target_idx, read_idx]; omega
  have hflag_read : ∀ j, j < n + 2 → adder_n_qubits (n + 2) ≠ read_idx j := by
    intro j hj; simp only [adder_n_qubits, read_idx]; omega
  -- name the S5/S6 states (folds hS5blk and — after unfolding — the goal)
  simp only [gidneyModAddS7]
  set S5 := Gate.applyNat (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) p)
      (Gate.applyNat (Gate.CX (target_idx (n + 1)) (adder_n_qubits (n + 2)))
        (EGate.applyNat (mzList ((List.range (n + 2)).map read_idx))
          (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
            (Gate.applyNat (ctrlMaskRead ctrl (n + 2)) f))))
  set S6 := EGate.applyNat (gidneyAdderMeasured (n + 2) 0) S5 with hS6def
  -- S7: the masked UN-prepare writes read wires only — the target is framed
  rw [prepareMaskedP_preserves_outside (adder_n_qubits (n + 2)) (n + 2) p S6 (target_idx i)
        hflag_read htgt_read]
  -- S6: the second adder's target, transported to the ENCODED run `adder_input_F (pm, v1)`
  have htrans : S6 (target_idx i)
      = EGate.applyNat (gidneyAdderMeasured (n + 2) 0) (adder_input_F (n + 2) pm v1)
          (target_idx i) := by
    rw [hS6def]
    exact EGate.applyNat_congr_lt (adder_n_qubits (n + 2)) (gidneyAdderMeasured (n + 2) 0)
      (gidneyAdderMeasured_boundedBy n 0) S5 (adder_input_F (n + 2) pm v1) hS5blk
      (target_idx i) (by simp only [target_idx, adder_n_qubits]; omega)
  rw [htrans, (gidneyAdderMeasured_correct n pm v1 0 hpm_lt hv1_lt i hi).1]
  simp only [adder_sum_bit_classical]
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.add_comm v1 pm]

/-- **The S7-level clean scratch band.**  Any band `[S, S+B)` at/above the top of the source
    word that is clean on the input is still clean at the final flag `mz` fire time — every
    wire of the band sits strictly above the flag and is framed by the whole chain. -/
theorem modAdd_seam_S7_scratch (n p ctrl x ba cval : Nat) (f : Nat → Bool)
    (hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ ctrl)
    (hx : x < 2 ^ (n + 2)) (hba : ba < 2 ^ (n + 2))
    (hblk : ∀ k, k < adder_n_qubits (n + 2) → f k = adder_input_F (n + 2) 0 x k)
    (hflag : f (adder_n_qubits (n + 2)) = false)
    (hctrlv : f ctrl = decide (cval = 1))
    (hsrc : ∀ i, i < n + 2 → f (srcA_idx ctrl i) = ba.testBit i)
    (S B : Nat) (hSpos : srcA_idx ctrl (n + 2) ≤ S)
    (hSclean : ∀ q, S ≤ q → q < S + B → f q = false) :
    ∀ q, S ≤ q → q < S + B → gidneyModAddS7 n p ctrl f q = false := by
  have _ := hx
  have _ := hba
  have _ := hblk
  have _ := hflag
  have _ := hctrlv
  have _ := hsrc
  have hctrl_ge' : 3 * (n + 2) + 2 + 1 ≤ ctrl := hctrl_ge
  have hS' : ctrl + 1 + (n + 2) ≤ S := hSpos
  intro q hq1 hq2
  rw [gidneyModAddS7_frame_high n p ctrl f q (by simp only [adder_n_qubits]; omega)]
  exact hSclean q hq1 hq2

/-! ## §11. FULL CLOSURE — the concrete flag fixup `flagComparePhaseU` discharges §9's
    diagonal-phase hypotheses.

    The two remaining §9 obligations `hU₁`/`hU₂` are proved for the CONCRETE comparator-phase
    unitary `flagComparePhaseU dim (n+2) (2^(n+2) − N) ctrl (srcA_idx ctrl) target_idx S`
    (`FormalRV.Shor.FlagComparePhase`), acting on the S7 registers mapped in §10: the source
    word still holds the biased addend `ba` (`modAdd_seam_S7_srcA`), the target the fixed-up
    sum (`modAdd_seam_S7_target`), the control `decide (cval = 1)` (`modAdd_seam_S7_ctrl`),
    and a clean width-`2(n+3)+2` scratch band at `S` (`modAdd_seam_S7_scratch`).  The phase
    condition `ctrl ∧ [ba ≤ T + (2^(n+2) − N)]` equals the fire-time flag bit: on `cval = 0`
    both vanish (`flag_false_cval0`), on `cval = 1` it is EXACTLY the wire-level comparison
    identity `flag_comparison_wirelevel`, with the bias-window facts
    `biasedTableValue_bias_le` / `biasedTableValue_sub_lt` derived from `0 < N`. -/

/-- The biased addend sits at/above the bias floor: `2^(n+2) − N ≤ 2^(n+2) − (N − T[v])`
    (`T[v] < N` from `0 < N`). -/
theorem biasedTableValue_bias_le (a N n w j v : Nat) (hN : 0 < N) :
    2 ^ (n + 2) - N ≤ biasedTableValue a N (n + 1) w j v := by
  have hT : WindowedArith.tableValue a N w j v < N := by
    unfold WindowedArith.tableValue
    exact Nat.mod_lt _ hN
  have hval : biasedTableValue a N (n + 1) w j v
      = 2 ^ (n + 2) - (N - WindowedArith.tableValue a N w j v) := rfl
  have hpos : 0 < 2 ^ (n + 2) := Nat.two_pow_pos _
  omega

/-- The biased addend's residue above the bias floor is a mod-`N` value:
    `(2^(n+2) − (N − T[v])) − (2^(n+2) − N) = T[v] < N` (from `0 < N`). -/
theorem biasedTableValue_sub_lt (a N n w j v : Nat) (hN : 0 < N) :
    biasedTableValue a N (n + 1) w j v - (2 ^ (n + 2) - N) < N := by
  have hT : WindowedArith.tableValue a N w j v < N := by
    unfold WindowedArith.tableValue
    exact Nat.mod_lt _ hN
  have hval : biasedTableValue a N (n + 1) w j v
      = 2 ^ (n + 2) - (N - WindowedArith.tableValue a N w j v) := rfl
  have hpos : 0 < 2 ^ (n + 2) := Nat.two_pow_pos _
  omega

/-- **The §9 diagonal-phase obligation, DISCHARGED by the concrete comparator fixup.**  On one
    branch `f` in step-input shape (in-spec: `0 < N ≤ 2^(n+1)`, `x < N`) with a clean scratch
    band `[S, S + 2(n+3) + 2)` strictly above the source word, the CONCRETE
    `flagComparePhaseU dim (n+2) (2^(n+2) − N) ctrl (srcA_idx ctrl) target_idx S` acts
    diagonally with phase `(−1)^{fire-time flag bit}` on the flag-set post-unprepare branch
    state — EXACTLY §9's `hU` hypothesis at that branch. -/
theorem cGcStep_flagFixupU_diagonal (dim w n a N numWin j x cval S : Nat) (f : Nat → Bool)
    (hj : j < numWin) (hN : 0 < N) (hNW : N ≤ 2 ^ (n + 1)) (hxN : x < N)
    (hcv : cval = 0 ∨ cval = 1)
    (hblk : ∀ k, k < adder_n_qubits (n + 2) → f k = adder_input_F (n + 2) 0 x k)
    (hflag : f (adder_n_qubits (n + 2)) = false)
    (hroot : f (gcCtrl w (n + 1) numWin) = true)
    (hctrlv : f (cGcLocalCtrl w (n + 1) numWin) = decide (cval = 1))
    (hsrc : ∀ i, i < n + 2 → f (srcA_idx (cGcLocalCtrl w (n + 1) numWin) i) = false)
    (hcanc : ∀ i, i < w → f (gcCAnc w (n + 1) numWin i) = false)
    (hSpos : srcA_idx (cGcLocalCtrl w (n + 1) numWin) (n + 2) ≤ S)
    (hSdim : S + 2 * (n + 3) + 2 ≤ dim)
    (hSclean : ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 → f q = false) :
    Framework.uc_eval (flagComparePhaseU dim (n + 2) (2 ^ (n + 2) - N)
        (cGcLocalCtrl w (n + 1) numWin) (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S)
      * f_to_vec dim (update (gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f)) (adder_n_qubits (n + 2)) true)
    = (if gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f) (adder_n_qubits (n + 2))
       then (-1 : ℂ) else 1)
      • f_to_vec dim (update (gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f))
          (adder_n_qubits (n + 2)) true) := by
  -- layout bounds
  have hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ cGcLocalCtrl w (n + 1) numWin := by
    simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega
  have hctrl_ge' : 3 * (n + 2) + 2 + 1 ≤ cGcLocalCtrl w (n + 1) numWin := hctrl_ge
  have hS' : cGcLocalCtrl w (n + 1) numWin + 1 + (n + 2) ≤ S := hSpos
  have hpow12 : (2 : Nat) ^ (n + 1) ≤ 2 ^ (n + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow23 : (2 : Nat) ^ (n + 2 + 1) = 2 * 2 ^ (n + 2) := by
    rw [Nat.pow_succ]; omega
  have hx2 : x < 2 ^ (n + 2) := by omega
  -- post-lookup register shapes (§6)
  obtain ⟨hblkL, hflagL, hctrlvL, hsrcL⟩ :=
    cGcStep_postLookup_encoded w n a N numWin j x cval f hj hblk hflag hroot hctrlv hsrc hcanc
  -- the loaded biased addend: width + bias-window facts
  have hba : biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f)
      < 2 ^ (n + 2) := biasedTableValue_lt a N (n + 1) w j _ hN
  have hbias : 2 ^ (n + 2) - N
      ≤ biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f) :=
    biasedTableValue_bias_le a N n w j _ hN
  have hbaN : biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f)
      - (2 ^ (n + 2) - N) < N := biasedTableValue_sub_lt a N n w j _ hN
  -- the scratch band is framed by the lookup (every lookup wire sits strictly below S)
  have hScleanL : ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 →
      EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f q = false := by
    intro q hq1 hq2
    simp only [cGcStepLookup]
    rw [unaryQROMPos_frame (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
          (biasedTableValue a N (n + 1) w j) w (gcCtrl w (n + 1) numWin) 0 f q
          (fun jj hjj => by simp only [srcA_idx]; omega)
          (fun i hi => by
            simp only [cGcLocalCtrl, gcCtrl] at hS'
            simp only [gcCAnc]
            omega)]
    exact hSclean q hq1 hq2
  -- §10: the S7 register map at the post-lookup branch state
  have hS7src := modAdd_seam_S7_srcA n N (cGcLocalCtrl w (n + 1) numWin) x
    (biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f)) cval
    (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f)
    hctrl_ge hx2 hba hblkL hflagL hctrlvL hsrcL
  have hS7ctrl := modAdd_seam_S7_ctrl n N (cGcLocalCtrl w (n + 1) numWin) x
    (biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f)) cval
    (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f)
    hctrl_ge hx2 hba hblkL hflagL hctrlvL hsrcL
  have hS7tgt := modAdd_seam_S7_target n N (cGcLocalCtrl w (n + 1) numWin) x
    (biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f)) cval
    (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f)
    hctrl_ge hx2 hba hblkL hflagL hctrlvL hsrcL
  have hS7scr := modAdd_seam_S7_scratch n N (cGcLocalCtrl w (n + 1) numWin) x
    (biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f)) cval
    (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f)
    hctrl_ge hx2 hba hblkL hflagL hctrlvL hsrcL S (2 * (n + 3) + 2) hSpos
    (fun q hq1 hq2 => hScleanL q hq1 (by omega))
  have hS7flag : gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
      (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f) (adder_n_qubits (n + 2))
      = (((if cval = 1 then biasedTableValue a N (n + 1) w j
            (decodeReg (gcAIdxAt w (n + 1) j) w f) else 0) + x) % 2 ^ (n + 2)).testBit (n + 1) :=
    modAdd_seam_S7_flag n N (cGcLocalCtrl w (n + 1) numWin) x
      (biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f)) cval
      (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f)
      hctrl_ge hx2 hba hblkL hflagL hctrlvL hsrcL
  -- transfer the S7 facts through the flag-set update (every operand wire ≠ the flag)
  have hctrl_ne : cGcLocalCtrl w (n + 1) numWin ≠ adder_n_qubits (n + 2) := by
    show cGcLocalCtrl w (n + 1) numWin ≠ 3 * (n + 2) + 2
    omega
  have hgk_src := fun i (hi : i < n + 2) =>
    (update_neq (gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
        (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f))
      (adder_n_qubits (n + 2)) (srcA_idx (cGcLocalCtrl w (n + 1) numWin) i) true
      (by simp only [srcA_idx, adder_n_qubits]; omega)).trans (hS7src i hi)
  have hgk_tgt := fun i (hi : i < n + 2) =>
    (update_neq (gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
        (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f))
      (adder_n_qubits (n + 2)) (target_idx i) true
      (by simp only [target_idx, adder_n_qubits]; omega)).trans (hS7tgt i hi)
  have hcleangk : ∀ q, S ≤ q → q < S + 2 * (n + 2 + 1) + 2 →
      update (gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f))
        (adder_n_qubits (n + 2)) true q = false := by
    intro q hq1 hq2
    rw [update_neq _ _ _ _ (show q ≠ adder_n_qubits (n + 2) by
      show q ≠ 3 * (n + 2) + 2
      omega)]
    exact hS7scr q hq1 (by omega)
  -- the S7 target value (its width bound pins `T` for the diagonal theorem)
  have hT2 : (((if cval = 1 then biasedTableValue a N (n + 1) w j
          (decodeReg (gcAIdxAt w (n + 1) j) w f) else 0) + x) % 2 ^ (n + 2)
      + (if (((if cval = 1 then biasedTableValue a N (n + 1) w j
              (decodeReg (gcAIdxAt w (n + 1) j) w f) else 0) + x) % 2 ^ (n + 2)).testBit (n + 1)
          then N % 2 ^ (n + 2) else 0)) % 2 ^ (n + 2) < 2 ^ (n + 2) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  -- the diagonal phase of the concrete fixup on the flag-set S7 state
  have hdiag := flagComparePhaseU_diagonal dim (n + 2) (2 ^ (n + 2) - N)
    (cGcLocalCtrl w (n + 1) numWin) (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S
    (update (gidneyModAddS7 n N (cGcLocalCtrl w (n + 1) numWin)
        (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f))
      (adder_n_qubits (n + 2)) true)
    (biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f)) _
    hba hT2 (by omega) (by omega) (by omega) (Or.inl (by omega))
    (fun i hi => by simp only [srcA_idx]; omega)
    (fun i hi => by simp only [target_idx]; omega)
    (fun i hi => Or.inl (by simp only [srcA_idx]; omega))
    (fun i hi => Or.inl (by simp only [target_idx]; omega))
    hgk_src hgk_tgt hcleangk
  -- convert the phase condition to the fire-time flag bit and close
  rw [hdiag, update_neq _ _ _ _ hctrl_ne, hS7ctrl, hS7flag]
  rcases hcv with hc | hc <;> subst hc
  · rw [if_neg (by omega : ¬((0 : Nat) = 1)), flag_false_cval0 n N x hNW hxN,
        decide_eq_false (by omega : ¬((0 : Nat) = 1)), Bool.false_and]
  · rw [if_pos (rfl : (1 : Nat) = 1), decide_eq_true (rfl : (1 : Nat) = 1), Bool.true_and,
        ← flag_comparison_wirelevel n N
          (biasedTableValue a N (n + 1) w j (decodeReg (gcAIdxAt w (n + 1) j) w f)) x
          hN hNW hxN hbias hba hbaN]

/-- **★ THE FULLY CLOSED PHYSICAL `cGcStep` ★** — `cGcStepPhys_outer_closed_of_flagFixup` with
    the abstract diagonal-phase fixup `U` INSTANTIATED by the concrete comparator-phase circuit
    `flagComparePhaseU dim (n+2) (2^(n+2) − N) ctrl (srcA_idx ctrl) target_idx S` and the two
    `hU` hypotheses DISCHARGED (`cGcStep_flagFixupU_diagonal`).  NO residual channel and NO
    abstract-unitary hypothesis remains: both Babbush lookups, BOTH measured-adder carry
    sweeps, the read-word `mzList` clear AND the final flag `mz` are all realized concretely.
    New price (all in-spec): `0 < N ≤ 2^(n+1)`, `x₁, x₂ < N`, and a clean contiguous scratch
    band `[S, S + 2(n+3) + 2)` above the source word for the comparator workspace.
    A Gidney-based semantic fill-in beyond QianXu/CainXu; NOT paper-resource-faithful
    (see §9's count guardrail — the fixup has Toffoli cost the counted `EGate` does not). -/
theorem cGcStepPhys_outer_closed (dim w n a N numWin j : Nat)
    (x₁ cval₁ x₂ cval₂ S : Nat) (f₁ f₂ : Nat → Bool)
    (hw : 0 < w) (hj : j < numWin) (hdim0 : 0 < dim) (hN : 0 < N)
    (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (hNW : N ≤ 2 ^ (n + 1)) (hxN₁ : x₁ < N) (hxN₂ : x₂ < N)
    (hx₁ : x₁ < 2 ^ (n + 2)) (hx₂ : x₂ < 2 ^ (n + 2))
    (hcv₁ : cval₁ = 0 ∨ cval₁ = 1) (hcv₂ : cval₂ = 0 ∨ cval₂ = 1)
    (hblk₁ : ∀ k, k < adder_n_qubits (n + 2) → f₁ k = adder_input_F (n + 2) 0 x₁ k)
    (hblk₂ : ∀ k, k < adder_n_qubits (n + 2) → f₂ k = adder_input_F (n + 2) 0 x₂ k)
    (hflag₁ : f₁ (adder_n_qubits (n + 2)) = false)
    (hflag₂ : f₂ (adder_n_qubits (n + 2)) = false)
    (hroot₁ : f₁ (gcCtrl w (n + 1) numWin) = true)
    (hroot₂ : f₂ (gcCtrl w (n + 1) numWin) = true)
    (hctrlv₁ : f₁ (cGcLocalCtrl w (n + 1) numWin) = decide (cval₁ = 1))
    (hctrlv₂ : f₂ (cGcLocalCtrl w (n + 1) numWin) = decide (cval₂ = 1))
    (hsrc₁ : ∀ i, i < n + 2 → f₁ (srcA_idx (cGcLocalCtrl w (n + 1) numWin) i) = false)
    (hsrc₂ : ∀ i, i < n + 2 → f₂ (srcA_idx (cGcLocalCtrl w (n + 1) numWin) i) = false)
    (hcanc₁ : ∀ i, i < w → f₁ (gcCAnc w (n + 1) numWin i) = false)
    (hcanc₂ : ∀ i, i < w → f₂ (gcCAnc w (n + 1) numWin i) = false)
    (hSpos : srcA_idx (cGcLocalCtrl w (n + 1) numWin) (n + 2) ≤ S)
    (hSdim : S + 2 * (n + 3) + 2 ≤ dim)
    (hSclean₁ : ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 → f₁ q = false)
    (hSclean₂ : ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 → f₂ q = false) :
    c_eval (cGcStepPhysFlagOnly dim w (n + 1) a N numWin j
        (measPhaseFnUncompute dim
          (flagComparePhaseU dim (n + 2) (2 ^ (n + 2) - N) (cGcLocalCtrl w (n + 1) numWin)
            (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S)
          (adder_n_qubits (n + 2))))
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (cGcStep w (n + 1) a N numWin j) f₁)
        * (f_to_vec dim (EGate.applyNat (cGcStep w (n + 1) a N numWin j) f₂))ᴴ := by
  refine cGcStepPhys_outer_closed_of_flagFixup dim w n a N numWin j x₁ cval₁ x₂ cval₂
    (flagComparePhaseU dim (n + 2) (2 ^ (n + 2) - N) (cGcLocalCtrl w (n + 1) numWin)
      (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S) f₁ f₂
    hw hj hdim0 hN hdim hx₁ hx₂ hcv₁ hcv₂ hblk₁ hblk₂ hflag₁ hflag₂ hroot₁ hroot₂
    hctrlv₁ hctrlv₂ hsrc₁ hsrc₂ hcanc₁ hcanc₂ ?_ ?_
  · exact cGcStep_flagFixupU_diagonal dim w n a N numWin j x₁ cval₁ S f₁ hj hN hNW hxN₁
      hcv₁ hblk₁ hflag₁ hroot₁ hctrlv₁ hsrc₁ hcanc₁ hSpos hSdim hSclean₁
  · exact cGcStep_flagFixupU_diagonal dim w n a N numWin j x₂ cval₂ S f₂ hj hN hNW hxN₂
      hcv₂ hblk₂ hflag₂ hroot₂ hctrlv₂ hsrc₂ hcanc₂ hSpos hSdim hSclean₂

/-! ## §12. COUNTED OBJECT vs PROVED OBJECT — the explicit count-bridge TODO (do NOT let these drift).

    The COUNTED syntactic object today is the `EGate` `cGcStep w (n+1) a N numWin j` (via
    `EGate.tcount`/`EGate.toffoli` — `toffoli_cGcStep = 2·(2^w−1) + 3·(n+2)`), in which the final flag
    `EGate.mz` is COST-0.  The PROVED physical object of `cGcStepPhys_outer_closed` is
    `cGcStepPhysFlagOnly … (measPhaseFnUncompute dim (flagComparePhaseU …) (adder_n_qubits (n+2)))`,
    whose now-CONCRETE flag fixup `flagComparePhaseU` contains genuine Toffoli content: two Cuccaro
    MAJ-chain passes inside `regCompareXor` plus one `cuccaro_n_bit_adder_full` pass (the add-const) —
    O(n) Toffolis per modular add that the `EGate` count does NOT include.  TODO (required before any
    resource claim about the physical circuit): EITHER extend the counted syntactic circuit to include
    the comparator-phase fixup (and re-derive the per-step count), OR prove a count-bridge theorem
    `toffoliCount (flagComparePhaseU-skeleton) = <closed form>` and report the physical circuit's count
    as `EGate count + per-mz fixup count`.  Until then, NO resource claim about the physical circuit is
    made; the QianXu/CainXu accounting caveat (Gidney fill-in, conservative two-lookup, NOT
    paper-resource-faithful) stands unchanged. -/

end FormalRV.Shor.GidneyModAddRegPhys

-- ✅ `adder_input_F` helpers (slack rows vanish; addend congruence below the width):
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.adder_input_F_slack
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.adder_input_F_addend_congr
-- ✅ local WellTyped proofs for the two unitary cascades (no heavy import):
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.ctrlMaskRead_wellTyped_of
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.prepareMaskedP_wellTyped_of
-- ✅ the per-branch SEAM: both adder entries derived in encoded block shape:
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.modAdd_seam
-- ✅ ★ THE HEADLINE: the physical controlled measured modular adder skeleton is phase-perfect
--    on off-diagonals — BOTH carry sweeps discharged concretely via
--    `gidneyAdderMeasuredPhys_outer_on_block`; EXACTLY TWO residual channels (read-word clear,
--    flag clear — the non-AND measurement classes (b)/(d)):
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.cGidneyModAddRegMeasuredPhysWithResiduals_outer
-- ✅ §6 helpers: the biased addend is below the adder width; the post-first-lookup branch is in
--    source-encoded controlled-input shape (block/flag/control framed, biased addend loaded):
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.biasedTableValue_lt
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.cGcStep_postLookup_encoded
-- ✅ ★ THE cGcStep-LEVEL HEADLINE: the FULL physical controlled windowed step — both Babbush
--    lookups (phase-perfect, NO address agreement) AND both measured-adder carry sweeps (ANDN,
--    cleanliness derived) discharged concretely; ONLY the read-word `mzList` clear and the final
--    flag `mz` remain, as named residual channel hypotheses on the exact intermediate states:
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.cGcStepPhys_outer_with_two_residuals
-- ✅ §7 seam: at read-word `mzList` fire time each read bit is the plain AND of two LIVE wires,
--    `S2 (read_idx i) = S2 ctrl && S2 (srcA_idx ctrl i)` (adder RESTORES read = ctrl ∧ srcA;
--    ctrl/srcA framed above the adder's tight footprint):
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.modAdd_seam_S2_read_AND
-- ✅ ★ THE HEADLINE with the READ-WORD RESIDUAL CLOSED: the read-word `mzList` is realized by the
--    measured-AND word-clear cascade (per bit: the ORIGINAL Gidney measANDUncompute, off-diagonal
--    coherence by measANDUncompute_outer — NO cross-branch agreement on the word); ONLY the flag
--    `mz` remains:
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.cGidneyModAddRegMeasuredPhysFlagOnly_outer
-- ✅ ★ THE cGcStep-LEVEL HEADLINE with the READ-WORD RESIDUAL CLOSED: the FULL physical controlled
--    windowed step with lookups, BOTH carry sweeps AND the read-word clear discharged concretely;
--    ONLY the final flag `mz` remains as a residual channel hypothesis:
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.cGcStepPhys_outer_with_flag_residual_only
-- ✅ §8 seam: at the final flag `EGate.mz` fire time (the post-unprepare state S7 — VERBATIM the
--    state `h_flagclear` fires on) the flag wire holds the underflow bit of the first biased add,
--    `v1.testBit (n+1)` with `v1 = ((if cval = 1 then ba else 0) + x) % 2^(n+2)`:
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.modAdd_seam_S7_flag
-- ✅ §8 pure-Nat IN-SPEC identity: with the biased addend `2^W − (N − b)`, the top bit of the
--    width-W sum IS the comparison `b ≤ (x + b) % N`:
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.flag_eq_le_comparison
-- ✅ §8 tying corollary: at the mod-N biased-addend instantiation (`ba = 2^(n+2) − (N' − b)`,
--    `cval = 1`), the fire-time flag value IS `decide (b ≤ (x + b) % N')`:
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.modAdd_seam_S7_flag_comparison
-- ✅ ★ §9 THE FORMAL FLAG-CLOSURE STATEMENT: residual-free physical cGcStep GIVEN a diagonal-phase
--    fixup unitary U on the two post-unprepare branch states (the exact missing lemma for full
--    closure — everything else discharged concretely; no cross-branch agreement):
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.cGcStepPhys_outer_closed_of_flagFixup
-- ✅ §8 WIRE-LEVEL bridge: with the biased addend given implicitly (2^(n+2) − N ≤ ba < 2^(n+2),
--    residue ba − (2^(n+2) − N) < N), the fire-time flag bit IS the comparison of ba against the
--    RE-BIASED S7 target value (the exact quantities a comparator fixup reads off the wires):
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.flag_comparison_wirelevel
-- ✅ §10 the FULL S7 register map (companions to modAdd_seam_S7_flag, same hypothesis set):
--    source word still `ba`, control still `decide (cval = 1)`, target = the fixed-up sum
--    `(v1 + pm) % 2^(n+2)`, and any clean scratch band above the source word stays clean:
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.modAdd_seam_S7_srcA
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.modAdd_seam_S7_ctrl
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.modAdd_seam_S7_target
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.modAdd_seam_S7_scratch
-- ✅ §8 the `cval = 0` flag bridge (previously missing its gate): with the ZERO gated addend the
--    fire-time flag bit is clear:
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.flag_false_cval0
-- ✅ §11 bias-window facts for the loaded biased addend (both from `0 < N` alone):
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.biasedTableValue_bias_le
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.biasedTableValue_sub_lt
-- ✅ §11 the §9 diagonal-phase obligation DISCHARGED by the concrete comparator fixup
--    `flagComparePhaseU` on the flag-set S7 state (per branch; no cross-branch agreement):
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.cGcStep_flagFixupU_diagonal
-- ✅ ★ §11 THE FULLY CLOSED PHYSICAL cGcStep: NO residual channel, NO abstract-unitary
--    hypothesis — the flag fixup is the CONCRETE `flagComparePhaseU` comparator-phase circuit;
--    price: in-spec `0 < N ≤ 2^(n+1)`, `x₁, x₂ < N`, and a clean scratch band at `S`:
#verify_clean FormalRV.Shor.GidneyModAddRegPhys.cGcStepPhys_outer_closed
