/-
  FormalRV.Shor.GidneyControlledStep — a CONTROLLED Gidney windowed mod-N step `cGcStep` and its
  windowed fold `cGcMul`, with control-true / control-false BASIS step/fold laws and exact (but
  CONSERVATIVE) resource counts.  A semantically-convenient proof GADGET, NOT the paper's circuit.
  ════════════════════════════════════════════════════════════════════════════════════════════

  Built on the SOURCE-register controlled keystone `cGidneyModAddRegMeasured` (whose value laws are
  proved in `GidneyCheapControlledModMul`) plus the position-mapped Babbush lookup `unaryQROMPos`.
  The step controls ONLY the value-mover (the keystone); BOTH lookups stay uncontrolled.

  ⚠ `cGcLocalCtrl` IS A LOCAL GADGET CONTROL, NOT A QPE WIRE.  It is `gcCtrl + 1` — a fresh ancilla
  one above the Babbush root, chosen so it satisfies the keystone's placement constraint and is
  disjoint from the root.  It is NOT (yet) a phase-estimation qubit `j`.  Making a real QPE-controlled
  stage requires ROUTING a genuine QPE qubit into `cGcLocalCtrl` (a CNOT copy before/after, or a
  `map_qubits` embedding) with its own basis theorem — NOT done here.  Read `cval` as the value of
  THIS local ancilla, never "the value of QPE qubit j".

  ## Layout (reuses `GidneyCheapModMul`'s address/ancilla/root maps; adds the local control + source
     register ABOVE the Babbush root — minimal new geometry)

      [0, adder_n_qubits(bits+1))   adder/accumulator block   (read_idx / target_idx / carry_idx)
      adder_n_qubits(bits+1)        fixup flag  (gcFlag)
      [gcYBase, +numWin*w)          y-register / window address bits
      [gcCAnc, +w)                  Babbush AND-ancillas
      gcCtrl                        Babbush ROOT control  (lookup fires on this — INTERNAL)
      cGcLocalCtrl = gcCtrl + 1     LOCAL gadget control   (distinct from the root; ABOVE the flag)
      srcA_idx cGcLocalCtrl i       SOURCE addend register (i < bits+1)  — the lookup DESTINATION

  ## The step  `cGcStep = G1 ; G2 ; G3`
    • G1 (uncontrolled, gated on the Babbush root gcCtrl): `unaryQROMPos` writes the BIASED table word
      `2^(bits+1)−(N−T_j[windowⱼ y])` into the SOURCE register `srcA_idx cGcLocalCtrl` (measure-clears
      its own AND-ancillas).
    • G2 (controlled by cGcLocalCtrl): `cGidneyModAddRegMeasured bits N cGcLocalCtrl` — masks the
      source into the clean read under the local control, then the keystone adds it mod N.
    • G3 (uncontrolled): the SAME `unaryQROMPos` again — a Bennett second read.  Because G2 preserves
      the source word (`cGidneyModAddRegMeasured_src_preserved`) and the address (`…_frame_ge`), the
      second read's leaf CNOTs XOR the same word back, so at BASIS LEVEL the source returns to `0`.

  ## Coherence status (labeled — do NOT overstate).  All laws below are BASIS-LEVEL (`EGate.applyNat`
  on one `f : Nat → Bool`).  The G3 source-WORD write/clear is a reversible XOR at the leaf, so the
  basis-level cancellation is genuine.  BUT `unaryQROMPos` itself is NOT measurement-free: it contains
  `EGate.mz` for its per-level AND-ancilla cleanup.  So a COHERENT / density source cleanup is NOT
  proved here — it additionally needs the measured-QROM channel theorem (`measANDUncompute_perfect`
  wired to `unaryQROMPos`'s ancilla `mz`) PLUS a density bridge for the keystone's own `mzList`/`mz`
  read-register measurements inside G2.  Nothing here proves a channel-level statement.

  ## Resource count (exact on the syntactic object, CONSERVATIVE — NOT the paper's accounting).
  `toffoli(cGcStep) = 2·(2^w − 1) + 3·(bits+1)`, `toffoli(cGcMul) = numWin · that`.  The TWO lookups
  (G1 + the Bennett G3) are a proof convenience: the paper (Cain/Xu 2603.28627) charges ONE unary
  lookup per windowed step, so this gadget OVER-counts lookups by ~2×.  Do NOT call this
  "paper-faithful" for resources — the paper's single-lookup + coherent-word-uncompute accounting is
  a separate (unbuilt) circuit.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.GidneyCheapControlledModMul
import FormalRV.Shor.MeasuredBabbushRead
import FormalRV.Verifier

namespace FormalRV.Shor.GidneyControlledStep

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Arithmetic.ModularAdder.GidneyModAddReg
open FormalRV.Shor.GidneyRunwayMul
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyCheapControlledModMul
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.WindowedCircuit

/-! ## §1. Layout: the LOCAL gadget control just above the Babbush root; source register above it. -/

/-- **A LOCAL gadget control qubit — NOT a QPE wire.**  One index above the Babbush lookup root
    `gcCtrl`, hence strictly above the fixup flag (satisfies the keystone's placement constraint) and
    DISTINCT from the root.  This is a fresh scratch ancilla the gadget conditions on; turning it into
    a real phase-estimation control requires routing a genuine QPE qubit `j` into it (see the header). -/
def cGcLocalCtrl (w bits numWin : Nat) : Nat := gcCtrl w bits numWin + 1

/-- The per-window CONTROLLED step: lookup the biased word into the SOURCE register
    `srcA_idx cGcLocalCtrl` (gated on the Babbush root, uncontrolled by the LOCAL control); the
    LOCAL-control-CONTROLLED keystone modular add; then a Bennett second identical lookup to clear the
    source.  (`cGcLocalCtrl` is a local gadget ancilla, NOT a QPE qubit — see the module header.) -/
def cGcStep (w bits a N numWin j : Nat) : EGate :=
  EGate.seq (EGate.seq
    (unaryQROMPos (gcAIdxAt w bits j) (gcCAnc w bits numWin) (srcA_idx (cGcLocalCtrl w bits numWin))
      (bits + 1) (biasedTableValue a N bits w j) w (gcCtrl w bits numWin) 0)
    (cGidneyModAddRegMeasured bits N (cGcLocalCtrl w bits numWin)))
    (unaryQROMPos (gcAIdxAt w bits j) (gcCAnc w bits numWin) (srcA_idx (cGcLocalCtrl w bits numWin))
      (bits + 1) (biasedTableValue a N bits w j) w (gcCtrl w bits numWin) 0)

/-! ## §2. Honest resource count: TWO lookups + one controlled modular add. -/

private theorem tcount_seq (a b : EGate) : EGate.tcount (EGate.seq a b) = EGate.tcount a + EGate.tcount b := rfl

/-- **T-count** `14·(2^w − 1) + 21·(bits+1)` — two Babbush reads `7·(2^w−1)` each + the controlled
    keystone `21·(bits+1)`.  Reuses `tcount_unaryQROMPos` + `tcount_cGidneyModAddRegMeasured`. -/
theorem tcount_cGcStep (w n a N numWin j : Nat) :
    EGate.tcount (cGcStep w (n + 1) a N numWin j) = 14 * (2 ^ w - 1) + 21 * (n + 2) := by
  rw [cGcStep, tcount_seq, tcount_seq, tcount_unaryQROMPos, tcount_cGidneyModAddRegMeasured]
  ring

/-- **Toffoli count** `2·(2^w − 1) + 3·(bits+1)` — the HONEST per-step cost counting the Bennett
    second lookup G3.  (Paper `2^{q_a}` single-lookup vs formal `2·(2^w − 1)`: an honest ~2× over-count
    for the coherent source cleanup — see the module header.) -/
theorem toffoli_cGcStep (w n a N numWin j : Nat) :
    EGate.toffoli (cGcStep w (n + 1) a N numWin j) = 2 * (2 ^ w - 1) + 3 * (n + 2) := by
  unfold EGate.toffoli
  rw [tcount_cGcStep,
      show 14 * (2 ^ w - 1) + 21 * (n + 2) = (2 * (2 ^ w - 1) + 3 * (n + 2)) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-! ## §3. The controlled-step clean invariant and the true / false basis step laws. -/

/-- The controlled-step clean invariant: the uncontrolled `GCInv` (accumulator block, fixup flag,
    window-address y-register, Babbush AND-ancillas, Babbush root) PLUS the LOCAL control bit
    (`g (cGcLocalCtrl …) = decide (cval = 1)` — a gadget ancilla, NOT a QPE wire) and a clean source
    register (loaded by G1, cleared by the Bennett second read G3, preserved across the controlled
    add G2). -/
def CGCInv (w bits numWin y acc cval : Nat) (g : Nat → Bool) : Prop :=
  GCInv w bits numWin y acc g
  ∧ g (cGcLocalCtrl w bits numWin) = decide (cval = 1)
  ∧ (∀ i, i < bits + 1 → g (srcA_idx (cGcLocalCtrl w bits numWin) i) = false)

/-- **★ THE CONTROLLED WINDOW-STEP LAW ★** (basis level).  One `cGcStep` on a clean `CGCInv acc cval`
    state yields `CGCInv acc' cval` with `acc' = (acc + Tⱼ[windowⱼ y]) % N` when the LOCAL control is on
    (`cval = 1`) and `acc' = acc` when it is off (`cval = 0`); every scratch register (source, read,
    carry, flag, AND-ancillas) is clean afterwards and the y-register / local control / Babbush root are
    preserved.  Control-only-the-value-mover; the Bennett second read clears the source (basis level). -/
theorem cGcInv_step (w n a N numWin y acc j cval : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1)
    (hj : j < numWin) (hacc : acc < N) (hcv : cval = 0 ∨ cval = 1)
    (g : Nat → Bool) (hg : CGCInv w (n + 1) numWin y acc cval g) :
    CGCInv w (n + 1) numWin y
        (if cval = 1 then (acc + WindowedArith.tableValue a N w j (WindowedArith.window w y j)) % N
         else acc) cval
        (EGate.applyNat (cGcStep w (n + 1) a N numWin j) g) := by
  obtain ⟨⟨hblock, hflag, hy, hanc, hctrl⟩, hqpe, hsrc0⟩ := hg
  set bits := n + 1 with hbitsdef
  set cQ := cGcLocalCtrl w bits numWin with hcQdef
  set v := WindowedArith.window w y j with hv_def
  set Tv := WindowedArith.tableValue a N w j v with hTv_def
  set biasedTv := 2 ^ (bits + 1) - (N - Tv) with hbTv_def
  set accV := if cval = 1 then (acc + Tv) % N else acc with haccVdef
  -- intermediate states (the lookup gate G1 = G3 is kept LITERAL so its lemmas apply)
  set gl := EGate.applyNat (unaryQROMPos (gcAIdxAt w bits j) (gcCAnc w bits numWin) (srcA_idx cQ)
      (bits + 1) (biasedTableValue a N bits w j) w (gcCtrl w bits numWin) 0) g with hgldef
  set gf := EGate.applyNat (cGidneyModAddRegMeasured bits N cQ) gl with hgfdef
  set tin := ctrlAdder_input_F (bits + 1) biasedTv acc cQ cval with htindef
  -- ===== bounds =====
  have hv_lt : v < 2 ^ w := WindowedArith.window_lt w y j
  have hTv_ltN : Tv < N := by rw [hTv_def]; unfold WindowedArith.tableValue; exact Nat.mod_lt _ hN
  have hacc_lt : acc < 2 ^ bits := lt_of_lt_of_le hacc hN2
  have haccV_ltN : accV < N := by
    rw [haccVdef]
    split_ifs with h
    · exact Nat.mod_lt _ hN
    · exact hacc
  have haccV_lt : accV < 2 ^ bits := lt_of_lt_of_le haccV_ltN hN2
  -- ===== layout / index facts =====
  have hYadd : adder_n_qubits (bits + 1) = 3 * (bits + 1) + 2 := by simp only [adder_n_qubits]
  have hcQ_eq : cQ = adder_n_qubits (bits + 1) + 1 + numWin * w + w + 1 := by
    rw [hcQdef]; simp only [cGcLocalCtrl, gcCtrl, gcYBase]
  have hcQ_ge : adder_n_qubits (bits + 1) + 1 ≤ cQ := by rw [hcQ_eq]; omega
  have hgcCtrl_ge : adder_n_qubits (bits + 1) + 1 ≤ gcCtrl w bits numWin := by
    simp only [gcCtrl, gcYBase]; omega
  have hjwin : j * w + w ≤ numWin * w := by
    calc j * w + w = (j + 1) * w := by ring
    _ ≤ numWin * w := Nat.mul_le_mul_right w hj
  -- ===== address decode (unchanged by the layout) =====
  have haddr : ∀ i, i < w → g (gcAIdxAt w bits j i) = v.testBit i := by
    intro i hi
    have hk : j * w + i < numWin * w := by omega
    have he : gcAIdxAt w bits j i = gcYBase bits + (j * w + i) := by simp only [gcAIdxAt]; ring
    rw [he, hy (j * w + i) hk, hv_def, window_testBit w y j i hi]
  have hdec : decodeReg (gcAIdxAt w bits j) w g = v := by
    rw [decodeReg_eq_mod_of_testBit (gcAIdxAt w bits j) w v g haddr, Nat.mod_eq_of_lt hv_lt]
  -- ===== disjointness bundle (state-independent) =====
  have hpos_inj : ∀ p q, p < bits + 1 → q < bits + 1 → srcA_idx cQ p = srcA_idx cQ q → p = q := by
    intro p q _ _ h; simp only [srcA_idx] at h; omega
  have hc_inj : ∀ i i', gcCAnc w bits numWin i = gcCAnc w bits numWin i' → i = i' := by
    intro i i' h; simp only [gcCAnc] at h; omega
  have h_anc_out : ∀ i q, i < w → q < bits + 1 → gcCAnc w bits numWin i ≠ srcA_idx cQ q := by
    intro i q hi _; simp only [gcCAnc, gcYBase, srcA_idx]; omega
  have h_anc_addr : ∀ i i', i < w → i' < w → gcCAnc w bits numWin i ≠ gcAIdxAt w bits j i' := by
    intro i i' _ hi'; simp only [gcCAnc, gcAIdxAt]; omega
  have h_addr_out : ∀ i q, i < w → q < bits + 1 → gcAIdxAt w bits j i ≠ srcA_idx cQ q := by
    intro i q hi _; simp only [gcAIdxAt, gcYBase, srcA_idx]; omega
  have h_ctrl_out : ∀ q, q < bits + 1 → gcCtrl w bits numWin ≠ srcA_idx cQ q := by
    intro q _; simp only [gcCtrl, gcYBase, srcA_idx]; omega
  have h_ctrl_anc : ∀ i, i < w → gcCtrl w bits numWin ≠ gcCAnc w bits numWin i := by
    intro i hi; simp only [gcCtrl, gcCAnc]; omega
  -- ===== a reusable "the lookup on any address-correct state loads the source" package =====
  -- G1 selection/frame/anc on the ORIGINAL state g
  have hgl_src : ∀ i, i < bits + 1 → gl (srcA_idx cQ i) = biasedTv.testBit i := by
    intro i hi
    have hsel := unaryQROMPos_selects_word (gcAIdxAt w bits j) (gcCAnc w bits numWin) (srcA_idx cQ)
      (bits + 1) (biasedTableValue a N bits w j) hpos_inj hc_inj w (gcCtrl w bits numWin) 0 g
      h_anc_out h_anc_addr h_addr_out h_ctrl_out h_ctrl_anc hanc i hi
    rw [hgldef]
    rw [hsel, hctrl, Bool.true_and, Nat.zero_add, hdec]
    simp only [biasedTableValue]
    rw [← hTv_def, ← hbTv_def, hsrc0 i hi, Bool.false_xor]
  have hgl_frame : ∀ q, (∀ i, i < bits + 1 → q ≠ srcA_idx cQ i) →
      (∀ i, i < w → q ≠ gcCAnc w bits numWin i) → gl q = g q := by
    intro q hqs hqa
    rw [hgldef]
    exact unaryQROMPos_frame (gcAIdxAt w bits j) (gcCAnc w bits numWin) (srcA_idx cQ) (bits + 1)
      (biasedTableValue a N bits w j) w (gcCtrl w bits numWin) 0 g q hqs hqa
  have hgl_anc : ∀ i, i < w → gl (gcCAnc w bits numWin i) = false := by
    intro i hi
    rw [hgldef]
    exact unaryQROMPos_anc_cleared (gcAIdxAt w bits j) (gcCAnc w bits numWin) (srcA_idx cQ) (bits + 1)
      (biasedTableValue a N bits w j) hc_inj w (gcCtrl w bits numWin) 0 g i hi
  -- ===== the bridge: gl agrees with `tin` on the keystone footprint =====
  have hg_low : ∀ q, q < adder_n_qubits (bits + 1) + 1 → g q = adder_input_F (bits + 1) 0 acc q := by
    intro q hq
    rcases Nat.lt_or_ge q (adder_n_qubits (bits + 1)) with h | h
    · exact hblock q h
    · have hqf : q = gcFlag bits := by simp only [gcFlag]; omega
      rw [hqf, hflag]
      simp only [gcFlag, adder_input_F, hYadd, show (3 * (bits + 1) + 2) % 3 = 2 by omega]
  have htin_low : ∀ q, q < adder_n_qubits (bits + 1) + 1 → tin q = adder_input_F (bits + 1) 0 acc q := by
    intro q hq
    rw [htindef]
    unfold ctrlAdder_input_F
    rw [if_neg (by omega), if_neg (by omega)]
  have hframe_low : ∀ q, q < adder_n_qubits (bits + 1) + 1 →
      (∀ i, i < bits + 1 → q ≠ srcA_idx cQ i) ∧ (∀ i, i < w → q ≠ gcCAnc w bits numWin i) := by
    intro q hq
    refine ⟨fun i hi => by simp only [srcA_idx]; omega, fun i hi => by simp only [gcCAnc, gcYBase]; omega⟩
  have hlow : ∀ q, q < adder_n_qubits (bits + 1) + 1 → gl q = tin q := by
    intro q hq
    obtain ⟨hqs, hqa⟩ := hframe_low q hq
    rw [hgl_frame q hqs hqa, hg_low q hq, ← htin_low q hq]
  have hc : gl cQ = tin cQ := by
    rw [hgl_frame cQ (fun i _ => by simp only [srcA_idx]; omega)
          (fun i _ => by simp only [gcCAnc, gcYBase]; omega), hqpe, htindef]
    unfold ctrlAdder_input_F; rw [if_pos rfl]
  have hsrc : ∀ i, i < bits + 1 → gl (srcA_idx cQ i) = tin (srcA_idx cQ i) := by
    intro i hi
    rw [hgl_src i hi, htindef]
    unfold ctrlAdder_input_F srcA_idx
    rw [if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  -- ===== transport gl → tin through the controlled keystone, then the value law =====
  have hgf_tin : ∀ q, q < adder_n_qubits (bits + 1) + 1 →
      gf q = EGate.applyNat (cGidneyModAddRegMeasured bits N cQ) tin q := by
    intro q hq
    rw [hgfdef]
    exact cGidneyModAddRegMeasured_footprint_congr n N cQ gl tin hcQ_ge hlow hc hsrc q hq
  -- the keystone's per-component post-state on the literal `tin` (branch on the control bit)
  have hkey :
      (∀ i, i < bits → EGate.applyNat (cGidneyModAddRegMeasured bits N cQ) tin (target_idx i)
        = accV.testBit i)
      ∧ EGate.applyNat (cGidneyModAddRegMeasured bits N cQ) tin (target_idx bits) = false
      ∧ EGate.applyNat (cGidneyModAddRegMeasured bits N cQ) tin (adder_n_qubits (bits + 1)) = false
      ∧ (∀ i, i < bits + 1 → EGate.applyNat (cGidneyModAddRegMeasured bits N cQ) tin (read_idx i) = false)
      ∧ (∀ i, i < bits + 1 → EGate.applyNat (cGidneyModAddRegMeasured bits N cQ) tin (carry_idx i) = false) := by
    rcases hcv with h0 | h1
    · have htin0 : tin = ctrlAdder_input_F (bits + 1) biasedTv acc cQ 0 := by rw [htindef, h0]
      have haccV0 : accV = acc := by rw [haccVdef, h0]; simp
      rw [htin0, haccV0, hbTv_def]
      obtain ⟨_, hbp, htp, hfl, hrd, hca⟩ :=
        cGidneyModAddRegMeasured_correct_false n N Tv acc cQ hN2 hacc hcQ_ge
      exact ⟨hbp, htp, hfl, hrd, hca⟩
    · have htin1 : tin = ctrlAdder_input_F (bits + 1) biasedTv acc cQ 1 := by rw [htindef, h1]
      have haccV1 : accV = (acc + Tv) % N := by rw [haccVdef, h1]; simp
      rw [htin1, haccV1, hbTv_def]
      obtain ⟨_, hbp, htp, hfl, hrd, hca⟩ :=
        cGidneyModAddRegMeasured_correct_true n N Tv acc cQ hN hN2 hacc hTv_ltN hcQ_ge
      exact ⟨hbp, htp, hfl, hrd, hca⟩
  obtain ⟨hk_tgt, hk_Q, hk_flag, hk_read, hk_carry⟩ := hkey
  -- ===== assemble gf's block = adder_input_F 0 accV, flag = 0 =====
  have hgf_block : ∀ q, q < adder_n_qubits (bits + 1) → gf q = adder_input_F (bits + 1) 0 accV q := by
    intro q hq
    have hqB : q < adder_n_qubits (bits + 1) + 1 := by omega
    rw [hgf_tin q hqB]
    by_cases hslack : 3 * (bits + 1) ≤ q
    · -- slack slots {read_idx(bits+1), target_idx(bits+1)}: both sides are false
      have hAF0 : ∀ x : Nat, adder_input_F (bits + 1) 0 x q = false := by
        intro x
        rcases (show q = read_idx (bits + 1) ∨ q = target_idx (bits + 1) by
            rw [hYadd] at hq; simp only [read_idx, target_idx]; omega) with hqr | hqt
        · rw [hqr, adder_input_F_at_read]; simp
        · rw [hqt, adder_input_F_at_target]; simp
      rw [cGidneyModAddRegMeasured_preserves_slack n N cQ q hslack hq tin, htin_low q hqB,
          hAF0 acc, hAF0 accV]
    · simp only [not_le] at hslack
      rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 by omega) with h | h | h
      · have hjW : q / 3 < bits + 1 := by rw [hYadd] at hq; omega
        rw [show q = read_idx (q / 3) by simp only [read_idx]; omega, hk_read _ hjW,
            adder_input_F_at_read]; simp
      · have hqt : q = target_idx (q / 3) := by simp only [target_idx]; omega
        rw [hqt]
        by_cases hjbits : q / 3 < bits
        · rw [hk_tgt _ hjbits, adder_input_F_at_target,
              decide_eq_true (show q / 3 < bits + 1 by omega), Bool.true_and]
        · have hqeq : q / 3 = bits := by rw [hYadd] at hq; omega
          rw [hqeq, hk_Q, adder_input_F_at_target, Nat.testBit_lt_two_pow haccV_lt]; simp
      · have hjW : q / 3 < bits + 1 := by rw [hYadd] at hq; omega
        rw [show q = carry_idx (q / 3) by simp only [carry_idx]; omega, hk_carry _ hjW,
            adder_input_F_at_carry]
  have hgf_flag : gf (adder_n_qubits (bits + 1)) = false := by
    rw [hgf_tin (adder_n_qubits (bits + 1)) (by omega)]; exact hk_flag
  -- ===== gf preserves the local control, source word, y-register, Babbush root, ancillas =====
  have hgf_src : ∀ i, i < bits + 1 → gf (srcA_idx cQ i) = biasedTv.testBit i := by
    intro i hi
    rw [hgfdef, cGidneyModAddRegMeasured_src_preserved n N cQ i hcQ_ge gl, hgl_src i hi]
  have hgf_ctrl : gf cQ = decide (cval = 1) := by
    rw [hgfdef, cGidneyModAddRegMeasured_ctrl_preserved n N cQ hcQ_ge gl,
        hgl_frame cQ (fun i _ => by simp only [srcA_idx]; omega)
          (fun i _ => by simp only [gcCAnc, gcYBase]; omega), hqpe]
  have hgf_high : ∀ q, adder_n_qubits (bits + 1) + 1 ≤ q → gf q = gl q := by
    intro q hq
    rw [hgfdef, cGidneyModAddRegMeasured_frame_ge n N cQ q hq gl]
  have hgf_y : ∀ k, k < numWin * w → gf (gcYBase bits + k) = y.testBit k := by
    intro k hk
    rw [hgf_high _ (by simp only [gcYBase]; omega),
        hgl_frame _ (fun i _ => by simp only [srcA_idx, gcYBase]; omega)
          (fun i _ => by simp only [gcCAnc, gcYBase]; omega)]
    exact hy k hk
  have hgf_root : gf (gcCtrl w bits numWin) = true := by
    rw [hgf_high _ hgcCtrl_ge,
        hgl_frame _ (fun i _ => by simp only [gcCtrl, srcA_idx, gcYBase]; omega)
          (fun i hi => h_ctrl_anc i hi)]
    exact hctrl
  have hgf_addr : ∀ i, i < w → gf (gcAIdxAt w bits j i) = v.testBit i := by
    intro i hi
    rw [hgf_high _ (by simp only [gcAIdxAt, gcYBase]; omega),
        hgl_frame _ (fun i' hi' => by simp only [gcAIdxAt, srcA_idx, gcYBase]; omega)
          (fun i' hi' => by simp only [gcAIdxAt, gcCAnc]; omega)]
    exact haddr i hi
  have hgf_anc : ∀ i, i < w → gf (gcCAnc w bits numWin i) = false := by
    intro i hi
    rw [hgf_high _ (by simp only [gcCAnc, gcYBase]; omega)]
    exact hgl_anc i hi
  -- ===== G3 (Bennett second read): clears the source, frames the rest =====
  have hdec_gf : decodeReg (gcAIdxAt w bits j) w gf = v := by
    rw [decodeReg_eq_mod_of_testBit (gcAIdxAt w bits j) w v gf hgf_addr, Nat.mod_eq_of_lt hv_lt]
  set gff := EGate.applyNat (unaryQROMPos (gcAIdxAt w bits j) (gcCAnc w bits numWin) (srcA_idx cQ)
      (bits + 1) (biasedTableValue a N bits w j) w (gcCtrl w bits numWin) 0) gf with hgffdef
  have hgff_eq : EGate.applyNat (cGcStep w bits a N numWin j) g = gff := by
    rw [hgffdef, hgfdef, hgldef, hcQdef]; rfl
  have hgff_src : ∀ i, i < bits + 1 → gff (srcA_idx cQ i) = false := by
    intro i hi
    have hsel := unaryQROMPos_selects_word (gcAIdxAt w bits j) (gcCAnc w bits numWin) (srcA_idx cQ)
      (bits + 1) (biasedTableValue a N bits w j) hpos_inj hc_inj w (gcCtrl w bits numWin) 0 gf
      h_anc_out h_anc_addr h_addr_out h_ctrl_out h_ctrl_anc hgf_anc i hi
    rw [hgffdef, hsel, hgf_root, Bool.true_and, Nat.zero_add, hdec_gf]
    simp only [biasedTableValue]
    rw [← hTv_def, ← hbTv_def, hgf_src i hi, Bool.xor_self]
  have hgff_frame : ∀ q, (∀ i, i < bits + 1 → q ≠ srcA_idx cQ i) →
      (∀ i, i < w → q ≠ gcCAnc w bits numWin i) → gff q = gf q := by
    intro q hqs hqa
    rw [hgffdef]
    exact unaryQROMPos_frame (gcAIdxAt w bits j) (gcCAnc w bits numWin) (srcA_idx cQ) (bits + 1)
      (biasedTableValue a N bits w j) w (gcCtrl w bits numWin) 0 gf q hqs hqa
  have hgff_anc : ∀ i, i < w → gff (gcCAnc w bits numWin i) = false := by
    intro i hi
    rw [hgffdef]
    exact unaryQROMPos_anc_cleared (gcAIdxAt w bits j) (gcCAnc w bits numWin) (srcA_idx cQ) (bits + 1)
      (biasedTableValue a N bits w j) hc_inj w (gcCtrl w bits numWin) 0 gf i hi
  -- ===== assemble the post-step CGCInv =====
  rw [hgff_eq]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- block
    intro q hq
    rw [hgff_frame q (fun i _ => by simp only [srcA_idx]; omega)
          (fun i _ => by simp only [gcCAnc, gcYBase]; omega)]
    exact hgf_block q hq
  · -- flag
    show gff (gcFlag bits) = false
    rw [hgff_frame (gcFlag bits) (fun i _ => by simp only [gcFlag, srcA_idx]; omega)
          (fun i _ => by simp only [gcFlag, gcCAnc, gcYBase]; omega)]
    exact hgf_flag
  · -- y-register
    intro k hk
    rw [hgff_frame _ (fun i _ => by simp only [gcYBase, srcA_idx]; omega)
          (fun i _ => by simp only [gcYBase, gcCAnc]; omega)]
    exact hgf_y k hk
  · -- ancillas
    intro i hi; exact hgff_anc i hi
  · -- Babbush root
    show gff (gcCtrl w bits numWin) = true
    rw [hgff_frame _ (fun i _ => by simp only [gcCtrl, srcA_idx, gcYBase]; omega)
          (fun i hi => h_ctrl_anc i hi)]
    exact hgf_root
  · -- local control
    rw [hgff_frame cQ (fun i _ => by simp only [srcA_idx]; omega)
          (fun i _ => by simp only [gcCAnc, gcYBase]; omega)]
    exact hgf_ctrl
  · -- source clean
    intro i hi; exact hgff_src i hi

/-- Control-ON specialization: `cGcStep` computes the reduced lookup-add into the accumulator. -/
theorem cGcInv_step_true (w n a N numWin y acc j : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1)
    (hj : j < numWin) (hacc : acc < N) (g : Nat → Bool) (hg : CGCInv w (n + 1) numWin y acc 1 g) :
    CGCInv w (n + 1) numWin y
        ((acc + WindowedArith.tableValue a N w j (WindowedArith.window w y j)) % N) 1
        (EGate.applyNat (cGcStep w (n + 1) a N numWin j) g) := by
  have h := cGcInv_step w n a N numWin y acc j 1 hw hN hN2 hbw hj hacc (Or.inr rfl) g hg
  simpa using h

/-- Control-OFF specialization: `cGcStep` leaves the accumulator unchanged, scratch clean. -/
theorem cGcInv_step_false (w n a N numWin y acc j : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1)
    (hj : j < numWin) (hacc : acc < N) (g : Nat → Bool) (hg : CGCInv w (n + 1) numWin y acc 0 g) :
    CGCInv w (n + 1) numWin y acc 0 (EGate.applyNat (cGcStep w (n + 1) a N numWin j) g) := by
  have h := cGcInv_step w n a N numWin y acc j 0 hw hN hN2 hbw hj hacc (Or.inl rfl) g hg
  simpa using h

/-! ## §4. The windowed FOLD `cGcMulN`/`cGcMul` (mirrors `gcMulN`/`gcMul`) and its fold laws. -/

/-- The first `m` controlled windows — the controlled analogue of `gcMulN`. -/
def cGcMulN (w bits a N numWin m : Nat) : EGate :=
  (List.range m).foldl (fun g j => EGate.seq g (cGcStep w bits a N numWin j)) (EGate.base Gate.I)

/-- The whole controlled windowed mod-N multiply-add gadget — controlled analogue of `gcMul`. -/
def cGcMul (w bits a N numWin : Nat) : EGate := cGcMulN w bits a N numWin numWin

/-- `cGcMulN` splits off its last window (the `foldl`-over-`range` unfolding used by every fold law). -/
private theorem cGcMulN_succ (w n a N numWin m : Nat) :
    cGcMulN w (n + 1) a N numWin (m + 1)
      = EGate.seq (cGcMulN w (n + 1) a N numWin m) (cGcStep w (n + 1) a N numWin m) := by
  unfold cGcMulN
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem cGcMulN_zero_apply (w n a N numWin : Nat) (g : Nat → Bool) :
    EGate.applyNat (cGcMulN w (n + 1) a N numWin 0) g = g := by
  simp [cGcMulN, EGate.applyNat, Gate.applyNat_I]

/-- **Control-TRUE fold law** — from a clean `CGCInv acc 1`, after `m ≤ numWin` windows the
    accumulator is the per-step-reduced lookup fold `windowedLookupFold a N w (windowⱼ y) m acc`
    (mirrors `gcInv_fold`, invoking `cGcInv_step_true`). -/
theorem cGcInv_fold_true (w n a N numWin y acc : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1) (hacc : acc < N)
    (g : Nat → Bool) (hg : CGCInv w (n + 1) numWin y acc 1 g) :
    ∀ m, m ≤ numWin →
      CGCInv w (n + 1) numWin y
          (WindowedArith.windowedLookupFold a N w (WindowedArith.window w y) m acc) 1
          (EGate.applyNat (cGcMulN w (n + 1) a N numWin m) g) := by
  have hfoldlt : ∀ m, WindowedArith.windowedLookupFold a N w (WindowedArith.window w y) m acc < N := by
    intro m; cases m with
    | zero => exact hacc
    | succ k => exact Nat.mod_lt _ hN
  intro m
  induction m with
  | zero =>
      intro _
      rw [show WindowedArith.windowedLookupFold a N w (WindowedArith.window w y) 0 acc = acc from rfl,
          cGcMulN_zero_apply]
      exact hg
  | succ m ih =>
      intro hm
      have hkn : m < numWin := by omega
      rw [cGcMulN_succ]
      show CGCInv w (n + 1) numWin y
          (WindowedArith.windowedLookupFold a N w (WindowedArith.window w y) (m + 1) acc) 1
          (EGate.applyNat (cGcStep w (n + 1) a N numWin m)
            (EGate.applyNat (cGcMulN w (n + 1) a N numWin m) g))
      rw [show WindowedArith.windowedLookupFold a N w (WindowedArith.window w y) (m + 1) acc
            = (WindowedArith.windowedLookupFold a N w (WindowedArith.window w y) m acc
                + WindowedArith.tableValue a N w m (WindowedArith.window w y m)) % N from rfl]
      exact cGcInv_step_true w n a N numWin y
        (WindowedArith.windowedLookupFold a N w (WindowedArith.window w y) m acc) m
        hw hN hN2 hbw hkn (hfoldlt m) _ (ih (by omega))

/-- **Control-FALSE fold law** — from a clean `CGCInv acc 0`, all `m ≤ numWin` windows leave the
    accumulator UNCHANGED (and every scratch register clean/preserved), via `cGcInv_step_false`. -/
theorem cGcInv_fold_false (w n a N numWin y acc : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1) (hacc : acc < N)
    (g : Nat → Bool) (hg : CGCInv w (n + 1) numWin y acc 0 g) :
    ∀ m, m ≤ numWin →
      CGCInv w (n + 1) numWin y acc 0 (EGate.applyNat (cGcMulN w (n + 1) a N numWin m) g) := by
  intro m
  induction m with
  | zero => intro _; rw [cGcMulN_zero_apply]; exact hg
  | succ m ih =>
      intro hm
      have hkn : m < numWin := by omega
      rw [cGcMulN_succ]
      exact cGcInv_step_false w n a N numWin y acc m hw hN hN2 hbw hkn hacc _ (ih (by omega))

/-- **Combined fold law** — the auditor's `if cval` form: the accumulator is the reduced lookup fold
    when the local control is on, and unchanged when off. -/
theorem cGcInv_fold (w n a N numWin y acc cval : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1) (hacc : acc < N)
    (hcv : cval = 0 ∨ cval = 1) (g : Nat → Bool) (hg : CGCInv w (n + 1) numWin y acc cval g) :
    ∀ m, m ≤ numWin →
      CGCInv w (n + 1) numWin y
          (if cval = 1 then WindowedArith.windowedLookupFold a N w (WindowedArith.window w y) m acc
           else acc) cval
          (EGate.applyNat (cGcMulN w (n + 1) a N numWin m) g) := by
  intro m hm
  rcases hcv with h | h
  · subst h; simpa using cGcInv_fold_false w n a N numWin y acc hw hN hN2 hbw hacc g hg m hm
  · subst h; simpa using cGcInv_fold_true w n a N numWin y acc hw hN hN2 hbw hacc g hg m hm

/-! ## §5. A concrete clean input and the whole-multiplier value corollaries. -/

/-- The canonical clean gadget input: accumulator/target block clear (`acc = 0`), y-register holds
    `y`, Babbush root set, the LOCAL control set to `cval`, all AND-ancillas + source register clear. -/
def cGcInit (w bits numWin y cval : Nat) : Nat → Bool := fun q =>
  if q = gcCtrl w bits numWin then true
  else if q = cGcLocalCtrl w bits numWin then decide (cval = 1)
  else if gcYBase bits ≤ q ∧ q < gcYBase bits + numWin * w then y.testBit (q - gcYBase bits)
  else false

theorem cGcInv_init (w bits numWin y cval : Nat) :
    CGCInv w bits numWin y 0 cval (cGcInit w bits numWin y cval) := by
  have hgc : gcCtrl w bits numWin = gcYBase bits + numWin * w + w := rfl
  have hlc : cGcLocalCtrl w bits numWin = gcCtrl w bits numWin + 1 := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro q hq
    rw [adder_input_F_zero]
    unfold cGcInit
    rw [if_neg (by simp only [gcCtrl, gcYBase]; omega), if_neg (by simp only [cGcLocalCtrl, gcCtrl, gcYBase]; omega),
        if_neg (by simp only [gcYBase]; omega)]
  · unfold cGcInit
    rw [if_neg (by simp only [gcFlag, gcCtrl, gcYBase]; omega),
        if_neg (by simp only [gcFlag, cGcLocalCtrl, gcCtrl, gcYBase]; omega),
        if_neg (by simp only [gcFlag, gcYBase]; omega)]
  · intro k hk
    unfold cGcInit
    rw [if_neg (by simp only [gcCtrl, gcYBase]; omega),
        if_neg (by simp only [cGcLocalCtrl, gcCtrl, gcYBase]; omega), if_pos ⟨by omega, by omega⟩]
    congr 1; omega
  · intro i hi
    unfold cGcInit
    rw [if_neg (by simp only [gcCtrl, gcCAnc, gcYBase]; omega),
        if_neg (by simp only [cGcLocalCtrl, gcCtrl, gcCAnc, gcYBase]; omega),
        if_neg (by simp only [gcCAnc, gcYBase]; omega)]
  · unfold cGcInit; rw [if_pos rfl]
  · unfold cGcInit
    rw [if_neg (by simp only [cGcLocalCtrl, gcCtrl]; omega), if_pos rfl]
  · intro i hi
    unfold cGcInit
    rw [if_neg (by simp only [srcA_idx, cGcLocalCtrl, gcCtrl, gcYBase]; omega),
        if_neg (by simp only [srcA_idx, cGcLocalCtrl]; omega),
        if_neg (by simp only [srcA_idx, cGcLocalCtrl, gcCtrl, gcYBase]; omega)]

/-- **★ CONTROL-TRUE whole-multiplier value ★** — with the local control on, `cGcMul` computes
    `target ↦ (acc + a·y) mod N` (mirrors `gcMul_value`, using `windowedLookupFold_modProductAdd`). -/
theorem cGcMul_value_true (w n a N numWin y acc : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1)
    (hacc : acc < N) (hy : y < (2 ^ w) ^ numWin)
    (g : Nat → Bool) (hg : CGCInv w (n + 1) numWin y acc 1 g) :
    gidney_target_val (n + 1) (EGate.applyNat (cGcMul w (n + 1) a N numWin) g) = (acc + a * y) % N := by
  rw [show cGcMul w (n + 1) a N numWin = cGcMulN w (n + 1) a N numWin numWin from rfl]
  obtain ⟨⟨hblock, _, _, _, _⟩, _, _⟩ :=
    cGcInv_fold_true w n a N numWin y acc hw hN hN2 hbw hacc g hg numWin (le_refl _)
  have hval : WindowedArith.windowedLookupFold a N w (WindowedArith.window w y) numWin acc
      = (acc + a * y) % N :=
    WindowedArith.windowedLookupFold_modProductAdd a N w numWin y acc hacc hy
  have hdecode : gidney_target_val (n + 1) (EGate.applyNat (cGcMulN w (n + 1) a N numWin numWin) g)
      = WindowedArith.windowedLookupFold a N w (WindowedArith.window w y) numWin acc % 2 ^ (n + 1) := by
    apply FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.gidney_target_val_low (n + 1)
      (WindowedArith.windowedLookupFold a N w (WindowedArith.window w y) numWin acc)
    intro i hi
    rw [hblock (target_idx i) (by simp only [target_idx, adder_n_qubits]; omega),
        adder_input_F_at_target, decide_eq_true (show i < (n + 1) + 1 by omega), Bool.true_and]
  rw [hdecode, hval, Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ hN) hN2)]

/-- **★ CONTROL-TRUE, canonical clean input ★** — from the zero-accumulator `cGcInit … 1`, `cGcMul`
    computes exactly `y ↦ (a·y) mod N`. -/
theorem cGcMul_value_init_true (w n a N numWin y : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1)
    (hy : y < (2 ^ w) ^ numWin) :
    gidney_target_val (n + 1)
        (EGate.applyNat (cGcMul w (n + 1) a N numWin) (cGcInit w (n + 1) numWin y 1)) = (a * y) % N := by
  have h := cGcMul_value_true w n a N numWin y 0 hw hN hN2 hbw hN hy _ (cGcInv_init w (n + 1) numWin y 1)
  simpa using h

/-- **★ CONTROL-FALSE whole-multiplier value ★** — with the local control off, `cGcMul` leaves the
    accumulator UNCHANGED (`target ↦ acc`). -/
theorem cGcMul_value_false (w n a N numWin y acc : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1) (hacc : acc < N)
    (g : Nat → Bool) (hg : CGCInv w (n + 1) numWin y acc 0 g) :
    gidney_target_val (n + 1) (EGate.applyNat (cGcMul w (n + 1) a N numWin) g) = acc := by
  rw [show cGcMul w (n + 1) a N numWin = cGcMulN w (n + 1) a N numWin numWin from rfl]
  obtain ⟨⟨hblock, _, _, _, _⟩, _, _⟩ :=
    cGcInv_fold_false w n a N numWin y acc hw hN hN2 hbw hacc g hg numWin (le_refl _)
  have hdecode : gidney_target_val (n + 1) (EGate.applyNat (cGcMulN w (n + 1) a N numWin numWin) g)
      = acc % 2 ^ (n + 1) := by
    apply FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.gidney_target_val_low (n + 1) acc
    intro i hi
    rw [hblock (target_idx i) (by simp only [target_idx, adder_n_qubits]; omega),
        adder_input_F_at_target, decide_eq_true (show i < (n + 1) + 1 by omega), Bool.true_and]
  rw [hdecode, Nat.mod_eq_of_lt (lt_of_lt_of_le hacc hN2)]

/-! ## §6. Exact (CONSERVATIVE) resource count on the folded syntactic object. -/

/-- **T-count of the folded gadget** `m · (14·(2^w − 1) + 21·(bits+1))` — mirrors `tcount_gcMulN`. -/
theorem tcount_cGcMulN (w n a N numWin m : Nat) :
    EGate.tcount (cGcMulN w (n + 1) a N numWin m) = m * (14 * (2 ^ w - 1) + 21 * (n + 2)) := by
  induction m with
  | zero => simp [cGcMulN, EGate.tcount, Gate.tcount]
  | succ k ih =>
      rw [cGcMulN_succ]
      show EGate.tcount (cGcMulN w (n + 1) a N numWin k) + EGate.tcount (cGcStep w (n + 1) a N numWin k)
          = (k + 1) * (14 * (2 ^ w - 1) + 21 * (n + 2))
      rw [ih, tcount_cGcStep]; ring

/-- **★ Toffoli count of the whole controlled multiplier ★** `numWin · (2·(2^w − 1) + 3·(bits+1))`.
    CONSERVATIVE: the `2·(2^w − 1)` per step reflects the TWO lookups (G1 + Bennett G3), an ~2×
    over-count vs the paper's single-lookup accounting — see the header.  NOT paper-faithful. -/
theorem toffoli_cGcMul (w n a N numWin : Nat) :
    EGate.toffoli (cGcMul w (n + 1) a N numWin) = numWin * (2 * (2 ^ w - 1) + 3 * (n + 2)) := by
  unfold cGcMul EGate.toffoli
  rw [tcount_cGcMulN, show numWin * (14 * (2 ^ w - 1) + 21 * (n + 2))
        = (numWin * (2 * (2 ^ w - 1) + 3 * (n + 2))) * 7 by ring, Nat.mul_div_cancel _ (by norm_num)]

/-! ## §7. NEXT BRIDGE (designed, NOT built) — routing a real QPE qubit into the local control.

  `cGcMul` is controlled by the LOCAL ancilla `cGcLocalCtrl`, not a phase-estimation wire.  To obtain
  a genuine QPE-controlled stage one must ROUTE a real QPE qubit `j` into `cGcLocalCtrl` — honestly, a
  reversible copy that is uncomputed, e.g.

      cGcRoutedStage j := CNOT(j, cGcLocalCtrl) ; cGcMul … ; CNOT(j, cGcLocalCtrl)

  (a `Gate.CX` before/after, or a `map_qubits` embedding placing qubit `j` at `cGcLocalCtrl`).  Its
  basis theorem would read: on a clean input with `cGcLocalCtrl = 0`, the routed stage acts as
  `cGcMul` gated on `f j` and RESTORES `cGcLocalCtrl = f j`'s copy to `0` (control ancilla returned
  clean).  Only THEN — with the routed stage an actual `EGate`/`EGate.toCom` `BaseCom` controlled by
  QPE qubit `j`, plus its basis correctness — would instantiating `cainxu_gidney_named_measuredQPE_…`'s
  `stageAt` be honest.  This is NOT built here, and `h_output` (the measured-vs-reversible QPE output
  equality) remains open.  Do NOT read the theorems above as a QPE stage. -/

end FormalRV.Shor.GidneyControlledStep

-- ✅ resource counts on the EXACT cGcStep / cGcMul objects (two lookups + controlled add, CONSERVATIVE):
#verify_clean FormalRV.Shor.GidneyControlledStep.tcount_cGcStep
#verify_clean FormalRV.Shor.GidneyControlledStep.toffoli_cGcStep
#verify_clean FormalRV.Shor.GidneyControlledStep.tcount_cGcMulN
#verify_clean FormalRV.Shor.GidneyControlledStep.toffoli_cGcMul
-- ✅ the controlled window-step laws (basis level): control-true / control-false / combined:
#verify_clean FormalRV.Shor.GidneyControlledStep.cGcInv_step
#verify_clean FormalRV.Shor.GidneyControlledStep.cGcInv_step_true
#verify_clean FormalRV.Shor.GidneyControlledStep.cGcInv_step_false
-- ✅ the windowed FOLD laws (basis level): control-true / control-false / combined + clean init:
#verify_clean FormalRV.Shor.GidneyControlledStep.cGcInv_fold_true
#verify_clean FormalRV.Shor.GidneyControlledStep.cGcInv_fold_false
#verify_clean FormalRV.Shor.GidneyControlledStep.cGcInv_fold
#verify_clean FormalRV.Shor.GidneyControlledStep.cGcInv_init
-- ✅ whole-multiplier value corollaries: control-true (acc+a·y)%N / init (a·y)%N / control-false acc:
#verify_clean FormalRV.Shor.GidneyControlledStep.cGcMul_value_true
#verify_clean FormalRV.Shor.GidneyControlledStep.cGcMul_value_init_true
#verify_clean FormalRV.Shor.GidneyControlledStep.cGcMul_value_false
