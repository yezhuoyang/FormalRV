/-
  FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917), loop3 -- the EXTERNAL-EXPONENT-REGISTER
  parameterization: loop3's per-round value chain reads its exponent from an
  ARBITRARY EXTERNAL register base `eBase` (rather than the block-internal base
  `1 + 2(wE+wM) + (2bits+1) + numWin*wM` hardcoded in the sibling
  `RealModexpLoop3ModP`).  This lets loop3 read the SHARED `Q_dlog` register in
  place, faithful to the paper's in-place assembly.

  ## What this file delivers

  The sibling `RealModexpLoop3ModP` pins the exponent register at loop3's OWN
  block-internal base, so it cannot read a register owned by a DIFFERENT stage
  (e.g. the shared `Q_dlog` low bits).  This file PARAMETERIZES the whole value
  chain by an external `eBase`, carrying the placement side-condition `EBaseOK`
  (disjointness of the exponent register from loop3's footprint), and re-proves
  the chain on the eBase-threaded gate `measWindowedExpModPE`:

    * `ExpModNStepInvE` -- the invariant with the exponent register at `eBase`
      (the frame conjunct SPLIT into local footprint + the external exponent
      conjunct (E));
    * `measExpWindowModNStepOf_advances_E` / `measWindowedExpModPPass_value_E`
      -- the single-step advance + pass fold (the TWO HARDEST laws, copied from
      the proven spike);
    * `measExpWindowModPInPlaceOfE` / `_value_E` -- the per-exp-window in-place
      round (forward multiply ; accY swap ; inverse clear);
    * `measWindowedExpModPE` / `measWindowedExpModP_fold_E` /
      `measWindowedExpModP_value_E` -- the outer exponentiation fold + the
      HEADLINE `y <- g_p^e * y mod p` reading `e` from the EXTERNAL register;
    * `rowLoop3QuantumModP_value_E` -- the loop3 headline at `wE = wM = w3`,
      `y = 1`, landing the y-register at `g_p^S mod p` reading `S` from the
      external register;
    * `rowLoop3_reads_external_exponent` -- the PAYOFF placement lemma: `eBase`
      is a FREE external parameter satisfying `EBaseOK`, so loop3 can read the
      SHARED `Q_dlog` register (any external base satisfying `EBaseOK` works).

  The offset-FREE arithmetic (`modPRowFold`, `modPRowFold_eq_mul`,
  `modP_partialProduct_collapse`, `modP_unit_clear`, `modPRowFold_inverse_clear`)
  NEVER mentions the exponent-register base, so it is REUSED VERBATIM from
  `RealModexpLoop3ModP`.

  ## HONEST NOTE -- Cuccaro scratch overhead (documented, constant-factor)

  `rowLoop3QuantumModP` (and hence this eBase variant) uses the CUCCARO adder
  (block width ~ `2*bits + 1`) for the inner add.  That is MORE scratch than the
  paper's Gidney MEASURED loop3 adder.  This is a documented CONSTANT-FACTOR qubit
  overhead on the peak -- NOT the structural stacked-vs-reused-register issue this
  file addresses (which is about WHICH register the exponent is read from, and is
  fixed here by the external `eBase`).  The T/Toffoli COUNT is unaffected (the
  count laws are shared with the sibling); only the peak qubit width carries the
  Cuccaro surcharge.

  ## Numerical confidence (established elsewhere)

  The validated paper simulator confirms loop3 reads `Q_dlog`'s low `nlow` bits
  (the reduced dlog sum `S`) and produces residue `= g_p^S mod p = M mod p`
  (`M = G^e mod N`).  So the SEMANTIC of reading an external exponent register is
  validated; this file is the Lean parameterization of that semantic.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  NOT wired into any aggregate root.  ASCII-only comments.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3ModP

namespace FormalRV.Audit.Gidney2025.RealModexpLoop3EBase

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredWindowedModN
open FormalRV.Audit.Gidney2025.RealModexpLoop3Windowed (mSel expProdFold expProdFold_eq_prod expProdFold_collapse)
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP

/-============================================================================
  PART 1 -- The PARAMETRIC invariant with an EXTERNAL exponent base `eBase`.
  (Copied VERBATIM from the proven spike `_Loop3EBaseSpike`.)

  Layout (loop3's LOCAL block is fixed; the exponent register floats free):
    q_start = 1 + 2*(wE+wM)              (adder base, span 2*bits+1)
    yBase   = q_start + (2*bits+1)       (y-register, numWin*wM bits)
    flagPos = yBase + numWin*wM          (underflow flag, one qubit)   -- INTERNAL
    eBase   = an ARBITRARY external base (>= flagPos+1, disjoint)      -- EXTERNAL
============================================================================-/

/-- `eBase` placement side-condition: strictly above the internal flag position
    (so the exponent register is off loop3's whole footprint) and above
    `2*(wM+wE)` (so the copy-control disjointness `copyWindowAt_ctrl_ne` holds and
    every `ulookup_address_idx i` sits strictly below `eBase`). -/
def EBaseOK (wE wM bits numWin numExpWin eBase : Nat) : Prop :=
  1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE < eBase
  ∧ 2 * (wM + wE) ≤ eBase

/-- **The PARAMETRIC step-invariant** (external exponent base `eBase`).
    (F0) off the adder block, off the flag, off AND BELOW the exponent register,
         `g = expMulInputOf ...` (the LOCAL ctrl/address/AND/y content; the
         exponent slot of the reference is NOT consulted);
    (E)  the external exponent register holds `encodeReg eBase (numExpWin*wE) e`;
    (D) addend clean; (C) carry-in clean; (G) flag clean;
    (V) accumulator decodes bit-for-bit to the running mod-N sum `s`. -/
def ExpModNStepInvE (wE wM bits numWin numExpWin eBase y e s : Nat)
    (g : Nat → Bool) : Prop :=
  (∀ p, ¬ inBlock (1 + 2 * (wE + wM)) (2 * bits + 1) p →
      p ≠ 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE →
      p < eBase →
      g p = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e p)
  ∧ (∀ i, i < numExpWin * wE → g (eBase + i) = encodeReg eBase (numExpWin * wE) e (eBase + i))
  ∧ (∀ l, l < bits → g (cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l) = false)
  ∧ g (1 + 2 * (wE + wM)) = false
  ∧ g (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) = false
  ∧ (∀ i, i < bits → g (1 + 2 * (wE + wM) + 2 * i + 1) = s.testBit i)

/-============================================================================
  PART 2 -- The PARAMETRIC single-step advance.  (Copied VERBATIM from the spike.)
============================================================================-/

theorem measExpWindowModNStepOf_advances_E
    (wE wM bits N numWin numExpWin eBase y e k j s : Nat) (T : Nat → Nat)
    (hwM : 0 < wM) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hTred : ∀ addr, T addr < N)
    (hk : k < numExpWin) (hj : j < numWin) (hs : s < N)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase)
    (g : Nat → Bool)
    (hg : ExpModNStepInvE wE wM bits numWin numExpWin eBase y e s g) :
    ExpModNStepInvE wE wM bits numWin numExpWin eBase y e
      ((s + T (WindowedArith.window wM y j
                + 2 ^ wM * WindowedArith.window wE e k)) % N)
      (EGate.applyNat
        (measExpWindowModNStepOf wE wM bits N T (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + (2 * bits + 1))
          eBase
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE)
          k j) g) := by
  obtain ⟨hF, hE, hD, hC, hG, hV⟩ := hg
  obtain ⟨hEB_hi, hEB_lo⟩ := hEB
  set q_start := 1 + 2 * (wE + wM) with hqs
  set yBase := 1 + 2 * (wE + wM) + (2 * bits + 1) with hyb
  set flagPos := 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE with hfp
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  -- window range facts
  have hjw_le : j * wM + wM ≤ numWin * wM := by
    have h1 : (j + 1) * wM ≤ numWin * wM := Nat.mul_le_mul_right wM (by omega)
    have h2 : (j + 1) * wM = j * wM + wM := by ring
    omega
  have hke_le : k * wE + wE ≤ numExpWin * wE := by
    have h1 : (k + 1) * wE ≤ numExpWin * wE := Nat.mul_le_mul_right wE (by omega)
    have h2 : (k + 1) * wE = k * wE + wE := by ring
    omega
  -- copy-control disjointness: eBase copy needs 2*(wM+wE) <= eBase (from EBaseOK)
  have hctrlM : ∀ i k', i < wM → k' < wM →
      yBase + j * wM + i ≠ ulookup_address_idx (0 + k') :=
    copyWindowAt_ctrl_ne wM yBase j 0 (by rw [hyb]; omega)
  have hctrlE : ∀ i k', i < wE → k' < wE →
      eBase + k * wE + i ≠ ulookup_address_idx (wM + k') :=
    copyWindowAt_ctrl_ne wE eBase k wM (by omega)
  -- off-block facts for the two data registers
  have hy_out : ∀ i, i < wM →
      ¬ inBlock q_start (2 * bits + 1) (yBase + j * wM + i) := by
    intro i hi; rw [hqs, hyb]; unfold inBlock; omega
  -- exponent-register wires sit ABOVE the flag (>= eBase > flagPos)
  have he_gt_flag : ∀ i, i < wE → eBase + k * wE + i ≠ flagPos := by
    intro i hi; rw [hfp]; omega
  -- pre-copy (g) register values
  have hg_ctrl : g ulookup_ctrl_idx = true := by
    rw [hF _ (by rw [hqs]; unfold inBlock ulookup_ctrl_idx; omega)
          (by rw [hfp]; unfold ulookup_ctrl_idx; omega)
          (by unfold ulookup_ctrl_idx; omega)]
    exact expMulInputOf_ctrl cuccaroAdder wE wM bits numWin numExpWin y e
  have hg_addr_clean : ∀ i, i < wE + wM → g (ulookup_address_idx i) = false := by
    intro i hi
    rw [hF _ (by rw [hqs]; unfold inBlock ulookup_address_idx; omega)
          (by rw [hfp]; unfold ulookup_address_idx; omega)
          (by unfold ulookup_address_idx; omega)]
    exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
      (by rw [hspan]; unfold ulookup_address_idx; omega)
  have hg_and_clean : ∀ i, i < wE + wM → g (ulookup_and_idx i) = false := by
    intro i hi
    rw [hF _ (by rw [hqs]; unfold inBlock ulookup_and_idx; omega)
          (by rw [hfp]; unfold ulookup_and_idx; omega)
          (by unfold ulookup_and_idx; omega)]
    exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx ulookup_and_idx; omega)
      (by rw [hspan]; unfold ulookup_and_idx; omega)
  have hg_y : ∀ i, i < wM →
      g (yBase + j * wM + i)
        = encodeReg yBase (numWin * wM) y (yBase + j * wM + i) := by
    intro i hi
    rw [hF _ (hy_out i hi) (by rw [hyb, hfp]; omega) (by rw [hyb]; omega)]
    refine expMulInputOf_y cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx; rw [hyb]; omega) ?_
    rw [hyb, hspan]; omega
  -- KEY CHANGE: the exponent digit is read DIRECTLY from the (E) conjunct at
  -- the EXTERNAL base, NOT from the frame conjunct + expMulInputOf_e.
  have hg_e : ∀ i, i < wE →
      g (eBase + k * wE + i)
        = encodeReg eBase (numExpWin * wE) e (eBase + k * wE + i) := by
    intro i hi
    have h := hE (k * wE + i) (by omega)
    rwa [show eBase + (k * wE + i) = eBase + k * wE + i by ring] at h
  -- g1 = copy mul-window: address[0,wM) receives the mul-window digit
  set g1 := Gate.applyNat (copyWindowAt wM yBase j 0) g with hg1def
  have hg1_frame : ∀ p, (∀ i, i < wM → p ≠ ulookup_address_idx i) → g1 p = g p := by
    intro p hp
    rw [hg1def]
    exact copyWindowAt_frame wM yBase j 0 g p
      (fun i hi => by rw [Nat.zero_add]; exact hp i hi)
  have hg1_addr_lo : ∀ i, i < wM →
      g1 (ulookup_address_idx i) = (WindowedArith.window wM y j).testBit i := by
    intro i hi
    have h := copyWindowAt_copies wM yBase j 0 g hctrlM
      (fun i' hi' => by rw [Nat.zero_add]; exact hg_addr_clean i' (by omega)) i hi
    rw [Nat.zero_add] at h
    rw [hg1def, h, hg_y i hi, encodeReg_window_bit yBase wM numWin y j i hi hj]
  have hg1_addr_hi : ∀ i, i < wE → g1 (ulookup_address_idx (wM + i)) = false := by
    intro i hi
    rw [hg1_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hg_addr_clean (wM + i) (by omega)
  have hg1_ctrl : g1 ulookup_ctrl_idx = true := by
    rw [hg1_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact hg_ctrl
  have hg1_and : ∀ i, i < wE + wM → g1 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg1_frame _ (fun i' hi' => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hg_and_clean i hi
  have hg1_e : ∀ i, i < wE →
      g1 (eBase + k * wE + i) = g (eBase + k * wE + i) :=
    fun i hi => hg1_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)
  -- g2 = copy exp-window: address[wM,wM+wE) receives the exp-window digit
  set g2 := Gate.applyNat (copyWindowAt wE eBase k wM) g1 with hg2def
  have hg2_frame : ∀ p, (∀ i, i < wE → p ≠ ulookup_address_idx (wM + i)) →
      g2 p = g1 p := by
    intro p hp
    rw [hg2def]
    exact copyWindowAt_frame wE eBase k wM g1 p hp
  have hg2_addr_hi : ∀ i, i < wE →
      g2 (ulookup_address_idx (wM + i)) = (WindowedArith.window wE e k).testBit i := by
    intro i hi
    rw [hg2def,
        copyWindowAt_copies wE eBase k wM g1 hctrlE (fun i' hi' => hg1_addr_hi i' hi') i hi,
        hg1_e i hi, hg_e i hi, encodeReg_window_bit eBase wE numExpWin e k i hi hk]
  have hg2_addr_lo : ∀ i, i < wM →
      g2 (ulookup_address_idx i) = (WindowedArith.window wM y j).testBit i := by
    intro i hi
    rw [hg2_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hg1_addr_lo i hi
  -- the widened address holds the CONCATENATED value
  set v := WindowedArith.window wM y j + 2 ^ wM * WindowedArith.window wE e k with hvdef
  have hg2_addr : ∀ i, i < wE + wM → g2 (ulookup_address_idx i) = v.testBit i := by
    intro i hi
    rw [hvdef, concat_testBit wM (WindowedArith.window wM y j)
          (WindowedArith.window wE e k) i (WindowedArith.window_lt wM y j)]
    by_cases hilo : i < wM
    · rw [if_pos hilo]; exact hg2_addr_lo i hilo
    · rw [if_neg hilo]
      have h := hg2_addr_hi (i - wM) (by omega)
      rw [show wM + (i - wM) = i by omega] at h
      exact h
  have hg2_ctrl : g2 ulookup_ctrl_idx = true := by
    rw [hg2_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact hg1_ctrl
  have hg2_and : ∀ i, i < wE + wM → g2 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg2_frame _ (fun i' hi' => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hg1_and i hi
  -- address never a Cuccaro wire (address < q_start)
  have haddr_lt_qs : ∀ i, i < wE + wM → ulookup_address_idx i < q_start := by
    intro i hi; unfold ulookup_address_idx; rw [hqs]; omega
  -- addend clean (from D, framed past both copies)
  have haddend_frame : ∀ l, l < bits →
      g2 (cuccaroAdder.addendIdx q_start l) = false := by
    intro l hl
    have hval : cuccaroAdder.addendIdx q_start l = q_start + 2 * l + 2 := rfl
    rw [hval,
        hg2_frame _ (fun i hi => by have := haddr_lt_qs (wM + i) (by omega); omega),
        hg1_frame _ (fun i hi => by have := haddr_lt_qs i (by omega); omega),
        ← hval]
    exact hD l hl
  -- accumulator / cin / flag framed past both copies
  have hacc_ne : ∀ i, i < bits → ∀ i', i' < wE + wM →
      q_start + 2 * i + 1 ≠ ulookup_address_idx i' := by
    intro i hi i' hi'; have := haddr_lt_qs i' hi'; unfold ulookup_address_idx at this ⊢; omega
  have hg2_acc : ∀ i, i < bits → g2 (q_start + 2 * i + 1) = s.testBit i := by
    intro i hi
    rw [hg2_frame _ (fun i' hi' => by have := hacc_ne i hi (wM + i') (by omega); omega),
        hg1_frame _ (fun i' hi' => hacc_ne i hi i' (by omega))]
    exact hV i hi
  have hg2_cin : g2 q_start = false := by
    rw [hg2_frame _ (fun i' hi' => by have := haddr_lt_qs (wM + i') (by omega); omega),
        hg1_frame _ (fun i' hi' => by have := haddr_lt_qs i' (by omega); omega)]
    exact hC
  have hg2_flag : g2 flagPos = false := by
    rw [hg2_frame _ (fun i' hi' => by unfold ulookup_address_idx; rw [hfp]; omega),
        hg1_frame _ (fun i' hi' => by unfold ulookup_address_idx; rw [hfp]; omega)]
    exact hG
  -- value / position bounds for the middle transport
  have hvlt : v < 2 ^ (wE + wM) :=
    concat_lt wE wM _ _ (WindowedArith.window_lt wM y j) (WindowedArith.window_lt wE e k)
  have hw2 : 0 < wE + wM := by omega
  have hq2 : 2 * (wE + wM) < q_start := by rw [hqs]; omega
  have hflag_hi : q_start + 2 * bits + 1 ≤ flagPos := by rw [hqs, hfp]; omega
  -- MIDDLE: the measured mod-N step = the unitary modNLookupAddStep on g2
  have hmid := measModNLookupAddStep_applyNat_eq (wE + wM) bits N T q_start flagPos v s g2
    hw2 hvlt hq2 hN_pos hN2 hs (hTred v) hflag_hi
    hg2_ctrl hg2_addr hg2_and haddend_frame hg2_acc hg2_cin hg2_flag
  -- the unitary loaded advance on g2
  have hadv := modNLookupAddStep_loaded (wE + wM) bits N T q_start flagPos v s g2
    hw2 hvlt hq2 hN_pos hN2 hs (hTred v) hflag_hi
    hg2_ctrl hg2_addr hg2_and haddend_frame hg2_acc hg2_cin hg2_flag
  obtain ⟨hadv_acc, hadv_addend, hadv_cin, hadv_flag, hadv_frame⟩ := hadv
  -- g3 = the middle result (measured = unitary on g2)
  set g3 := EGate.applyNat (measModNLookupAddStep (wE + wM) bits N T q_start flagPos) g2
    with hg3def
  have hg3_acc : ∀ i, i < bits → g3 (q_start + 2 * i + 1) = ((s + T v) % N).testBit i := by
    intro i hi; rw [hmid]; exact hadv_acc i hi
  have hg3_addend : ∀ l, l < bits → g3 (cuccaroAdder.addendIdx q_start l) = false := by
    intro l hl; rw [hmid]; exact hadv_addend l hl
  have hg3_cin : g3 q_start = false := by rw [hmid]; exact hadv_cin
  have hg3_flag : g3 flagPos = false := by rw [hmid]; exact hadv_flag
  have hg3_frame : ∀ p, p ≠ flagPos → (∀ l, l < bits → p ≠ cuccaroAdder.addendIdx q_start l) →
      p < q_start ∨ q_start + 2 * bits + 1 ≤ p → g3 p = g2 p := by
    intro p hpf hpa hout; rw [hmid]; exact hadv_frame p hpf hpa hout
  -- assemble applyNat of the whole 5-fold measured step: g5 = uncopyMul (uncopyExp g3)
  have happly : EGate.applyNat
        (measExpWindowModNStepOf wE wM bits N T q_start yBase eBase flagPos k j) g
      = Gate.applyNat (copyWindowAt wM yBase j 0)
          (Gate.applyNat (copyWindowAt wE eBase k wM) g3) := by
    simp only [measExpWindowModNStepOf, EGate.applyNat]
    rfl
  rw [happly]
  set g4 := Gate.applyNat (copyWindowAt wE eBase k wM) g3 with hg4def
  set g5 := Gate.applyNat (copyWindowAt wM yBase j 0) g4 with hg5def
  have hg4_frame : ∀ p, (∀ i, i < wE → p ≠ ulookup_address_idx (wM + i)) → g4 p = g3 p :=
    fun p hp => copyWindowAt_frame wE eBase k wM g3 p hp
  have hg4_addr_hi : ∀ i, i < wE →
      g4 (ulookup_address_idx (wM + i)) = false := by
    intro i hi
    have haddI : ∀ l, cuccaroAdder.addendIdx q_start l = q_start + 2 * l + 2 := fun l => rfl
    have hsrc : g3 (eBase + k * wE + i) = (WindowedArith.window wE e k).testBit i := by
      rw [hg3_frame _ (by rw [hfp]; omega)
            (fun l hl => by rw [haddI l, hqs]; omega)
            (Or.inr (by rw [hqs]; omega))]
      rw [hg2_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega),
          hg1_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
      rw [hg_e i hi, encodeReg_window_bit eBase wE numExpWin e k i hi hk]
    have haddr3 : g3 (ulookup_address_idx (wM + i)) = (WindowedArith.window wE e k).testBit i := by
      rw [hg3_frame _ (by unfold ulookup_address_idx; rw [hfp]; omega)
            (fun l hl => by rw [haddI l, hqs]; unfold ulookup_address_idx; omega)
            (Or.inl (by unfold ulookup_address_idx; rw [hqs]; omega))]
      exact hg2_addr_hi i hi
    rw [hg4def,
        copyWindowAt_at_addr wE eBase k wM g3 hctrlE i hi]
    rw [haddr3, hsrc, Bool.xor_self]
  have hg4_addr_lo : ∀ i, i < wM → g4 (ulookup_address_idx i) = g3 (ulookup_address_idx i) :=
    fun i hi => hg4_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)
  have hg4_acc : ∀ i, i < bits → g4 (q_start + 2 * i + 1) = ((s + T v) % N).testBit i := by
    intro i hi
    rw [hg4_frame _ (fun i' hi' => by unfold ulookup_address_idx; rw [hqs]; omega)]
    exact hg3_acc i hi
  have hg4_addend : ∀ l, l < bits → g4 (cuccaroAdder.addendIdx q_start l) = false := by
    intro l hl
    have haddI : cuccaroAdder.addendIdx q_start l = q_start + 2 * l + 2 := rfl
    rw [hg4_frame _ (fun i' hi' => by rw [haddI]; unfold ulookup_address_idx; rw [hqs]; omega)]
    exact hg3_addend l hl
  have hg4_cin : g4 q_start = false := by
    rw [hg4_frame _ (fun i' hi' => by unfold ulookup_address_idx; rw [hqs]; omega)]
    exact hg3_cin
  have hg4_flag : g4 flagPos = false := by
    rw [hg4_frame _ (fun i' hi' => by unfold ulookup_address_idx; rw [hfp]; omega)]
    exact hg3_flag
  -- g4 preserves the exponent register (address wires are the only ones touched)
  have hg4_e : ∀ i, i < numExpWin * wE → g4 (eBase + i) = g3 (eBase + i) :=
    fun i hi => hg4_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)
  have hg4_offaddr : ∀ p, (∀ i, i < wE + wM → p ≠ ulookup_address_idx i) → g4 p = g3 p :=
    fun p hp => hg4_frame _ (fun i hi => hp (wM + i) (by omega))
  -- g5 = uncopy mul
  have hg5_frame : ∀ p, (∀ i, i < wM → p ≠ ulookup_address_idx i) → g5 p = g4 p := by
    intro p hp
    rw [hg5def]
    exact copyWindowAt_frame wM yBase j 0 g4 p
      (fun i hi => by rw [Nat.zero_add]; exact hp i hi)
  have hg5_addr_lo : ∀ i, i < wM → g5 (ulookup_address_idx i) = false := by
    intro i hi
    have hsrcM : g4 (yBase + j * wM + i) = (WindowedArith.window wM y j).testBit i := by
      rw [hg4_frame _ (fun i' hi' => by rw [hyb]; unfold ulookup_address_idx; omega)]
      rw [hg3_frame _ (by rw [hyb, hfp]; omega)
            (fun l hl => by have haddI : cuccaroAdder.addendIdx q_start l = q_start + 2 * l + 2 := rfl
                            rw [hyb, haddI, hqs]; omega)
            (Or.inr (by rw [hyb, hqs]; omega))]
      rw [hg2_frame _ (fun i' hi' => by rw [hyb]; unfold ulookup_address_idx; omega),
          hg1_frame _ (fun i' hi' => by rw [hyb]; unfold ulookup_address_idx; omega)]
      rw [hg_y i hi, encodeReg_window_bit yBase wM numWin y j i hi hj]
    have haddr4 : g4 (ulookup_address_idx i) = (WindowedArith.window wM y j).testBit i := by
      rw [hg4_addr_lo i hi]
      rw [hg3_frame _ (by unfold ulookup_address_idx; rw [hfp]; omega)
            (fun l hl => by have haddI : cuccaroAdder.addendIdx q_start l = q_start + 2 * l + 2 := rfl
                            rw [haddI, hqs]; unfold ulookup_address_idx; omega)
            (Or.inl (by unfold ulookup_address_idx; rw [hqs]; omega))]
      exact hg2_addr_lo i hi
    have hcopyM : ∀ i' k', i' < wM → k' < wM →
        yBase + j * wM + i' ≠ ulookup_address_idx (0 + k') :=
      copyWindowAt_ctrl_ne wM yBase j 0 (by rw [hyb]; omega)
    rw [hg5def]
    have h := copyWindowAt_at_addr wM yBase j 0 g4 hcopyM i hi
    rw [Nat.zero_add] at h
    rw [h, haddr4, hsrcM, Bool.xor_self]
  -- assemble ExpModNStepInvE at accumulator (s + T v) % N
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (F0) frame off the block, off the flag, off/below the exponent register
    intro p hpb hpf hpe
    by_cases hpaddr : ∃ i, i < wE + wM ∧ p = ulookup_address_idx i
    · obtain ⟨i, hi, rfl⟩ := hpaddr
      by_cases hilo : i < wM
      · rw [hg5_addr_lo i hilo]
        exact (expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
          (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
          (by rw [hspan]; unfold ulookup_address_idx; omega)).symm
      · rw [show i = wM + (i - wM) by omega]
        rw [hg5_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
        rw [hg4_addr_hi (i - wM) (by omega)]
        exact (expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
          (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
          (by rw [hspan]; unfold ulookup_address_idx; omega)).symm
    · push Not at hpaddr
      have hp_not_lo : ∀ i, i < wM → p ≠ ulookup_address_idx i :=
        fun i hi => hpaddr i (by omega)
      have hp_not_hi : ∀ i, i < wE → p ≠ ulookup_address_idx (wM + i) :=
        fun i hi => hpaddr (wM + i) (by omega)
      have hp_not_addend : ∀ l, l < bits → p ≠ cuccaroAdder.addendIdx q_start l := by
        intro l hl heq
        apply hpb
        have haddI : cuccaroAdder.addendIdx q_start l = q_start + 2 * l + 2 := rfl
        rw [haddI] at heq
        unfold inBlock; omega
      have hp_out : p < q_start ∨ q_start + 2 * bits + 1 ≤ p := by
        unfold inBlock at hpb; omega
      rw [hg5_frame p hp_not_lo, hg4_offaddr p (fun i hi => by
            by_cases hh : i < wM
            · exact hp_not_lo i hh
            · rw [show i = wM + (i - wM) by omega]; exact hp_not_hi (i - wM) (by omega)),
          hg3_frame p hpf hp_not_addend hp_out,
          hg2_frame p (fun i hi => hp_not_hi i hi),
          hg1_frame p hp_not_lo]
      exact hF p hpb hpf hpe
  · -- (E) exponent register preserved (framed past all three copies + the middle step)
    intro i hi
    have he_not_addr : ∀ i', i' < wE + wM → eBase + i ≠ ulookup_address_idx i' := by
      intro i' hi'; have := haddr_lt_qs i' hi'; unfold ulookup_address_idx at this ⊢
      rw [hqs] at this; omega
    have he_off_block : ¬ inBlock q_start (2 * bits + 1) (eBase + i) := by
      rw [hqs]; unfold inBlock; omega
    have he_ne_flag : eBase + i ≠ flagPos := by rw [hfp]; omega
    have he_out : eBase + i < q_start ∨ q_start + 2 * bits + 1 ≤ eBase + i := by
      rw [hqs]; omega
    rw [hg5_frame _ (fun i' hi' => he_not_addr i' (by omega)),
        hg4_offaddr _ (fun i' hi' => he_not_addr i' hi'),
        hg3_frame _ he_ne_flag
          (fun l hl => by have haddI : cuccaroAdder.addendIdx q_start l = q_start + 2 * l + 2 := rfl
                          rw [haddI]; unfold inBlock at he_off_block; rw [hqs] at he_off_block ⊢; omega)
          he_out,
        hg2_frame _ (fun i' hi' => he_not_addr (wM + i') (by omega)),
        hg1_frame _ (fun i' hi' => he_not_addr i' (by omega))]
    exact hE i hi
  · -- (D) addend clean
    intro l hl
    have haddI : cuccaroAdder.addendIdx q_start l = q_start + 2 * l + 2 := rfl
    rw [hg5_frame _ (fun i' hi' => by
      rw [haddI]; unfold ulookup_address_idx; have := hqs; omega)]
    exact hg4_addend l hl
  · -- (C) carry-in clean
    rw [hg5_frame _ (fun i' hi' => by unfold ulookup_address_idx; have := hqs; omega)]
    exact hg4_cin
  · -- (G) flag clean
    rw [hg5_frame _ (fun i' hi' => by unfold ulookup_address_idx; have := hfp; have := hqs; omega)]
    exact hg4_flag
  · -- (V) accumulator holds the new mod-N partial sum
    intro i hi
    rw [hg5_frame _ (fun i' hi' => by unfold ulookup_address_idx; have := hqs; omega)]
    exact hg4_acc i hi

/-============================================================================
  PART 3 -- The PARAMETRIC single MEASURED mod-`p` PASS value law.
  (Copied VERBATIM from the proven spike.)
============================================================================-/

/-- **PARAMETRIC pass-level value law** (external eBase).  From ANY
    `ExpModNStepInvE` state with running sum `acc0 < p`, the MEASURED mod-`p` pass
    over the first `n <= numWin` mul-windows re-establishes `ExpModNStepInvE` with
    running sum `modPRowFold p Tfam mSel acc0 n`. -/
theorem measWindowedExpModPPass_value_E
    (wE wM p bits numWin numExpWin eBase y e k acc0 : Nat)
    (Tfam : Nat → Nat → Nat) (hwM : 0 < wM) (hp_pos : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hTred : ∀ j addr, Tfam j addr < p)
    (hk : k < numExpWin) (hacc0 : acc0 < p)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase)
    (g : Nat → Bool)
    (hg : ExpModNStepInvE wE wM bits numWin numExpWin eBase y e acc0 g) :
    ∀ n, n ≤ numWin →
      ExpModNStepInvE wE wM bits numWin numExpWin eBase y e
        (modPRowFold p Tfam
          (fun l => WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
          acc0 n)
        (EGate.applyNat
          (measWindowedExpModPPass wE wM p Tfam bits (1 + 2 * (wE + wM))
            (1 + 2 * (wE + wM) + (2 * bits + 1))
            eBase
            (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE)
            k n) g) := by
  intro n
  induction n with
  | zero =>
    intro _
    show ExpModNStepInvE wE wM bits numWin numExpWin eBase y e acc0
      (EGate.applyNat (measWindowedExpModPPass wE wM p Tfam bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        eBase
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE)
        k 0) g)
    simp only [measWindowedExpModPPass, List.range_zero, List.foldl_nil, EGate.applyNat,
      Gate.applyNat_I]
    exact hg
  | succ n ih =>
    intro hn
    have hn' : n ≤ numWin := by omega
    have hsplit : measWindowedExpModPPass wE wM p Tfam bits (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + (2 * bits + 1))
          eBase
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k (n + 1)
        = EGate.seq (measWindowedExpModPPass wE wM p Tfam bits (1 + 2 * (wE + wM))
            (1 + 2 * (wE + wM) + (2 * bits + 1))
            eBase
            (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k n)
            (measExpWindowModPStepOf wE wM p (Tfam n) bits (1 + 2 * (wE + wM))
              (1 + 2 * (wE + wM) + (2 * bits + 1))
              eBase
              (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k n) := by
      unfold measWindowedExpModPPass
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit]
    simp only [EGate.applyNat]
    have hinv := ih hn'
    have hlt : modPRowFold p Tfam
        (fun l => WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
        acc0 n < p :=
      modPRowFold_lt p Tfam _ acc0 hp_pos hacc0 n
    have hstep := measExpWindowModNStepOf_advances_E wE wM bits p numWin numExpWin eBase
      y e k n
      (modPRowFold p Tfam
        (fun l => WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
        acc0 n)
      (Tfam n) hwM hp_pos hp2 (hTred n) hk (by omega) hlt hEB _ hinv
    show ExpModNStepInvE wE wM bits numWin numExpWin eBase y e _ _
    rw [show modPRowFold p Tfam
          (fun l => WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
          acc0 (n + 1)
        = (modPRowFold p Tfam
            (fun l => WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
            acc0 n
            + Tfam n (WindowedArith.window wM y n + 2 ^ wM * WindowedArith.window wE e k)) % p
        from rfl]
    show ExpModNStepInvE wE wM bits numWin numExpWin eBase y e _
      (EGate.applyNat
        (measExpWindowModNStepOf wE wM bits p (Tfam n) (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + (2 * bits + 1))
          eBase
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k n) _)
    exact hstep

/-============================================================================
  PART 4 -- Invariant init at the EXTERNAL base + the per-window MOD-P STEP alias.

  Law (1): `expModNStepInv_init_E`.  The clean loaded input with the exponent
  register at `eBase` satisfies `ExpModNStepInvE` at running sum 0.  The (E)
  conjunct is DIRECTLY `encodeReg`'s definition (rfl); the (F0) conjunct restates
  the F conjunct of `expModNStepInv_init` weakened by the extra `p < eBase` guard.
============================================================================-/

/-- **Invariant initialization** (external `eBase`).  The input agreeing with
    `expMulInputOf` on loop3's local footprint AND holding `encodeReg eBase ... e`
    on the external exponent register (i.e. the state built by placing the shared
    `Q_dlog`/exponent register at `eBase`) satisfies `ExpModNStepInvE` with running
    sum `0`.  Here we use the canonical clean input `expMulInputOf ... e` as the
    local content and require the (E) content be its own `encodeReg` at `eBase`. -/
theorem expModNStepInv_init_E (wE wM bits numWin numExpWin eBase y e : Nat)
    (g : Nat → Bool)
    (hFin : ∀ p, ¬ inBlock (1 + 2 * (wE + wM)) (2 * bits + 1) p →
      p ≠ 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE →
      p < eBase →
      g p = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e p)
    (hE : ∀ i, i < numExpWin * wE →
      g (eBase + i) = encodeReg eBase (numExpWin * wE) e (eBase + i))
    (hD : ∀ l, l < bits → g (cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l) = false)
    (hC : g (1 + 2 * (wE + wM)) = false)
    (hG : g (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) = false)
    (hV : ∀ i, i < bits → g (1 + 2 * (wE + wM) + 2 * i + 1) = (0 : Nat).testBit i) :
    ExpModNStepInvE wE wM bits numWin numExpWin eBase y e 0 g :=
  ⟨hFin, hE, hD, hC, hG, hV⟩

/-- **Per measured mod-`p` STEP value law** (external `eBase`).  The `N := p`
    instance of `measExpWindowModNStepOf_advances_E` (`measExpWindowModPStepOf` =
    `measExpWindowModNStepOf` at `N := p`).  On any `ExpModNStepInvE` state with
    running sum `s < p`, the runtime-selected measured mod-`p` step reading the exp
    window at the EXTERNAL base advances the accumulator to `(s + T mSel) % p`. -/
theorem measExpWindowModPStepOf_value_E
    (wE wM p bits numWin numExpWin eBase y e k j s : Nat) (T : Nat → Nat)
    (hwM : 0 < wM) (hp_pos : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hTred : ∀ addr, T addr < p)
    (hk : k < numExpWin) (hj : j < numWin) (hs : s < p)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase)
    (g : Nat → Bool)
    (hg : ExpModNStepInvE wE wM bits numWin numExpWin eBase y e s g) :
    ExpModNStepInvE wE wM bits numWin numExpWin eBase y e
      ((s + T (WindowedArith.window wM y j
                + 2 ^ wM * WindowedArith.window wE e k)) % p)
      (EGate.applyNat
        (measExpWindowModPStepOf wE wM p T bits (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + (2 * bits + 1))
          eBase
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE)
          k j) g) :=
  measExpWindowModNStepOf_advances_E wE wM bits p numWin numExpWin eBase y e k j s T
    hwM hp_pos hp2 hTred hk hj hs hEB g hg

/-============================================================================
  PART 5 -- The eBase-threaded ROUND gate + its forward leg, postSwap, and value.

  `measExpWindowModPInPlaceOfE` is `measExpWindowModPInPlaceOf` with the exponent
  register base EXTERNALIZED (the two mod-`p` passes read `eBase` instead of the
  block-internal `1+2(wE+wM)+(2bits+1)+numWin*wM`).  The offset-free ARITHMETIC
  (`modPRowFold_eq_mul`, `modP_unit_clear`, `modPRowFold_inverse_clear`) is REUSED
  VERBATIM (it never mentions the exponent-register base).
============================================================================-/

/-- **The eBase-threaded per-exp-window MEASURED mod-`p` in-place ROUND.**  Forward
    mod-`p` multiply pass (table `Tfwd`) ; accY swap ; inverse mod-`p` pass (table
    `Tinv`) -- with the exponent register read at the EXTERNAL base `eBase`.  Pure
    `EGate`; identical in shape to `measExpWindowModPInPlaceOf`, only `eBase` is a
    free parameter (rather than the block-internal base). -/
def measExpWindowModPInPlaceOfE (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (bits numWin numExpWin eBase k : Nat) : EGate :=
  EGate.seq
    (EGate.seq
      (measWindowedExpModPPass wE wM p Tfwd bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        eBase
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)
      (EGate.base (accYSwap cuccaroAdder (wE + wM) bits)))
    (measWindowedExpModPPass wE wM p Tinv bits (1 + 2 * (wE + wM))
      (1 + 2 * (wE + wM) + (2 * bits + 1))
      eBase
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)

/-- **Round `applyNat` DECOMPOSITION** (structural, `rfl`, external `eBase`). -/
theorem measExpWindowModPInPlaceOfE_applyNat_decomp
    (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (bits numWin numExpWin eBase k : Nat) (g : Nat → Bool) :
    EGate.applyNat (measExpWindowModPInPlaceOfE wE wM p Tfwd Tinv bits numWin numExpWin eBase k) g
      = EGate.applyNat
          (measWindowedExpModPPass wE wM p Tinv bits (1 + 2 * (wE + wM))
            (1 + 2 * (wE + wM) + (2 * bits + 1))
            eBase
            (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)
          (Gate.applyNat (accYSwap cuccaroAdder (wE + wM) bits)
            (EGate.applyNat
              (measWindowedExpModPPass wE wM p Tfwd bits (1 + 2 * (wE + wM))
                (1 + 2 * (wE + wM) + (2 * bits + 1))
                eBase
                (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)
              g)) :=
  rfl

/-- **ROUND FORWARD-LEG VALUE** (external `eBase`).  From any `ExpModNStepInvE`
    state at partial sum `0`, the round's FORWARD mod-`p` pass (table `Tfwd` the
    `M`-multiply partial-product family) lands the accumulator at `(M * y) % p`.
    Combines the eBase pass value law with the offset-free multiply identity
    `modPRowFold_eq_mul` (REUSED verbatim). -/
theorem measExpWindowModPInPlaceOfE_forward_value
    (wE wM p bits numWin numExpWin eBase y e k M : Nat) (Tfwd : Nat → Nat → Nat)
    (hwM : 0 < wM) (hp_pos : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hTred : ∀ j addr, Tfwd j addr < p)
    (hk : k < numExpWin) (hy : y < (2 ^ wM) ^ numWin)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase)
    (hrow : ∀ l, l < numWin →
      Tfwd l (WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
        = (M * (2 ^ wM) ^ l * WindowedArith.window wM y l) % p)
    (g : Nat → Bool)
    (hg : ExpModNStepInvE wE wM bits numWin numExpWin eBase y e 0 g) :
    ExpModNStepInvE wE wM bits numWin numExpWin eBase y e ((M * y) % p)
      (EGate.applyNat
        (measWindowedExpModPPass wE wM p Tfwd bits (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + (2 * bits + 1))
          eBase
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE)
          k numWin) g) := by
  have hpass := measWindowedExpModPPass_value_E wE wM p bits numWin numExpWin eBase y e k 0
    Tfwd hwM hp_pos hp2 hTred hk hp_pos hEB g hg numWin (le_refl numWin)
  rwa [modPRowFold_eq_mul p wE wM numWin y e k M Tfwd hp_pos hy hrow] at hpass

/-- **postSwap for `ExpModNStepInvE`** (external `eBase`).  The accY swap exchanges
    the accumulator with the y-register, framing everything else -- including the
    external exponent register (whose wires are neither accumulator nor y-register
    wires, so the swap frames them, and (E) does NOT mention `y`, so it re-reads
    unchanged).  It maps `ExpModNStepInvE ... y e V g` to
    `ExpModNStepInvE ... V e y (swapped)`.  This is SIMPLER than the plain postSwap
    on two counts: (E) is `y`-independent (no re-derivation), and the (F0) frame
    only ranges BELOW `eBase` (where the swap's y-register sits). -/
theorem postSwap_expModNStepInvE
    (wE wM bits numWin numExpWin eBase y e V : Nat)
    (hbits : numWin * wM = bits)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase)
    (g : Nat → Bool)
    (hg : ExpModNStepInvE wE wM bits numWin numExpWin eBase y e V g) :
    ExpModNStepInvE wE wM bits numWin numExpWin eBase V e y
      (Gate.applyNat (accYSwap cuccaroAdder (wE + wM) bits) g) := by
  set A := cuccaroAdder with hA
  obtain ⟨hF, hE, hD, hC, hG, hVc⟩ := hg
  obtain ⟨hEB_hi, hEB_lo⟩ := hEB
  set q_start := 1 + 2 * (wE + wM) with hqs
  -- swap positions
  have hinj : ∀ i j, i < bits → j < bits →
      A.augendIdx (1 + 2 * (wE + wM)) i = A.augendIdx (1 + 2 * (wE + wM)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wE + wM)) i j h
  have hspan : A.span bits = 2 * bits + 1 := rfl
  have haugeq : ∀ i, A.augendIdx (1 + 2 * (wE + wM)) i = 1 + 2 * (wE + wM) + 2 * i + 1 :=
    fun i => rfl
  set yBaseSwap := 1 + 2 * (wE + wM) + A.span bits with hyb
  have hybeq : yBaseSwap = 1 + 2 * (wE + wM) + (2 * bits + 1) := by rw [hyb, hspan]
  obtain ⟨hsw_acc, hsw_y, hsw_fr⟩ := accYSwap_apply A (wE + wM) bits g hinj
  set s := Gate.applyNat (accYSwap A (wE + wM) bits) g with hsdef
  set flagPos := 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE with hfp
  -- position q_start + span + i, for i < bits, is off-block, off-flag, below eBase
  have hy_off_block : ∀ i, i < bits →
      ¬ inBlock q_start (2 * bits + 1) (yBaseSwap + i) := by
    intro i hi; rw [hqs, hyb, hspan]; unfold inBlock; omega
  have hy_off_flag : ∀ i, i < bits → yBaseSwap + i ≠ flagPos := by
    intro i hi; rw [hyb, hspan, hfp]
    have : numWin * wM = bits := hbits
    omega
  have hy_lt_eBase : ∀ i, i < bits → yBaseSwap + i < eBase := by
    intro i hi; rw [hyb, hspan]
    have : numWin * wM = bits := hbits; omega
  -- g at the y-register wire = y.testBit i (below eBase, so (F0) applies)
  have hg_y : ∀ i, i < bits → g (yBaseSwap + i) = y.testBit i := by
    intro i hi
    rw [hF _ (hy_off_block i hi)
          (by have := hy_off_flag i hi; rw [hfp] at this ⊢; exact this)
          (hy_lt_eBase i hi)]
    rw [expMulInputOf_y cuccaroAdder wE wM bits numWin numExpWin y e _
          (by unfold ulookup_ctrl_idx; rw [hyb, hspan]; omega)
          (by rw [hyb, hspan]; have := hbits; omega)]
    rw [hybeq]
    exact encodeReg_at (1 + 2 * (wE + wM) + cuccaroAdder.span bits) (numWin * wM) y i
      (by have := hbits; omega)
  have hg_acc : ∀ i, i < bits → g (A.augendIdx (1 + 2 * (wE + wM)) i) = V.testBit i := by
    intro i hi; rw [haugeq i]; exact hVc i hi
  -- Now assemble the swapped ExpModNStepInvE at (y-reg = V, acc-running = y)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (F0) frame off-block, off-flag, below eBase: s p = expMulInputOf ... V e p
    intro p hpb hpf hpe
    by_cases hpy : ∃ i, i < bits ∧ p = yBaseSwap + i
    · -- p is a y-register wire: after swap it holds the old accumulator (V.testBit)
      obtain ⟨i, hi, rfl⟩ := hpy
      rw [hsw_y i hi, hg_acc i hi]
      rw [expMulInputOf_y cuccaroAdder wE wM bits numWin numExpWin V e _
            (by unfold ulookup_ctrl_idx; rw [hyb, hspan]; omega)
            (by rw [hyb, hspan]; have := hbits; omega),
          hybeq]
      exact (encodeReg_at (1 + 2 * (wE + wM) + cuccaroAdder.span bits) (numWin * wM) V i
        (by have := hbits; omega)).symm
    · -- p is not a y-register wire; off-block so not an accumulator wire; below eBase
      push Not at hpy
      have hpa : ∀ i, i < bits → p ≠ A.augendIdx (1 + 2 * (wE + wM)) i := by
        intro i hi heq
        apply hpb
        rw [heq, haugeq i]; unfold inBlock; omega
      have hpysw : ∀ i, i < bits → p ≠ yBaseSwap + i := fun i hi => hpy i hi
      rw [hsw_fr p (fun i hi => ⟨hpa i hi, hpysw i hi⟩)]
      rw [hF p hpb hpf hpe]
      -- reduce expMulInputOf y = expMulInputOf V pointwise off the y-register
      by_cases hpc : p = ulookup_ctrl_idx
      · rw [hpc, expMulInputOf_ctrl, expMulInputOf_ctrl]
      · unfold inBlock at hpb; push Not at hpb
        by_cases hplow : p < 1 + 2 * (wE + wM) + A.span bits
        · rw [expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e p hpc
                (by rw [hspan]; omega),
              expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin V e p hpc
                (by rw [hspan]; omega)]
        · -- p >= yBase; since p is not a y-register wire, p >= yBase + numWin*wM,
          -- i.e. p is in the exponent slot of expMulInputOf; both sides read `e`.
          have hphigh : 1 + 2 * (wE + wM) + A.span bits + numWin * wM ≤ p := by
            by_contra hcon
            push Not at hcon
            have hpge : 1 + 2 * (wE + wM) + A.span bits ≤ p := by omega
            exact hpysw (p - (1 + 2 * (wE + wM) + A.span bits))
              (by have := hbits; omega)
              (by rw [hyb]; omega)
          rw [expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin y e p hphigh,
              expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin V e p hphigh]
  · -- (E) exponent register preserved: eBase wires are framed by the swap
    intro i hi
    have he_ne_aug : ∀ i', i' < bits → eBase + i ≠ A.augendIdx (1 + 2 * (wE + wM)) i' := by
      intro i' hi'; rw [haugeq i']; omega
    have he_ne_y : ∀ i', i' < bits → eBase + i ≠ yBaseSwap + i' := by
      intro i' hi'; rw [hyb, hspan]; have := hbits; omega
    rw [hsw_fr _ (fun i' hi' => ⟨he_ne_aug i' hi', he_ne_y i' hi'⟩)]
    exact hE i hi
  · -- (D) addend clean: swap frames the addend wires
    intro l hl
    have haddI : A.addendIdx (1 + 2 * (wE + wM)) l = 1 + 2 * (wE + wM) + 2 * l + 2 := rfl
    rw [hsw_fr _ (fun i hi => ⟨by rw [haddI, haugeq i]; omega,
        by rw [haddI, hspan]; omega⟩)]
    exact hD l hl
  · -- (C) carry-in clean: q_start framed
    rw [hsw_fr _ (fun i hi => ⟨by rw [haugeq i]; omega,
        by rw [hspan]; omega⟩)]
    exact hC
  · -- (G) flag clean: flagPos framed
    rw [hsw_fr _ (fun i hi => ⟨by rw [haugeq i]; have := hbits; omega,
        by rw [hspan]; have := hbits; omega⟩)]
    exact hG
  · -- (V) accumulator = y (running sum): swapped acc = old y-register = y.testBit
    intro i hi
    rw [← haugeq i, hsw_acc i hi, hg_y i hi]

/-- **THE FULL eBase-threaded per-exp-window mod-`p` in-place ROUND VALUE**
    (`hrun` DISCHARGED, external `eBase`).  From any `ExpModNStepInvE` state at
    accumulator 0 (y-register holds `y < p`), the whole round
    `measExpWindowModPInPlaceOfE` leaves the y-register holding `(M * y) % p` and
    the accumulator scratch CLEARED to 0 -- with the exponent register at the
    EXTERNAL base preserved throughout.  The inverse-clear ARITHMETIC
    (`modPRowFold_inverse_clear`) is REUSED verbatim (offset-free). -/
theorem measExpWindowModPInPlaceOfE_value
    (wE wM p bits numWin numExpWin eBase y e k M Minv : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hp_pos : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hTredF : ∀ j addr, Tfwd j addr < p) (hTredI : ∀ j addr, Tinv j addr < p)
    (hk : k < numExpWin) (hy : y < p) (hylt : y < (2 ^ wM) ^ numWin)
    (hMlt : (M * y) % p < (2 ^ wM) ^ numWin)
    (hMinv : Minv ≤ p) (hunit : Minv * M % p = 1)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase)
    (hrowF : ∀ l, l < numWin →
      Tfwd l (WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
        = (M * (2 ^ wM) ^ l * WindowedArith.window wM y l) % p)
    (hrowI : ∀ l, l < numWin →
      Tinv l (WindowedArith.window wM ((M * y) % p) l + 2 ^ wM * WindowedArith.window wE e k)
        = ((p - Minv) * (2 ^ wM) ^ l * WindowedArith.window wM ((M * y) % p) l) % p)
    (g : Nat → Bool)
    (hg : ExpModNStepInvE wE wM bits numWin numExpWin eBase y e 0 g) :
    ExpModNStepInvE wE wM bits numWin numExpWin eBase ((M * y) % p) e 0
      (EGate.applyNat
        (measExpWindowModPInPlaceOfE wE wM p Tfwd Tinv bits numWin numExpWin eBase k) g) := by
  rw [measExpWindowModPInPlaceOfE_applyNat_decomp]
  -- (1) FORWARD leg: accumulator lands (M*y)%p, y-register still y
  have hfwd := measExpWindowModPInPlaceOfE_forward_value wE wM p bits numWin numExpWin
    eBase y e k M Tfwd hwM hp_pos hp2 hTredF hk hylt hEB hrowF g hg
  -- (2) SWAP: y-register <- (M*y)%p, accumulator (running sum) <- y
  have hswap := postSwap_expModNStepInvE wE wM bits numWin numExpWin eBase y e ((M * y) % p)
    hbits hEB _ hfwd
  -- (3) INVERSE leg from the post-swap state at acc0 = y: lands running sum = fold,
  --     which clears to 0.  The pass value law uses the state's FIRST arg = (M*y)%p.
  have hinvpass := measWindowedExpModPPass_value_E wE wM p bits numWin numExpWin eBase
    ((M * y) % p) e k y Tinv hwM hp_pos hp2 hTredI hk hy hEB _ hswap numWin (le_refl numWin)
  -- the fold clears to 0 (REUSED offset-free arithmetic)
  have hclear := modPRowFold_inverse_clear p wE wM numWin y e k Minv M Tinv
    hMinv hunit hy hMlt hrowI
  rw [hclear] at hinvpass
  exact hinvpass

/-============================================================================
  PART 6 -- The eBase-threaded outer EXPONENTIATION FOLD + THE HEADLINE.
============================================================================-/

/-- **THE eBase-threaded OUTER EXPONENTIATION FOLD** (the loop3 headline object,
    external `eBase`).  The `nE`-fold chain of per-exp-window MEASURED mod-`p`
    in-place rounds `measExpWindowModPInPlaceOfE`, reading the exponent register at
    the EXTERNAL base `eBase`.  ONE FIXED `EGate` -- the exponent enters ONLY
    through the shared external register. -/
def measWindowedExpModPE (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (bits numWin numExpWin eBase nE : Nat) : EGate :=
  (List.range nE).foldl
    (fun gate k => EGate.seq gate
      (measExpWindowModPInPlaceOfE wE wM p (Tfwd k) (Tinv k) bits numWin numExpWin eBase k))
    (EGate.base Gate.I)

/-- **The eBase-threaded chain fold** (running product threaded IN PLACE, `hrun`
    DISCHARGED).  After the first `n <= numExpWin` per-exp-window mod-`p` rounds
    reading the EXTERNAL register, the state is `ExpModNStepInvE` with the
    y-register holding `(Prod_{k in range n} mSel p g_p wE e k) * y mod p` and the
    accumulator cleared.  Per-round hypotheses discharged across the fold exactly
    as in the sibling `measWindowedExpModP_fold` -- only the exponent-register base
    is external, carried via `EBaseOK` at every round. -/
theorem measWindowedExpModP_fold_E
    (wE wM p bits numWin numExpWin eBase g_p g_pinv y e : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hy : y < p)
    (hwin : ∀ z, z < p → z < (2 ^ wM) ^ numWin)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase)
    (hTredF : ∀ k j addr, Tfwd k j addr < p) (hTredI : ∀ k j addr, Tinv k j addr < p)
    (hrowF : ∀ k, k < numExpWin → ∀ yv, yv < p → ∀ l, l < numWin →
      Tfwd k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE e k)
        = (mSel p g_p wE e k * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % p)
    (hrowI : ∀ k, k < numExpWin → ∀ yv, yv < p → ∀ l, l < numWin →
      Tinv k l (WindowedArith.window wM ((mSel p g_p wE e k * yv) % p) l
                + 2 ^ wM * WindowedArith.window wE e k)
        = ((p - mSel p g_pinv wE e k) * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel p g_p wE e k * yv) % p) l) % p)
    (g : Nat → Bool)
    (hgi : ExpModNStepInvE wE wM bits numWin numExpWin eBase y e 0 g) :
    ∀ n, n ≤ numExpWin →
      ExpModNStepInvE wE wM bits numWin numExpWin eBase
        ((∏ k ∈ Finset.range n, mSel p g_p wE e k) * y % p) e 0
        (EGate.applyNat (measWindowedExpModPE wE wM p Tfwd Tinv bits numWin numExpWin eBase n) g) := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [Finset.prod_range_zero, Nat.one_mul, Nat.mod_eq_of_lt hy]
    show ExpModNStepInvE wE wM bits numWin numExpWin eBase y e 0
      (EGate.applyNat (EGate.base Gate.I) g)
    simp only [EGate.applyNat, Gate.applyNat_I]
    exact hgi
  | succ n ih =>
    intro hn
    have hn' : n ≤ numExpWin := by omega
    have hnlt : n < numExpWin := by omega
    have hsplit : measWindowedExpModPE wE wM p Tfwd Tinv bits numWin numExpWin eBase (n + 1)
        = EGate.seq (measWindowedExpModPE wE wM p Tfwd Tinv bits numWin numExpWin eBase n)
            (measExpWindowModPInPlaceOfE wE wM p (Tfwd n) (Tinv n) bits numWin numExpWin eBase n) := by
      unfold measWindowedExpModPE
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit]
    simp only [EGate.applyNat]
    have ihn := ih hn'
    set yn := (∏ k ∈ Finset.range n, mSel p g_p wE e k) * y % p with hyn
    have hyn_lt : yn < p := Nat.mod_lt _ (by omega)
    set M := mSel p g_p wE e n with hM
    set Minv := mSel p g_pinv wE e n with hMinv
    have hMinv_lt : Minv < p := by rw [hMinv]; unfold mSel; exact Nat.mod_lt _ (by omega)
    have hgcomm : g_pinv * g_p % p = 1 := by rw [Nat.mul_comm]; exact hg
    have hunit : Minv * M % p = 1 := by
      rw [hMinv, hM]; unfold mSel
      rw [← Nat.mul_mod, ← mul_pow, Nat.pow_mod, hgcomm, one_pow,
          Nat.one_mod_eq_one.mpr (by omega)]
    set g' := EGate.applyNat (measWindowedExpModPE wE wM p Tfwd Tinv bits numWin numExpWin eBase n) g
      with hg'def
    have hround := measExpWindowModPInPlaceOfE_value wE wM p bits numWin numExpWin eBase
      yn e n M Minv (Tfwd n) (Tinv n)
      hwM hbits (by omega) hp2 (hTredF n) (hTredI n) hnlt hyn_lt
      (hwin yn hyn_lt) (hwin ((M * yn) % p) (Nat.mod_lt _ (by omega)))
      (le_of_lt hMinv_lt) hunit hEB
      (hrowF n hnlt yn hyn_lt)
      (hrowI n hnlt yn hyn_lt)
      g' ihn
    have hval : (M * yn) % p
        = (∏ k ∈ Finset.range (n + 1), mSel p g_p wE e k) * y % p := by
      rw [hM, hyn, Finset.prod_range_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          show mSel p g_p wE e n
              * ((∏ k ∈ Finset.range n, mSel p g_p wE e k) * y)
            = (∏ k ∈ Finset.range n, mSel p g_p wE e k)
              * mSel p g_p wE e n * y from by ring]
    rw [← hval]
    exact hround

/-- **THE HEADLINE loop3 VALUE LAW reading an EXTERNAL exponent register:
    `y <- g_p^e * y mod p`, EXACT mod `p`.**  For ANY exponent `e < (2^wE)^numExpWin`
    held in the EXTERNAL register at base `eBase` (satisfying `EBaseOK`) and ANY
    y-register value `y < p`, the FIXED measured gate `measWindowedExpModPE` maps
    the `ExpModNStepInvE` state at accumulator 0 to the state with the y-register
    holding EXACTLY `g_p^e * y mod p` and the accumulator cleared -- with the
    EXTERNAL exponent register at `eBase` PRESERVED.  This is loop3 reading the
    exponent from a SHARED external register (e.g. `Q_dlog`). -/
theorem measWindowedExpModP_value_E
    (wE wM p bits numWin numExpWin eBase g_p g_pinv y e : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hy : y < p) (he : e < (2 ^ wE) ^ numExpWin)
    (hwin : ∀ z, z < p → z < (2 ^ wM) ^ numWin)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase)
    (hTredF : ∀ k j addr, Tfwd k j addr < p) (hTredI : ∀ k j addr, Tinv k j addr < p)
    (hrowF : ∀ k, k < numExpWin → ∀ yv, yv < p → ∀ l, l < numWin →
      Tfwd k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE e k)
        = (mSel p g_p wE e k * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % p)
    (hrowI : ∀ k, k < numExpWin → ∀ yv, yv < p → ∀ l, l < numWin →
      Tinv k l (WindowedArith.window wM ((mSel p g_p wE e k * yv) % p) l
                + 2 ^ wM * WindowedArith.window wE e k)
        = ((p - mSel p g_pinv wE e k) * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel p g_p wE e k * yv) % p) l) % p)
    (g : Nat → Bool)
    (hgi : ExpModNStepInvE wE wM bits numWin numExpWin eBase y e 0 g) :
    ExpModNStepInvE wE wM bits numWin numExpWin eBase (g_p ^ e * y % p) e 0
      (EGate.applyNat
        (measWindowedExpModPE wE wM p Tfwd Tinv bits numWin numExpWin eBase numExpWin) g) := by
  have h := measWindowedExpModP_fold_E wE wM p bits numWin numExpWin eBase g_p g_pinv y e
    Tfwd Tinv hwM hbits hp1 hp2 hg hy hwin hEB hTredF hTredI hrowF hrowI g hgi
    numExpWin le_rfl
  have hcol := expProdFold_collapse p g_p wE e numExpWin hp1 he
  rw [expProdFold_eq_prod p g_p wE e hp1 numExpWin] at hcol
  have hrw : (∏ k ∈ Finset.range numExpWin, mSel p g_p wE e k) * y % p
      = g_p ^ e * y % p := by
    conv_lhs => rw [Nat.mul_mod, hcol, ← Nat.mul_mod]
  rwa [hrw] at h

/-============================================================================
  PART 7 -- THE loop3 headline at `wE = wM = w3`, `y = 1`: the EXTERNAL-register
  `rowLoop3QuantumModP_value_E`, plus the PLACEMENT payoff and a witness.

  `rowLoop3QuantumModPE` is `measWindowedExpModPE` at `wE = wM = w3` with the
  address-reading tables `wTfwd`/`wTinv`, reading the exponent from the EXTERNAL
  base `eBase`.  At `y = 1`, the y-register lands `g_p^S mod p` reading `S` from
  the external register.
============================================================================-/

/-- **THE loop3 quantum mod-`p` object with an EXTERNAL exponent register.**  The
    FIXED measured in-place gate over `numExpWin` exponent windows at Gidney's
    `2*w3` lookup width (`wE = wM = w3`), reading the exponent register at the
    ARBITRARY EXTERNAL base `eBase`.  Exponent-parameter-FREE: the exponent is
    register content (at `eBase`), not a `def` parameter. -/
def rowLoop3QuantumModPE (w3 p g_p g_pinv bits numWin numExpWin eBase : Nat) : EGate :=
  measWindowedExpModPE w3 w3 p (wTfwd p g_p w3 w3) (wTinv p g_pinv w3 w3)
    bits numWin numExpWin eBase numExpWin

/-- **HEADLINE (VALUE, g_p^S mod p, EXTERNAL exponent register, ONE object).**  For
    a prime `p` (`1 < p`, `2*p <= 2^bits`), a base `g_p` with inverse `g_pinv`, a
    lossless-windowing layout (`numWin*w3 = bits`), and ANY exponent
    `S < (2^w3)^numExpWin` HELD IN THE EXTERNAL register at base `eBase` (satisfying
    `EBaseOK`), the FIXED measured gate `rowLoop3QuantumModPE` maps the clean
    `ExpModNStepInvE` state with y-register `1` to the state with

        y  <-  g_p^S  mod p    (the EXACT per-prime residue, NOT mod 2^bits)

    accumulator CLEARED and the EXTERNAL exponent register at `eBase` PRESERVED.
    The gate is INDEPENDENT of `S`; the exponent enters ONLY through the external
    register content.  This is loop3 reading its exponent from a SHARED external
    register (e.g. the paper's `Q_dlog`). -/
theorem rowLoop3QuantumModP_value_E
    (w3 p g_p g_pinv bits numWin numExpWin eBase S : Nat)
    (hw3 : 0 < w3) (hbits : numWin * w3 = bits) (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ numExpWin)
    (hwin : ∀ z, z < p → z < (2 ^ w3) ^ numWin)
    (hEB : EBaseOK w3 w3 bits numWin numExpWin eBase)
    (g : Nat → Bool)
    (hgi : ExpModNStepInvE w3 w3 bits numWin numExpWin eBase 1 S 0 g) :
    ExpModNStepInvE w3 w3 bits numWin numExpWin eBase (g_p ^ S % p) S 0
      (EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits numWin numExpWin eBase) g) := by
  have hval := measWindowedExpModP_value_E w3 w3 p bits numWin numExpWin eBase g_p g_pinv 1 S
    (wTfwd p g_p w3 w3) (wTinv p g_pinv w3 w3)
    hw3 hbits hp1 hp2 hg (by omega) hS hwin hEB
    (wTfwd_lt p g_p w3 w3 (by omega)) (wTinv_lt p g_pinv w3 w3 (by omega))
    (wTfwd_row p g_p w3 w3 numExpWin numWin S)
    (wTinv_row p g_p g_pinv w3 w3 numExpWin numWin S)
    g hgi
  -- y = 1 collapses `g_p^S * 1 % p` to `g_p^S % p`.
  rwa [Nat.mul_one] at hval

/-- **THE PLACEMENT PAYOFF: loop3 reads a SHARED external exponent register.**  For
    ANY external base `eBase` satisfying `EBaseOK` (i.e. any register disjoint from
    loop3's footprint -- in particular the shared `Q_dlog` low-bits base), the FIXED
    loop3 gate `rowLoop3QuantumModPE` computes `g_p^S mod p` reading `S` from that
    external register.  This DEMONSTRATES that `eBase` is a FREE external parameter:
    a reused-layout `Q_dlog` base (e.g. `dlogBase = 1280`) satisfying `EBaseOK`
    instantiates this directly, so loop3 can read the SHARED `Q_dlog` in place.

    (This is `rowLoop3QuantumModP_value_E` restated to emphasize `eBase` is free:
    the same conclusion holds for EVERY `eBase` with `EBaseOK`, so no specific
    layout is baked in.) -/
theorem rowLoop3_reads_external_exponent
    (w3 p g_p g_pinv bits numWin numExpWin eBase S : Nat)
    (hw3 : 0 < w3) (hbits : numWin * w3 = bits) (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ numExpWin)
    (hwin : ∀ z, z < p → z < (2 ^ w3) ^ numWin)
    (hEB : EBaseOK w3 w3 bits numWin numExpWin eBase)
    (g : Nat → Bool)
    (hgi : ExpModNStepInvE w3 w3 bits numWin numExpWin eBase 1 S 0 g) :
    ExpModNStepInvE w3 w3 bits numWin numExpWin eBase (g_p ^ S % p) S 0
      (EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits numWin numExpWin eBase) g) :=
  rowLoop3QuantumModP_value_E w3 p g_p g_pinv bits numWin numExpWin eBase S
    hw3 hbits hp1 hp2 hg hS hwin hEB g hgi

/-============================================================================
  PART 8 -- NON-VACUITY WITNESS (external eBase, decide the residue = g_p^S mod p).

  A CONCRETE instance at `p = 5`, `g_p = 2` (a primitive root mod 5), `g_pinv = 3`,
  `w3 = 1`, `bits = 4`, `numWin = 4`, `numExpWin = 2`, and an EXTERNAL exponent base
  `eBase = 30` (well above the internal flag position
  `1 + 2*(1+1) + (2*4+1) + 4*1 + 2*1 = 1+4+9+4+2 = 20`, and `2*(1+1) = 4 <= 30`,
  so `EBaseOK` holds by `decide`).  We build the clean `ExpModNStepInvE` input by
  hand at this external base and decide the resulting y-value.
============================================================================-/

/-- The concrete input state at the external base `eBase = 30`.  BELOW `eBase`, use
    the canonical clean loaded content `expMulInputOf ... 1 S` (which is already
    `false` above its own internal registers, so no gap arises); AT `eBase = 30`,
    place the exponent register (holding `S`) via an explicit `encodeReg`.  Since
    `expMulInputOf ... 1 S` reads its own exponent slot at the INTERNAL base
    `[18, 20)`, the (E) content at `eBase = 30` is a genuine RELOCATION -- loop3
    will read the exponent from the EXTERNAL slot `[30, 32)`, not `[18, 20)`. -/
private def witnessInputE (S : Nat) : Nat → Bool := fun p =>
  if 30 ≤ p ∧ p < 30 + 2 * 1 then encodeReg 30 (2 * 1) S p
  else expMulInputOf cuccaroAdder 1 1 4 4 2 1 S p

/-- `EBaseOK` holds for the witness layout at `eBase = 30`. -/
private theorem witness_EBaseOK : EBaseOK 1 1 4 4 2 30 := by
  unfold EBaseOK; refine ⟨by norm_num, by norm_num⟩

/-- The witness input satisfies `ExpModNStepInvE` at accumulator 0 for `S < 4`. -/
private theorem witnessInputE_inv (S : Nat) (hS : S < 4) :
    ExpModNStepInvE 1 1 4 4 2 30 1 S 0 (witnessInputE S) := by
  have hspan : cuccaroAdder.span 4 = 2 * 4 + 1 := rfl
  refine expModNStepInv_init_E 1 1 4 4 2 30 1 S (witnessInputE S) ?_ ?_ ?_ ?_ ?_ ?_
  · -- (F0) below eBase (< 30): the eBase slot [30,32) is off-footprint (>= 30),
    -- so p < eBase = 30 lands in the else branch = expMulInputOf.
    intro p hpb hpf hpe
    unfold witnessInputE
    rw [if_neg (by omega)]
  · -- (E) exponent register at eBase: encodeReg by construction
    intro i hi
    unfold witnessInputE
    rw [if_pos (by omega)]
  · -- (D) addend clean
    intro l hl
    have haddI : cuccaroAdder.addendIdx (1 + 2 * (1 + 1)) l = 1 + 2 * (1 + 1) + 2 * l + 2 := rfl
    unfold witnessInputE
    rw [haddI, if_neg (by omega)]
    exact expMulInputOf_low cuccaroAdder 1 1 4 4 2 1 S _
      (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)
  · -- (C) carry-in clean
    unfold witnessInputE
    rw [if_neg (by omega)]
    exact expMulInputOf_low cuccaroAdder 1 1 4 4 2 1 S _
      (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)
  · -- (G) flag clean: flagPos = 20; else branch = expMulInputOf, which is false there
    unfold witnessInputE
    rw [if_neg (by omega)]
    show expMulInputOf cuccaroAdder 1 1 4 4 2 1 S 20 = false
    unfold expMulInputOf encodeReg
    rw [if_neg (by unfold ulookup_ctrl_idx; omega), if_neg (by rw [hspan]; omega),
        if_neg (by rw [hspan]; omega)]
  · -- (V) accumulator 0
    intro i hi
    rw [Nat.zero_testBit]
    unfold witnessInputE
    rw [if_neg (by omega)]
    exact expMulInputOf_low cuccaroAdder 1 1 4 4 2 1 S _
      (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)

/-- **NON-VACUITY (external eBase, residue = g_p^S mod p decided).**  At the
    EXTERNAL exponent base `eBase = 30`, the FIXED gate
    `rowLoop3QuantumModPE 1 5 2 3 4 4 2 30`, on the clean input with y-register `1`
    and exponent `S = 3` in the external register, lands the `ExpModNStepInvE` state
    with y-value `g_p^3 mod 5 = 2^3 mod 5 = 3` -- read off the object's OWN
    `EGate.applyNat`, reading the exponent from the EXTERNAL register.  The residue
    equals `2^3 % 5` (decided). -/
theorem rowLoop3QuantumModP_value_E_witness :
    ExpModNStepInvE 1 1 4 4 2 30 (2 ^ 3 % 5) 3 0
        (EGate.applyNat (rowLoop3QuantumModPE 1 5 2 3 4 4 2 30) (witnessInputE 3))
    ∧ (2 ^ 3 % 5 : Nat) = 3 := by
  refine ⟨?_, by decide⟩
  have h := rowLoop3QuantumModP_value_E 1 5 2 3 4 4 2 30 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (fun z hz => by omega) witness_EBaseOK
    (witnessInputE 3) (witnessInputE_inv 3 (by norm_num))
  -- h : ... (2^3 % 5) ... ; the state's y-value is 2^3 % 5
  exact h

/-! ## Verification gate -- headline + witness axiom-clean {propext,
    Classical.choice, Quot.sound}.  Enforced (build-failing) via #verify_clean. -/

#verify_clean measExpWindowModNStepOf_advances_E
#verify_clean measWindowedExpModPPass_value_E
#verify_clean expModNStepInv_init_E
#verify_clean measExpWindowModPStepOf_value_E
#verify_clean measExpWindowModPInPlaceOfE_forward_value
#verify_clean postSwap_expModNStepInvE
#verify_clean measExpWindowModPInPlaceOfE_value
#verify_clean measWindowedExpModP_fold_E
#verify_clean measWindowedExpModP_value_E
#verify_clean rowLoop3QuantumModP_value_E
#verify_clean rowLoop3_reads_external_exponent
#verify_clean rowLoop3QuantumModP_value_E_witness

end FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
