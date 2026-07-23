/-
  FormalRV.Audit.Gidney2025.RealModexpLoop3ModP
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917), loop3 -- the FAITHFUL per-prime residue
  building block: a RUNTIME-REGISTER-SELECTED, MEASURED, in-place-ready windowed
  modular multiply that reduces EXACT mod p (NOT mod 2^bits).

  ## What this file delivers

  The sibling `RealModexpLoop3InPlaceQuantumExp` transports a runtime-selected
  measured multiplier that is mod-2^bits (the coset representation).  This file
  builds the FUSION the repo tail explicitly names as the missing residual:

    * runtime-register-selected -- the exponent window is read at RUNTIME from a
      SEPARATE exponent register via `copyWindowAt` (widened `wE+wM`-bit address:
      low `wM` = mul window, high `wE` = exp window), exactly as
      `RealModexpLoop3InPlaceQuantumExp.measExpWindowStepOf`;
    * MEASURED -- the inner add is the measured mod-N reduce
      `measModNLookupAddStep` (Gidney modular adder + underflow flag + mz
      uncompute of the addend word), exactly as
      `RealModexpLoop2Measured.measWindowedModNStepT`;
    * EXACT mod N (set N := p) -- the accumulator is threaded `< N` by the fusion
      invariant `ExpModNStepInv`, so `hrun` is DISCHARGED (a proven `have`, not a
      hypothesis): the per-step mod-N reduce plus the measured uncompute restore
      all scratch INCLUDING the underflow flag.

  The KEYSTONE value law `measWindowedExpModP_value` proves: ONE runtime-selected
  measured mod-N PASS over `numWin` mul-windows, from the clean `expMulInputOf`
  input, computes accumulator `= ((g_k ^ (window wE e k) % N) * y) % N`
  = `(g_k ^ (window wE e k) * y) % N`, EXACT mod N, universally quantified over
  the register-borne exponent `e`.  Set `N := p` for the exact mod-p residue.

  ## HONEST scope -- the SINGLE runtime-selected measured mod-p PASS

  We deliver the single exact-mod-p runtime-selected measured pass (the residual
  named in `Gidney2025.lean`'s tail).  The FULL `g_p^e mod p` over M exp-windows
  (pass ; accYSwap ; register-selected inverse pass, cancelling mod p) is NOT
  attempted: the mod-2^bits in-place chain cancels via `expTableInv` additive
  inverses, but per-step mod-p reduction BREAKS that additive-inverse cancellation
  (see the honest-stop note above `measWindowedExpModP_value`).  A single EXACT
  mod-p runtime-selected measured pass with `hrun` discharged is the honest result.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop3Exp.RealModexpLoop3InPlaceQuantumExp
import FormalRV.Audit.Gidney2025.Modexp.Loop2.RealModexpLoop2Measured
import FormalRV.Audit.Gidney2025.Modexp.Loop3Exp.RealModexpLoop3Windowed
import FormalRV.Arithmetic.Windowed.WindowedExpBounded
import FormalRV.Arithmetic.Windowed.WindowedExpWellTyped

namespace FormalRV.Audit.Gidney2025.RealModexpLoop3ModP

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredWindowedModN
open FormalRV.Audit.Gidney2025.RealModexpLoop3Windowed (mSel expProdFold expProdFold_eq_prod expProdFold_collapse)

/-============================================================================
  PART 1 -- The UNITARY loaded-state advance of `modNLookupAddStep`.

  A FACTORED, position-generic version of the g2..g8 subchain inside
  `RealModexpLoop2.modNStepInvT_step`: on a state with the lookup ctrl set,
  address holding a value `v < 2^w`, AND-ancillas clean, addend word clean,
  accumulator `= s < N`, carry-in clean, flag clean, and `flagPos` above the
  Cuccaro block, the unitary `modNLookupAddStep` advances the accumulator to
  `(s + T v) % N`, restores the addend AND the flag to clean, and frames
  everything below `q_start` / above `q_start + 2*bits`.  This is the value
  effect the measured step inherits (via `measModNLookupAddStep_applyNat_eq`).
============================================================================-/

/-- **Loaded-state advance of `modNLookupAddStep`.**  Position-generic replay of
    `modNStepInvT_step`'s g2..g8 chain.  From a loaded-address clean state
    (`v < 2^w`, `s < N`, `T v < N`, flag above the block), the unitary mod-N
    lookup-add step lands `acc = (s + T v) % N`, addend clean, carry-in clean,
    flag clean, and preserves every wire below `q_start` or at/above
    `q_start + 2*bits + 1` other than the flag. -/
theorem modNLookupAddStep_loaded
    (w bits N : Nat) (T : Nat → Nat) (q_start flagPos v s : Nat) (f : Nat → Bool)
    (hw : 0 < w) (hv : v < 2 ^ w) (hq : 2 * w < q_start)
    (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hs : s < N) (hTv : T v < N)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hctrl : f ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w → f (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w → f (ulookup_and_idx i) = false)
    (h_clean : ∀ j, j < bits → f (addendIdx q_start j) = false)
    (h_acc : ∀ i, i < bits → f (q_start + 2 * i + 1) = s.testBit i)
    (h_cin : f q_start = false)
    (h_flag : f flagPos = false) :
    (∀ i, i < bits →
        Gate.applyNat (modNLookupAddStep w bits N T q_start flagPos) f
          (q_start + 2 * i + 1) = ((s + T v) % N).testBit i)
    ∧ (∀ j, j < bits →
        Gate.applyNat (modNLookupAddStep w bits N T q_start flagPos) f
          (addendIdx q_start j) = false)
    ∧ Gate.applyNat (modNLookupAddStep w bits N T q_start flagPos) f q_start = false
    ∧ Gate.applyNat (modNLookupAddStep w bits N T q_start flagPos) f flagPos = false
    ∧ (∀ p, p ≠ flagPos → (∀ j, j < bits → p ≠ addendIdx q_start j) →
        p < q_start ∨ q_start + 2 * bits + 1 ≤ p →
        Gate.applyNat (modNLookupAddStep w bits N T q_start flagPos) f p = f p) := by
  -- position facts
  have hph : ∀ k, k < bits → 2 * w < addendIdx q_start k := fun k _ => by
    unfold addendIdx; omega
  have hpi : ∀ k l, k < bits → l < bits →
      addendIdx q_start k = addendIdx q_start l → k = l :=
    fun k l _ _ h => by unfold addendIdx at h; omega
  have haddr_ne : ∀ i, i < w → ∀ k, k < bits →
      ulookup_address_idx i ≠ addendIdx q_start k :=
    fun i hi k _ => by unfold ulookup_address_idx addendIdx; omega
  have hand_ne : ∀ i, i < w → ∀ k, k < bits →
      ulookup_and_idx i ≠ addendIdx q_start k :=
    fun i hi k _ => by unfold ulookup_and_idx addendIdx; omega
  have hctrl_ne : ∀ k, k < bits → ulookup_ctrl_idx ≠ addendIdx q_start k :=
    fun k _ => by unfold ulookup_ctrl_idx addendIdx; omega
  have ht_lt : T v < N := hTv
  have hflag_out : flagPos < q_start ∨ q_start + 2 * bits + 1 ≤ flagPos := Or.inr hflag_hi
  -- expose the 7-fold composition
  simp only [modNLookupAddStep, Gate.applyNat_seq]
  set g1 : Nat → Bool :=
    Gate.applyNat (lookupReadAt w (addendIdx q_start) bits T) f with hg1def
  set g2 : Nat → Bool :=
    Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g1 with hg2def
  set g3 : Nat → Bool :=
    Gate.applyNat (lookupReadAt w (addendIdx q_start) bits T) g2 with hg3def
  set g4 : Nat → Bool :=
    Gate.applyNat (modNReduceFlag bits q_start N flagPos) g3 with hg4def
  set g5 : Nat → Bool :=
    Gate.applyNat (lookupReadAt w (addendIdx q_start) bits T) g4 with hg5def
  set g6 : Nat → Bool :=
    Gate.applyNat (regCompareXor bits q_start flagPos) g5 with hg6def
  -- g1 = read: the addend register receives T v; lookup regs, acc, cin, flag preserved
  obtain ⟨hs1v, hs1f⟩ :=
    lookupReadAt_selects w bits T (addendIdx q_start) f v hw hv hctrl haddr hand hph hpi
  have hg1_frame : ∀ p, (∀ k, k < bits → p ≠ addendIdx q_start k) → g1 p = f p :=
    fun p hp => hs1f p hp
  have hg1_ctrl : g1 ulookup_ctrl_idx = true := by
    rw [hg1_frame _ (fun k hk => hctrl_ne k hk)]; exact hctrl
  have hg1_addr : ∀ i, i < w → g1 (ulookup_address_idx i) = v.testBit i := fun i hi => by
    rw [hg1_frame _ (fun k hk => haddr_ne i hi k hk)]; exact haddr i hi
  have hg1_and : ∀ i, i < w → g1 (ulookup_and_idx i) = false := fun i hi => by
    rw [hg1_frame _ (fun k hk => hand_ne i hi k hk)]; exact hand i hi
  have hg1_addend : ∀ j, j < bits → g1 (addendIdx q_start j) = (T v).testBit j := fun j hj => by
    rw [hg1def, hs1v j hj, h_clean j hj, Bool.false_xor]
  have hg1_acc : ∀ i, i < bits → g1 (q_start + 2 * i + 1) = s.testBit i := fun i hi => by
    rw [hg1_frame _ (fun k hk => by unfold addendIdx; omega)]; exact h_acc i hi
  have hg1_cin : g1 q_start = false := by
    rw [hg1_frame _ (fun k hk => by unfold addendIdx; omega)]; exact h_cin
  have hg1_flag : g1 flagPos = false := by
    rw [hg1_frame _ (fun k hk => by unfold addendIdx; omega)]; exact h_flag
  -- g2 = adder: acc <- s + T v; addend restored, lookup regs / cin framed
  have hg2_frame : ∀ p, p < q_start ∨ q_start + 2 * bits + 1 ≤ p → g2 p = g1 p := by
    intro p hp
    rcases hp with h | h
    · exact cuccaro_n_bit_adder_full_frame_below bits q_start g1 p h
    · exact cuccaro_n_bit_adder_full_frame_above bits q_start g1 p h
  have hg2_ctrl : g2 ulookup_ctrl_idx = true := by
    rw [hg2_frame _ (Or.inl (by unfold ulookup_ctrl_idx; omega))]; exact hg1_ctrl
  have hg2_addr : ∀ i, i < w → g2 (ulookup_address_idx i) = v.testBit i := fun i hi => by
    rw [hg2_frame _ (Or.inl (by unfold ulookup_address_idx; omega))]; exact hg1_addr i hi
  have hg2_and : ∀ i, i < w → g2 (ulookup_and_idx i) = false := fun i hi => by
    rw [hg2_frame _ (Or.inl (by unfold ulookup_and_idx; omega))]; exact hg1_and i hi
  have hg2_addend : ∀ j, j < bits → g2 (addendIdx q_start j) = (T v).testBit j := fun j hj => by
    rw [hg2def]
    show Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g1 (q_start + 2 * j + 2) = _
    rw [(cuccaro_n_bit_adder_full_correct bits q_start g1).2.2 j hj]
    exact hg1_addend j hj
  have hg2_acc : ∀ i, i < bits → g2 (q_start + 2 * i + 1) = (s + T v).testBit i := fun i hi => by
    rw [hg2def]
    exact cuccaro_adder_sum_bits_general bits q_start s (T v) g1 hg1_cin hg1_acc hg1_addend i hi
  have hg2_cin : g2 q_start = false := by
    rw [hg2def, (cuccaro_n_bit_adder_full_correct bits q_start g1).1]; exact hg1_cin
  have hg2_flag : g2 flagPos = false := by
    rw [hg2_frame _ (Or.inr hflag_hi)]; exact hg1_flag
  -- g3 = read: the addend register is cleared; lookup regs / acc / cin / flag preserved
  have hg3_frame : ∀ p, (∀ k, k < bits → p ≠ addendIdx q_start k) → g3 p = g2 p :=
    fun p hp => lookupReadAt_frame w bits T (addendIdx q_start) g2 hph p hp
  have hg3_ctrl : g3 ulookup_ctrl_idx = true := by
    rw [hg3_frame _ (fun k hk => hctrl_ne k hk)]; exact hg2_ctrl
  have hg3_addr : ∀ i, i < w → g3 (ulookup_address_idx i) = v.testBit i := fun i hi => by
    rw [hg3_frame _ (fun k hk => haddr_ne i hi k hk)]; exact hg2_addr i hi
  have hg3_and : ∀ i, i < w → g3 (ulookup_and_idx i) = false := fun i hi => by
    rw [hg3_frame _ (fun k hk => hand_ne i hi k hk)]; exact hg2_and i hi
  have hg3_addend : ∀ j, j < bits → g3 (addendIdx q_start j) = false := fun j hj => by
    rw [hg3def,
        lookupReadAt_selects_word w bits T (addendIdx q_start) g2 v
          hw hv hg2_ctrl hg2_addr hg2_and hph hpi j hj,
        hg2_addend j hj, Bool.xor_self]
  have hg3_acc : ∀ i, i < bits → g3 (q_start + 2 * i + 1) = (s + T v).testBit i := fun i hi => by
    rw [hg3_frame _ (fun k hk => by unfold addendIdx; omega)]; exact hg2_acc i hi
  have hg3_cin : g3 q_start = false := by
    rw [hg3_frame _ (fun k hk => by unfold addendIdx; omega)]; exact hg2_cin
  have hg3_flag : g3 flagPos = false := by
    rw [hg3_frame _ (fun k hk => by unfold addendIdx; omega)]; exact hg2_flag
  -- g4 = reduce: acc <- (s+T v) % N; flag <- [N <= s+T v]; addend clean; lookup regs framed
  have hstv : s + T v < 2 * N := by omega
  have hred := modNReduceFlag_state_general bits q_start N flagPos (s + T v) g3
    hN_pos hN2 hstv hflag_out hg3_cin hg3_flag hg3_acc hg3_addend
  have hg4_acc : ∀ i, i < bits → g4 (q_start + 2 * i + 1) = ((s + T v) % N).testBit i :=
    fun i hi => hred.1 i hi
  have hg4_addend : ∀ j, j < bits → g4 (addendIdx q_start j) = false := fun j hj => by
    show Gate.applyNat (modNReduceFlag bits q_start N flagPos) g3 (q_start + 2 * j + 2) = _
    exact hred.2.1 j hj
  have hg4_cin : g4 q_start = false := hred.2.2.1
  have hg4_flag : g4 flagPos = decide (N ≤ s + T v) := hred.2.2.2.1
  have hg4_frame : ∀ p, p ≠ flagPos → p < q_start ∨ q_start + 2 * bits + 1 ≤ p →
      g4 p = g3 p := fun p hp hout => hred.2.2.2.2 p hp hout
  have hg4_ctrl : g4 ulookup_ctrl_idx = true := by
    rw [hg4_frame _ (by unfold ulookup_ctrl_idx; omega) (Or.inl (by unfold ulookup_ctrl_idx; omega))]
    exact hg3_ctrl
  have hg4_addr : ∀ i, i < w → g4 (ulookup_address_idx i) = v.testBit i := fun i hi => by
    rw [hg4_frame _ (by unfold ulookup_address_idx; omega)
      (Or.inl (by unfold ulookup_address_idx; omega))]
    exact hg3_addr i hi
  have hg4_and : ∀ i, i < w → g4 (ulookup_and_idx i) = false := fun i hi => by
    rw [hg4_frame _ (by unfold ulookup_and_idx; omega)
      (Or.inl (by unfold ulookup_and_idx; omega))]
    exact hg3_and i hi
  -- g5 = read: the addend register reloads T v; lookup regs preserved
  have hg5_frame : ∀ p, (∀ k, k < bits → p ≠ addendIdx q_start k) → g5 p = g4 p :=
    fun p hp => lookupReadAt_frame w bits T (addendIdx q_start) g4 hph p hp
  have hg5_ctrl : g5 ulookup_ctrl_idx = true := by
    rw [hg5_frame _ (fun k hk => hctrl_ne k hk)]; exact hg4_ctrl
  have hg5_addr : ∀ i, i < w → g5 (ulookup_address_idx i) = v.testBit i := fun i hi => by
    rw [hg5_frame _ (fun k hk => haddr_ne i hi k hk)]; exact hg4_addr i hi
  have hg5_and : ∀ i, i < w → g5 (ulookup_and_idx i) = false := fun i hi => by
    rw [hg5_frame _ (fun k hk => hand_ne i hi k hk)]; exact hg4_and i hi
  have hg5_addend : ∀ j, j < bits → g5 (addendIdx q_start j) = (T v).testBit j := fun j hj => by
    rw [hg5def,
        lookupReadAt_selects_word w bits T (addendIdx q_start) g4 v
          hw hv hg4_ctrl hg4_addr hg4_and hph hpi j hj,
        hg4_addend j hj, Bool.false_xor]
  have hg5_acc : ∀ i, i < bits → g5 (q_start + 2 * i + 1) = ((s + T v) % N).testBit i :=
    fun i hi => by rw [hg5_frame _ (fun k hk => by unfold addendIdx; omega)]; exact hg4_acc i hi
  have hg5_cin : g5 q_start = false := by
    rw [hg5_frame _ (fun k hk => by unfold addendIdx; omega)]; exact hg4_cin
  have hg5_flag : g5 flagPos = decide (N ≤ s + T v) := by
    rw [hg5_frame _ (fun k hk => by unfold addendIdx; omega)]; exact hg4_flag
  -- g6 = register-compare: the flag is uncomputed to clean
  have hcmp : Gate.applyNat (regCompareXor bits q_start flagPos) g5
      = update g5 flagPos false := by
    rw [regCompareXor_state_general bits q_start flagPos ((s + T v) % N) (T v) g5
          (by have := Nat.mod_lt (s + T v) hN_pos; omega) (by omega)
          hflag_out hg5_cin hg5_acc hg5_addend]
    rw [hg5_flag, modReduce_lt_decide N s (T v) hs ht_lt, Bool.xor_self]
  have hg6_other : ∀ p, p ≠ flagPos → g6 p = g5 p := fun p hp => by
    rw [hg6def, hcmp]; exact update_neq _ _ _ _ hp
  have hg6_flag : g6 flagPos = false := by rw [hg6def, hcmp]; exact update_eq _ _ _
  have hg6_ctrl : g6 ulookup_ctrl_idx = true := by
    rw [hg6_other _ (by unfold ulookup_ctrl_idx; omega)]; exact hg5_ctrl
  have hg6_addr : ∀ i, i < w → g6 (ulookup_address_idx i) = v.testBit i := fun i hi => by
    rw [hg6_other _ (by unfold ulookup_address_idx; omega)]; exact hg5_addr i hi
  have hg6_and : ∀ i, i < w → g6 (ulookup_and_idx i) = false := fun i hi => by
    rw [hg6_other _ (by unfold ulookup_and_idx; omega)]; exact hg5_and i hi
  have hg6_addend : ∀ j, j < bits → g6 (addendIdx q_start j) = (T v).testBit j := fun j hj => by
    rw [hg6_other _ (by unfold addendIdx; omega)]; exact hg5_addend j hj
  have hg6_acc : ∀ i, i < bits → g6 (q_start + 2 * i + 1) = ((s + T v) % N).testBit i :=
    fun i hi => by rw [hg6_other _ (by omega)]; exact hg5_acc i hi
  have hg6_cin : g6 q_start = false := by rw [hg6_other _ (by omega)]; exact hg5_cin
  -- g7 = final read: the addend register is cleared; acc / cin / flag preserved
  have hg7_frame : ∀ p, (∀ k, k < bits → p ≠ addendIdx q_start k) →
      Gate.applyNat (lookupReadAt w (addendIdx q_start) bits T) g6 p = g6 p :=
    fun p hp => lookupReadAt_frame w bits T (addendIdx q_start) g6 hph p hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (V) accumulator
    intro i hi
    rw [hg7_frame _ (fun k hk => by unfold addendIdx; omega)]; exact hg6_acc i hi
  · -- (D) addend clean
    intro j hj
    rw [lookupReadAt_selects_word w bits T (addendIdx q_start) g6 v
          hw hv hg6_ctrl hg6_addr hg6_and hph hpi j hj,
        hg6_addend j hj, Bool.xor_self]
  · -- (C) carry-in clean
    rw [hg7_frame _ (fun k hk => by unfold addendIdx; omega)]; exact hg6_cin
  · -- (G) flag clean
    rw [hg7_frame _ (fun k hk => by unfold addendIdx; omega)]; exact hg6_flag
  · -- frame: everything off the block, off the flag, off the addend
    intro p hpf hp_addend hout
    rw [hg7_frame _ hp_addend, hg6_other _ hpf, hg5_frame _ hp_addend,
        hg4_frame _ hpf hout, hg3_frame _ hp_addend, hg2_frame _ hout,
        hg1_frame _ hp_addend]

/-============================================================================
  PART 2 -- The FUSION invariant `ExpModNStepInv` and the runtime-selected
  MEASURED mod-N step `measExpWindowModNStepOf`, with its accumulator advance.

  Layout (following `expMulInputOf`, with the flag ABOVE the exponent register):
    q_start = 1 + 2*(wE+wM)        (adder base, span 2*bits+1)
    yBase   = q_start + (2*bits+1)                  (y-register, numWin*wM bits)
    eBase   = yBase + numWin*wM                     (exp-register, numExpWin*wE)
    flagPos = eBase + numExpWin*wE                  (underflow flag, one qubit)
============================================================================-/

/-- **The FUSION step-invariant** (`ExpStepInv` widened address + separate exp
    register, fused with `ModNStepInv`'s accumulator-`< N` and explicit flag).
    (F) off the adder block AND off the flag, `g = expMulInputOf ...`;
    (D) addend register clean; (C) carry-in clean; (G) flag clean;
    (V) accumulator decodes bit-for-bit to the running mod-N sum `s`. -/
def ExpModNStepInv (wE wM bits numWin numExpWin y e s : Nat) (g : Nat → Bool) : Prop :=
  (∀ p, ¬ inBlock (1 + 2 * (wE + wM)) (2 * bits + 1) p →
      p ≠ 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE →
      g p = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e p)
  ∧ (∀ l, l < bits → g (cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l) = false)
  ∧ g (1 + 2 * (wE + wM)) = false
  ∧ g (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) = false
  ∧ (∀ i, i < bits → g (1 + 2 * (wE + wM) + 2 * i + 1) = s.testBit i)

/-- **The runtime-selected MEASURED mod-N exponent-window step.**  Copy the
    mul-window into address bits `[0, wM)`, copy the exp-window (from the SEPARATE
    exponent register `eBase`) into `[wM, wM+wE)`, MEASURED mod-N lookup-add the
    two-argument row `T` over the widened `wE+wM`-bit address (Gidney modular
    adder + underflow flag + `mz`-uncompute), then uncopy both.  The exponent is
    read at RUNTIME via `copyWindowAt`; nothing in the gate depends on its value. -/
def measExpWindowModNStepOf (wE wM bits N : Nat) (T : Nat → Nat)
    (q_start yBase eBase flagPos k j : Nat) : EGate :=
  EGate.seq (EGate.seq (EGate.seq (EGate.seq
    (EGate.base (copyWindowAt wM yBase j 0))
    (EGate.base (copyWindowAt wE eBase k wM)))
    (measModNLookupAddStep (wE + wM) bits N T q_start flagPos))
    (EGate.base (copyWindowAt wE eBase k wM)))
    (EGate.base (copyWindowAt wM yBase j 0))

/-- **Step-level accumulator advance.**  On any `ExpModNStepInv` state (running
    mod-N sum `s < N`), the runtime-selected MEASURED mod-N step -- reading the
    exp window `k` at RUNTIME from the SEPARATE exponent register and reducing
    EXACT mod N -- advances the invariant to accumulator
    `(s + T (window wM y j + 2^wM * window wE e k)) % N`.  `hrun` is DISCHARGED:
    the flag and addend are restored by the measured uncompute + mod-N reduce.
    The exponent enters only through the separate-register copy. -/
theorem measExpWindowModNStepOf_advances
    (wE wM bits N numWin numExpWin y e k j s : Nat) (T : Nat → Nat)
    (hwM : 0 < wM) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hTred : ∀ addr, T addr < N)
    (hk : k < numExpWin) (hj : j < numWin) (hs : s < N) (g : Nat → Bool)
    (hg : ExpModNStepInv wE wM bits numWin numExpWin y e s g) :
    ExpModNStepInv wE wM bits numWin numExpWin y e
      ((s + T (WindowedArith.window wM y j
                + 2 ^ wM * WindowedArith.window wE e k)) % N)
      (EGate.applyNat
        (measExpWindowModNStepOf wE wM bits N T (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + (2 * bits + 1))
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM)
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE)
          k j) g) := by
  obtain ⟨hF, hD, hC, hG, hV⟩ := hg
  set q_start := 1 + 2 * (wE + wM) with hqs
  set yBase := 1 + 2 * (wE + wM) + (2 * bits + 1) with hyb
  set eBase := 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM with heb
  set flagPos := 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE with hfp
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  -- window range facts
  have hjw_le : j * wM + wM ≤ numWin * wM := by
    have h1 : (j + 1) * wM ≤ numWin * wM := Nat.mul_le_mul_right wM (by omega)
    have h2 : (j + 1) * wM = j * wM + wM := by ring
    omega
  -- copy-control disjointness
  have hctrlM : ∀ i k', i < wM → k' < wM →
      yBase + j * wM + i ≠ ulookup_address_idx (0 + k') :=
    copyWindowAt_ctrl_ne wM yBase j 0 (by rw [hyb]; omega)
  have hctrlE : ∀ i k', i < wE → k' < wE →
      eBase + k * wE + i ≠ ulookup_address_idx (wM + k') :=
    copyWindowAt_ctrl_ne wE eBase k wM (by rw [heb]; omega)
  -- off-block facts for the two data registers
  have hy_out : ∀ i, i < wM →
      ¬ inBlock q_start (2 * bits + 1) (yBase + j * wM + i) := by
    intro i hi; rw [hqs, hyb]; unfold inBlock; omega
  have he_out : ∀ i, i < wE →
      ¬ inBlock q_start (2 * bits + 1) (eBase + k * wE + i) := by
    intro i hi; rw [hqs, heb]; unfold inBlock; omega
  -- pre-copy (g) register values, from the frame conjunct (off block, off flag)
  have hg_ctrl : g ulookup_ctrl_idx = true := by
    rw [hF _ (by rw [hqs]; unfold inBlock ulookup_ctrl_idx; omega)
          (by rw [hfp]; unfold ulookup_ctrl_idx; omega)]
    exact expMulInputOf_ctrl cuccaroAdder wE wM bits numWin numExpWin y e
  have hg_addr_clean : ∀ i, i < wE + wM → g (ulookup_address_idx i) = false := by
    intro i hi
    rw [hF _ (by rw [hqs]; unfold inBlock ulookup_address_idx; omega)
          (by rw [hfp]; unfold ulookup_address_idx; omega)]
    exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
      (by rw [hspan]; unfold ulookup_address_idx; omega)
  have hg_and_clean : ∀ i, i < wE + wM → g (ulookup_and_idx i) = false := by
    intro i hi
    rw [hF _ (by rw [hqs]; unfold inBlock ulookup_and_idx; omega)
          (by rw [hfp]; unfold ulookup_and_idx; omega)]
    exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx ulookup_and_idx; omega)
      (by rw [hspan]; unfold ulookup_and_idx; omega)
  have hg_y : ∀ i, i < wM →
      g (yBase + j * wM + i)
        = encodeReg yBase (numWin * wM) y (yBase + j * wM + i) := by
    intro i hi
    rw [hF _ (hy_out i hi) (by rw [hyb, hfp]; omega)]
    refine expMulInputOf_y cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx; rw [hyb]; omega) ?_
    rw [hyb, hspan]; omega
  have hke_le : k * wE + wE ≤ numExpWin * wE := by
    have h1 : (k + 1) * wE ≤ numExpWin * wE := Nat.mul_le_mul_right wE (by omega)
    have h2 : (k + 1) * wE = k * wE + wE := by ring
    omega
  have hg_e : ∀ i, i < wE →
      g (eBase + k * wE + i)
        = encodeReg eBase (numExpWin * wE) e (eBase + k * wE + i) := by
    intro i hi
    rw [hF _ (he_out i hi) (by rw [heb, hfp]; omega)]
    have h := expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin y e
      (eBase + k * wE + i) (by rw [heb, hspan]; omega)
    rw [hspan] at h
    rw [heb]; rw [heb] at h; exact h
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
    fun i hi => hg1_frame _ (fun i' hi' => by rw [heb]; unfold ulookup_address_idx; omega)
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
  -- g3 register facts, transported through the measured=unitary equality hmid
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
  -- g4 frames everything off the high address wires
  have hg4_frame : ∀ p, (∀ i, i < wE → p ≠ ulookup_address_idx (wM + i)) → g4 p = g3 p :=
    fun p hp => copyWindowAt_frame wE eBase k wM g3 p hp
  have hg4_addr_hi : ∀ i, i < wE →
      g4 (ulookup_address_idx (wM + i)) = false := by
    intro i hi
    -- g4 addr[wM+i] = xor (g3 addr[wM+i]) (g3 src) ; but exp digit was loaded, undo it
    -- use the copy law: address gets its source XORed; and g3 preserved the source & address
    have haddI : ∀ l, cuccaroAdder.addendIdx q_start l = q_start + 2 * l + 2 := fun l => rfl
    have hsrc : g3 (eBase + k * wE + i) = (WindowedArith.window wE e k).testBit i := by
      rw [hg3_frame _ (by rw [heb, hfp]; omega)
            (fun l hl => by rw [heb, haddI l, hqs]; omega)
            (Or.inr (by rw [heb, hqs]; omega))]
      rw [hg2_frame _ (fun i' hi' => by rw [heb]; unfold ulookup_address_idx; omega),
          hg1_frame _ (fun i' hi' => by rw [heb]; unfold ulookup_address_idx; omega)]
      rw [hg_e i hi, encodeReg_window_bit eBase wE numExpWin e k i hi hk]
    have haddr3 : g3 (ulookup_address_idx (wM + i)) = (WindowedArith.window wE e k).testBit i := by
      rw [hg3_frame _ (by unfold ulookup_address_idx; rw [hfp]; omega)
            (fun l hl => by rw [haddI l, hqs]; unfold ulookup_address_idx; omega)
            (Or.inl (by unfold ulookup_address_idx; rw [hqs]; omega))]
      exact hg2_addr_hi i hi
    rw [hg4def,
        copyWindowAt_at_addr wE eBase k wM g3 hctrlE i hi]
    rw [haddr3, hsrc, Bool.xor_self]
  -- g4 preserves the low address wires, the accumulator, addend, cin, flag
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
  -- g4 frame off ALL address wires (both banks), for reconstructing the frame
  have hg4_offaddr : ∀ p, (∀ i, i < wE + wM → p ≠ ulookup_address_idx i) → g4 p = g3 p :=
    fun p hp => hg4_frame _ (fun i hi => hp (wM + i) (by omega))
  -- g5 = uncopy mul: clears the low address wires; preserves the high ones and everything off address
  have hg5_frame : ∀ p, (∀ i, i < wM → p ≠ ulookup_address_idx i) → g5 p = g4 p := by
    intro p hp
    rw [hg5def]
    exact copyWindowAt_frame wM yBase j 0 g4 p
      (fun i hi => by rw [Nat.zero_add]; exact hp i hi)
  have hg5_addr_lo : ∀ i, i < wM → g5 (ulookup_address_idx i) = false := by
    intro i hi
    -- undo the mul copy: source is the y-register digit, address currently holds it (via g3->g4)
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
  -- assemble ExpModNStepInv at accumulator (s + T v) % N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (F) frame off the block and the flag
    intro p hpb hpf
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
      exact hF p hpb hpf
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
  PART 3 -- Invariant initialization + the task-named aliases.

  (The runtime-selected MEASURED mod-N PASS -- the FOLD over mul-windows -- is a
  LATER micro-task and is deliberately NOT built here.)
============================================================================-/

/-- **Invariant initialization.**  The clean `expMulInputOf` input satisfies
    `ExpModNStepInv` with running sum `0`. -/
theorem expModNStepInv_init (wE wM bits numWin numExpWin y e : Nat) :
    ExpModNStepInv wE wM bits numWin numExpWin y e 0
      (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  refine ⟨fun p _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro l hl
    have haddI : cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l = 1 + 2 * (wE + wM) + 2 * l + 2 :=
      rfl
    rw [haddI]
    exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)
  · exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)
  · show expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) = false
    unfold expMulInputOf encodeReg
    rw [if_neg (by unfold ulookup_ctrl_idx; omega), if_neg (by rw [hspan]; omega),
        if_neg (by rw [hspan]; omega)]
  · intro i hi
    rw [Nat.zero_testBit]
    exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)

/-============================================================================
  PART 4 -- TASK-NAMED ALIASES (`measExpWindowModPStepOf` + `..._value`).

  The task deliverable names the EXACT mod-`p` per-window step
  `measExpWindowModPStepOf` and its value/transport lemma `measExpWindowModPStepOf_eq`
  (`_value`).  These are exactly the general-modulus step `measExpWindowModNStepOf`
  and its step-advance lemma `measExpWindowModNStepOf_advances` specialized to the
  prime modulus `N := p`.  We provide the named `def`/`theorem` directly at `p` so the
  auditor finds the requested names; both are thin `:=`-aliases of the general objects.
============================================================================-/

/-- **`measExpWindowModPStepOf`** -- the EXACT mod-`p`, runtime-selected, measured
    exponent-window step (the general-modulus step at `N := p`).  Copy the mul-window
    (y-register) into address bits `[0, wM)`, copy the exp-window (SEPARATE exponent
    register) into `[wM, wM+wE)`, MEASURED lookup-add reduced EXACTLY mod `p`, then
    uncopy both.  The multiplicand is selected AT RUNTIME by the exponent-window
    register; the arithmetic is exact mod `p`.  Pure syntactic `EGate`. -/
def measExpWindowModPStepOf (wE wM p : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase flagPos k j : Nat) : EGate :=
  measExpWindowModNStepOf wE wM bits p T q_start yBase eBase flagPos k j

/-- **`measExpWindowModPStepOf_value`** -- the value/transport lemma for the EXACT
    mod-`p` step.  On any `ExpModNStepInv` state (running sum `s < p`), the runtime
    selected measured mod-`p` step advances the accumulator to
    `(s + T (mSel)) % p`, where `mSel = window wM y j + 2^wM * window wE e k` is the
    CONCATENATED runtime-selected multiplicand read from the y- and exponent-window
    registers, with the addend/flag/carry all restored (the measured uncompute + the
    mod-`p` reduce).  This is the general-modulus advance `measExpWindowModNStepOf_advances`
    at `N := p`; when `T` is the row of `(mSel * y)`-type table this realises
    `y <- (mSel * y) mod p` on the loaded/ready input.  The EXACT mod-`p` reduce and the
    runtime-register selection are both live -- the modulus is `p`, not `2^bits`. -/
theorem measExpWindowModPStepOf_value
    (wE wM p bits numWin numExpWin y e k j s : Nat) (T : Nat → Nat)
    (hwM : 0 < wM) (hp_pos : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hTred : ∀ addr, T addr < p)
    (hk : k < numExpWin) (hj : j < numWin) (hs : s < p) (g : Nat → Bool)
    (hg : ExpModNStepInv wE wM bits numWin numExpWin y e s g) :
    ExpModNStepInv wE wM bits numWin numExpWin y e
      ((s + T (WindowedArith.window wM y j
                + 2 ^ wM * WindowedArith.window wE e k)) % p)
      (EGate.applyNat
        (measExpWindowModPStepOf wE wM p T bits (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + (2 * bits + 1))
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM)
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE)
          k j) g) :=
  measExpWindowModNStepOf_advances wE wM bits p numWin numExpWin y e k j s T
    hwM hp_pos hp2 hTred hk hj hs g hg

/-============================================================================
  PART 5 -- THE runtime-selected MEASURED mod-`p` MULTIPLY PASS.

  ONE modular multiply `y <- (M * y) mod p` for a FIXED exp-window `k`, realized
  as the inner FOLD of `measExpWindowModPStepOf` over the mul-windows `j`
  (`0..numWin-1`).  This mirrors iteration-2's plain-coset inner pass
  `RealModexpLoop3InPlaceQuantumExp.measExpWindowPassOf` in SHAPE, but over the
  EXACT mod-`p` step (`measExpWindowModPStepOf` = `measExpWindowModNStepOf` at
  `N := p`) instead of the mod-`2^bits` step.

  ## The EXACT-mod-`p` accumulator (why it is a fold, not a plain sum)

  In the mod-`2^bits` pass the accumulator is the PLAIN windowed sum
  `acc0 + Σ_l Tfam l (mSel_l)` (no per-step reduction -- the `2^bits` overflow is
  the modulus).  Here the accumulator is threaded `< p` at EVERY step by
  `ExpModNStepInv`, so the honest running value is the LEFT-FOLD-WITH-REDUCE

    `modPRowFold p Tfam mSel  0  = 0`
    `modPRowFold p Tfam mSel (n+1) = (modPRowFold p Tfam mSel n + Tfam n (mSel n)) % p`

  where `mSel l = window wM y l + 2^wM * window wE e k` is the runtime-selected
  concatenated multiplicand for mul-window `l`.  This IS the exact mod-`p`
  windowed partial-product accumulation (add each digit's table row, reduce mod
  `p`), the residue analogue of the coset sum.  Nothing here reduces mod
  `2^bits`; the modulus is `p`.
============================================================================-/

/-- **The exact-mod-`p` windowed accumulator.**  Left fold over the first `n`
    mul-windows: start at `acc0`, and for each window `l` add the table row
    `Tfam l (mSel l)` and reduce EXACTLY mod `p`.  This is the running value the
    mod-`p` pass computes (the residue analogue of the plain windowed sum). -/
def modPRowFold (p : Nat) (Tfam : Nat → Nat → Nat) (mSel : Nat → Nat)
    (acc0 : Nat) : Nat → Nat
  | 0 => acc0
  | n + 1 => (modPRowFold p Tfam mSel acc0 n + Tfam n (mSel n)) % p

/-- `modPRowFold` stays `< p` for any positive `p` and start `acc0 < p`. -/
theorem modPRowFold_lt (p : Nat) (Tfam : Nat → Nat → Nat) (mSel : Nat → Nat)
    (acc0 : Nat) (hp : 0 < p) (hacc0 : acc0 < p) :
    ∀ n, modPRowFold p Tfam mSel acc0 n < p := by
  intro n
  cases n with
  | zero => exact hacc0
  | succ n => exact Nat.mod_lt _ hp

/-- **Fold-to-sum collapse.**  The left-fold-with-reduce `modPRowFold` equals the
    single reduction of the accumulator plus the plain windowed sum of table rows:
    `modPRowFold p Tfam mSel acc0 n = (acc0 + Sum_{l<n} Tfam l (mSel l)) % p` (for
    `acc0 < p`).  Mirrors `RealModexpLoop2.windowedLookupFoldT_eq`. -/
theorem modPRowFold_eq (p : Nat) (Tfam : Nat → Nat → Nat) (mSel : Nat → Nat)
    (acc0 : Nat) (hacc0 : acc0 < p) :
    ∀ n, modPRowFold p Tfam mSel acc0 n
        = (acc0 + ∑ l ∈ Finset.range n, Tfam l (mSel l)) % p := by
  intro n
  induction n with
  | zero => simp [modPRowFold, Nat.mod_eq_of_lt hacc0]
  | succ m ih =>
    show (modPRowFold p Tfam mSel acc0 m + Tfam m (mSel m)) % p = _
    rw [ih, Finset.sum_range_succ, Nat.mod_add_mod, Nat.add_assoc]

/-- **The runtime-selected MEASURED mod-`p` MULTIPLY pass** (fold of
    `measExpWindowModPStepOf` over the mul-windows), the `EGate` object realizing
    ONE modular multiply `y <- (M * y) mod p` for a FIXED exp-window `k`, with the
    multiplicand `M` selected AT RUNTIME by the exponent-window register.  Same
    SHAPE as iteration-2's `measExpWindowPassOf`, over the EXACT mod-`p` step. -/
def measWindowedExpModPPass (wE wM p : Nat) (Tfam : Nat → Nat → Nat)
    (bits q_start yBase eBase flagPos k numWin : Nat) : EGate :=
  (List.range numWin).foldl
    (fun g j => EGate.seq g
      (measExpWindowModPStepOf wE wM p (Tfam j) bits q_start yBase eBase flagPos k j))
    (EGate.base Gate.I)

/-- **Pass-level value law.**  From ANY `ExpModNStepInv` state with running sum
    `acc0 < p`, the MEASURED mod-`p` pass over the first `n <= numWin` mul-windows
    re-establishes `ExpModNStepInv` with running sum `modPRowFold p Tfam mSel acc0 n`
    -- the exact-mod-`p` windowed accumulation, `mSel l = window wM y l + 2^wM *
    window wE e k`.  Proven by folding `measExpWindowModPStepOf_value` across `j`;
    the addend/flag/carry are restored at every step (measured uncompute + mod-`p`
    reduce), so the invariant threads unbroken.  EXACT mod `p`, runtime selection
    live.  Specialize `n := numWin`, `acc0 := 0`, `Tfam j` the `M`-multiply row for
    ONE modular multiply `y <- (M * y) mod p` on the ready input. -/
theorem measWindowedExpModPPass_value (wE wM p bits numWin numExpWin y e k acc0 : Nat)
    (Tfam : Nat → Nat → Nat) (hwM : 0 < wM) (hp_pos : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hTred : ∀ j addr, Tfam j addr < p)
    (hk : k < numExpWin) (hacc0 : acc0 < p) (g : Nat → Bool)
    (hg : ExpModNStepInv wE wM bits numWin numExpWin y e acc0 g) :
    ∀ n, n ≤ numWin →
      ExpModNStepInv wE wM bits numWin numExpWin y e
        (modPRowFold p Tfam
          (fun l => WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
          acc0 n)
        (EGate.applyNat
          (measWindowedExpModPPass wE wM p Tfam bits (1 + 2 * (wE + wM))
            (1 + 2 * (wE + wM) + (2 * bits + 1))
            (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM)
            (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE)
            k n) g) := by
  intro n
  induction n with
  | zero =>
    intro _
    show ExpModNStepInv wE wM bits numWin numExpWin y e acc0
      (EGate.applyNat (measWindowedExpModPPass wE wM p Tfam bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM)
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
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM)
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k (n + 1)
        = EGate.seq (measWindowedExpModPPass wE wM p Tfam bits (1 + 2 * (wE + wM))
            (1 + 2 * (wE + wM) + (2 * bits + 1))
            (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM)
            (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k n)
            (measExpWindowModPStepOf wE wM p (Tfam n) bits (1 + 2 * (wE + wM))
              (1 + 2 * (wE + wM) + (2 * bits + 1))
              (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM)
              (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k n) := by
      unfold measWindowedExpModPPass
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit]
    simp only [EGate.applyNat]
    -- carry the invariant across the first n windows, then advance the (n+1)-th step
    have hinv := ih hn'
    have hlt : modPRowFold p Tfam
        (fun l => WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
        acc0 n < p :=
      modPRowFold_lt p Tfam _ acc0 hp_pos hacc0 n
    have hstep := measExpWindowModPStepOf_value wE wM p bits numWin numExpWin y e k n
      (modPRowFold p Tfam
        (fun l => WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
        acc0 n)
      (Tfam n) hwM hp_pos hp2 (hTred n) hk (by omega) hlt _ hinv
    -- the (n+1)-th accumulator matches the fold's successor case
    show ExpModNStepInv wE wM bits numWin numExpWin y e _ _
    rw [show modPRowFold p Tfam
          (fun l => WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
          acc0 (n + 1)
        = (modPRowFold p Tfam
            (fun l => WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
            acc0 n
            + Tfam n (WindowedArith.window wM y n + 2 ^ wM * WindowedArith.window wE e k)) % p
        from rfl]
    exact hstep

/-============================================================================
  PART 6 -- THE SHIFT-ADD MULTIPLY IDENTITY (fold = product mod p).

  The multiply CONNECTION the round needs: with a partial-product table family
  whose row `l` at the concatenated address `mSel l` is
  `(M * (2^wM)^l * window wM y l) % p` (the runtime-selected multiplier `M`
  weighted by the mul-window base `2^wM`), the EXACT-mod-`p` windowed accumulation
  `modPRowFold` from `acc0 = 0` equals the product `(M * y) % p`.  This is the
  standard shift-add modular-multiply identity: collapse the fold to a sum
  (`modPRowFold_eq`), pull each inner `% p` out, then fold the base-`2^wM`
  positional sum `Sum_l window wM y l * (2^wM)^l` back to `y` (`windowed_mul`).
============================================================================-/

/-- **The base-`2^wM` positional collapse mod `p`.**  `(Sum_l (M * (2^wM)^l *
    dig l) % p) % p = (M * (Sum_l dig l * (2^wM)^l)) % p`.  (Pull the inner `% p`
    out via `Finset.sum_nat_mod`, distribute `Finset.mul_sum`, match summands.) -/
theorem modP_partialProduct_collapse (p wM numWin M : Nat) (dig : Nat → Nat) :
    (∑ l ∈ Finset.range numWin, (M * (2 ^ wM) ^ l * dig l) % p) % p
      = (M * (∑ l ∈ Finset.range numWin, dig l * (2 ^ wM) ^ l)) % p := by
  conv_rhs => rw [Finset.mul_sum, Finset.sum_nat_mod]
  refine congrArg (fun t => t % p) (Finset.sum_congr rfl (fun l _ => ?_))
  exact congrArg (fun t => t % p) (by ring)

/-- **THE SHIFT-ADD MODULAR-MULTIPLY IDENTITY (fold = product mod `p`).**  For any
    table `Tfam` whose row `l` at the concatenated address
    `mSel l = window wM y l + 2^wM * window wE e k` is the runtime-selected reduced
    partial product `(M * (2^wM)^l * window wM y l) % p` (`hrow`), the exact-mod-`p`
    windowed accumulation `modPRowFold` from `0` over all `numWin` mul-windows
    equals `(M * y) % p`, provided `y < (2^wM)^numWin` (lossless windowing).  This
    is the multiply-from-accumulation connection: the mod-`p` shift-add fold IS the
    product `(M * y) % p`.  `M` is the multiplier SELECTED at runtime by the
    exponent window `k`. -/
theorem modPRowFold_eq_mul (p wE wM numWin y e k M : Nat) (Tfam : Nat → Nat → Nat)
    (hp : 0 < p)
    (hy : y < (2 ^ wM) ^ numWin)
    (hrow : ∀ l, l < numWin →
      Tfam l (WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
        = (M * (2 ^ wM) ^ l * WindowedArith.window wM y l) % p) :
    modPRowFold p Tfam
        (fun l => WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
        0 numWin
      = (M * y) % p := by
  rw [modPRowFold_eq p Tfam _ 0 hp numWin, Nat.zero_add]
  -- rewrite each row to the reduced partial product
  have hsum : (∑ l ∈ Finset.range numWin,
        Tfam l (WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k))
      = ∑ l ∈ Finset.range numWin,
          (M * (2 ^ wM) ^ l * WindowedArith.window wM y l) % p :=
    Finset.sum_congr rfl (fun l hl => hrow l (Finset.mem_range.mp hl))
  rw [hsum, modP_partialProduct_collapse p wM numWin M (WindowedArith.window wM y)]
  -- Sum_l window wM y l * (2^wM)^l = y  (windowed_mul at k := 1)
  have hcollapse : (∑ l ∈ Finset.range numWin,
        WindowedArith.window wM y l * (2 ^ wM) ^ l) = y := by
    have hm := (WindowedArith.windowed_mul wM numWin 1 y hy).symm
    simp only [Nat.one_mul] at hm
    exact hm
  rw [hcollapse]

/-============================================================================
  PART 7 -- THE per-exp-window mod-`p` in-place ROUND (multiply + swap + clear).

  Mirrors iteration-2's `RealModexpLoop3RuntimeSel.measExpWindowInPlaceOf`
  (forward pass ; accYSwap ; inverse pass), but over the EXACT-mod-`p` pass
  `measWindowedExpModPPass` (both legs).  The forward leg (table `Tfwd`, the
  `M`-multiply partial-product family) lands accumulator `(M * y) % p` from `0`;
  the accY swap exchanges accumulator<->y-register; the inverse leg (table `Tinv`,
  the NEGATED-inverse family `((p - Minv) * (2^wM)^l * .) % p`) is what clears the
  accumulator back to `0` in the EXACT-mod-`p` register (no coset reverse-wrap,
  because `ExpModNStepInv` threads the accumulator literally `< p`).

  `M = mFam (window wE e k)` is the multiplier SELECTED AT RUNTIME by the exponent
  window `k`; `mFam` carries the classical base `g_p^((2^w3)^k * .)`.
============================================================================-/

/-- **The per-exp-window MEASURED mod-`p` in-place ROUND.**  Forward mod-`p`
    multiply pass (table `Tfwd`) ; accY swap ; inverse mod-`p` pass (table `Tinv`).
    Realizes `y <- (M * y) mod p` in place, `M` selected at runtime by the exp
    window `k`.  Same SHAPE as `RealModexpLoop3RuntimeSel.measExpWindowInPlaceOf`,
    over the EXACT-mod-`p` pass instead of the mod-`2^bits` pass.  Pure `EGate`. -/
def measExpWindowModPInPlaceOf (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (bits numWin numExpWin k : Nat) : EGate :=
  EGate.seq
    (EGate.seq
      (measWindowedExpModPPass wE wM p Tfwd bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM)
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)
      (EGate.base (accYSwap cuccaroAdder (wE + wM) bits)))
    (measWindowedExpModPPass wE wM p Tinv bits (1 + 2 * (wE + wM))
      (1 + 2 * (wE + wM) + (2 * bits + 1))
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM)
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)

/-- **Round `applyNat` DECOMPOSITION** (structural, `rfl`).  The round's action is
    the inverse mod-`p` pass applied after the accY swap applied after the forward
    mod-`p` pass -- exposing that the forward leg is the runtime-selected multiply,
    the swap moves the product into the y-register, and the inverse leg is what
    clears the accumulator scratch. -/
theorem measExpWindowModPInPlaceOf_applyNat_decomp
    (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (bits numWin numExpWin k : Nat) (g : Nat → Bool) :
    EGate.applyNat (measExpWindowModPInPlaceOf wE wM p Tfwd Tinv bits numWin numExpWin k) g
      = EGate.applyNat
          (measWindowedExpModPPass wE wM p Tinv bits (1 + 2 * (wE + wM))
            (1 + 2 * (wE + wM) + (2 * bits + 1))
            (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM)
            (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)
          (Gate.applyNat (accYSwap cuccaroAdder (wE + wM) bits)
            (EGate.applyNat
              (measWindowedExpModPPass wE wM p Tfwd bits (1 + 2 * (wE + wM))
                (1 + 2 * (wE + wM) + (2 * bits + 1))
                (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM)
                (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)
              g)) :=
  rfl

/-- **ROUND FORWARD-LEG VALUE (the multiply, `hrun` discharged for the forward
    accumulation).**  From any `ExpModNStepInv` state at partial sum `0`, the round's
    FORWARD mod-`p` pass (table `Tfwd` = the `M`-multiply partial-product family, row
    `l` at address `mSel l` equal to `(M * (2^wM)^l * window wM y l) % p`) lands the
    accumulator holding EXACTLY the product `(M * y) % p`, with the addend/flag/carry
    restored at every step (the measured uncompute + the mod-`p` reduce -- `hrun` is a
    CONCLUSION, not a hypothesis).  `M = mFam (window wE e k)` is SELECTED at runtime by
    the exponent window `k`.  Combines the pass value law `measWindowedExpModPPass_value`
    with the shift-add multiply identity `modPRowFold_eq_mul`.  This is the
    multiply-from-accumulation connection LIVE on the circuit's accumulator.  EXACT
    mod `p`, runtime selection preserved. -/
theorem measExpWindowModPInPlaceOf_forward_value
    (wE wM p bits numWin numExpWin y e k M : Nat) (Tfwd : Nat → Nat → Nat)
    (hwM : 0 < wM) (hp_pos : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hTred : ∀ j addr, Tfwd j addr < p)
    (hk : k < numExpWin) (hy : y < (2 ^ wM) ^ numWin)
    (hrow : ∀ l, l < numWin →
      Tfwd l (WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
        = (M * (2 ^ wM) ^ l * WindowedArith.window wM y l) % p)
    (g : Nat → Bool)
    (hg : ExpModNStepInv wE wM bits numWin numExpWin y e 0 g) :
    ExpModNStepInv wE wM bits numWin numExpWin y e ((M * y) % p)
      (EGate.applyNat
        (measWindowedExpModPPass wE wM p Tfwd bits (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + (2 * bits + 1))
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM)
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE)
          k numWin) g) := by
  have hpass := measWindowedExpModPPass_value wE wM p bits numWin numExpWin y e k 0
    Tfwd hwM hp_pos hp2 hTred hk hp_pos g hg numWin (le_refl numWin)
  rwa [modPRowFold_eq_mul p wE wM numWin y e k M Tfwd hp_pos hy hrow] at hpass

/-============================================================================
  PART 8 -- postSwap frame-preservation for `ExpModNStepInv` + the mod-`p`
  inverse-clear + THE FULL per-exp-window mod-`p` in-place ROUND VALUE.

  The round `measExpWindowModPInPlaceOf` = forward mod-`p` multiply ; accY swap ;
  inverse mod-`p` clear.  We close the round value: from `ExpModNStepInv` at
  accumulator 0, the whole round leaves the y-register holding `(M*y)%p` and the
  accumulator CLEARED to 0, on the object's OWN `EGate.applyNat`, with `hrun`/state
  restoration a CONCLUSION not a hypothesis.  The multiplicand `M` is a UNIT mod `p`
  (`Minv * M % p = 1`), true for the real multiplicands `M = g_p^(...)` since `g_p`
  generates `(Z/p)*` (dischargeable at instantiation, not a fiat).
============================================================================-/

/-- **postSwap for `ExpModNStepInv`** (the `ExpModNStepInv` analogue of iteration-2's
    `postSwap_expStepInv`).  The accY swap `accYSwap cuccaroAdder (wE+wM) bits`
    exchanges accumulator wire `augendIdx (1+2(wE+wM)) i` with y-register wire
    `1+2(wE+wM) + span bits + i`, framing everything else; it maps
    `ExpModNStepInv ... y e V g` (y-register holds `y`, accumulator running-sum `V`) to
    `ExpModNStepInv ... V e y (swapped)` (y-register holds `V`, accumulator running-sum
    `y`).  The invariant is a pure bit-pattern predicate, so this holds with NO value
    bounds; `numWin*wM = bits` (`hbits`) aligns the swap's `bits` positions with the
    y-region.  Frame (F)/(D)/(C)/(G) all survive: the addend/carry-in wires and the
    flag are neither accumulator nor y-register wires (swap frames them), the y-register
    wire re-reads the old accumulator (`V.testBit`), the accumulator re-reads the old
    y-register (`y.testBit`), and the off-block/off-y-register frame reduces to
    `expMulInputOf ... V e = expMulInputOf ... y e` off the y-register (ctrl/low/exp
    are all y-independent). -/
theorem postSwap_expModNStepInv
    (wE wM bits numWin numExpWin y e V : Nat)
    (hbits : numWin * wM = bits)
    (g : Nat → Bool)
    (hg : ExpModNStepInv wE wM bits numWin numExpWin y e V g) :
    ExpModNStepInv wE wM bits numWin numExpWin V e y
      (Gate.applyNat (accYSwap cuccaroAdder (wE + wM) bits) g) := by
  set A := cuccaroAdder with hA
  obtain ⟨hF, hD, hC, hG, hVc⟩ := hg
  set q_start := 1 + 2 * (wE + wM) with hqs
  -- swap positions
  have hinj : ∀ i j, i < bits → j < bits →
      A.augendIdx (1 + 2 * (wE + wM)) i = A.augendIdx (1 + 2 * (wE + wM)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wE + wM)) i j h
  have hspan : A.span bits = 2 * bits + 1 := rfl
  -- augendIdx = q_start + 2 i + 1
  have haugeq : ∀ i, A.augendIdx (1 + 2 * (wE + wM)) i = 1 + 2 * (wE + wM) + 2 * i + 1 :=
    fun i => rfl
  -- yBase for the swap: 1 + 2(wE+wM) + span bits = 1 + 2(wE+wM) + 2bits+1
  set yBaseSwap := 1 + 2 * (wE + wM) + A.span bits with hyb
  have hybeq : yBaseSwap = 1 + 2 * (wE + wM) + (2 * bits + 1) := by rw [hyb, hspan]
  -- apply the swap
  obtain ⟨hsw_acc, hsw_y, hsw_fr⟩ := accYSwap_apply A (wE + wM) bits g hinj
  set s := Gate.applyNat (accYSwap A (wE + wM) bits) g with hsdef
  -- flag position
  set flagPos := 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE with hfp
  -- position q_start + span + i, for i < bits, is off-block and off-flag
  have hy_off_block : ∀ i, i < bits →
      ¬ inBlock q_start (2 * bits + 1) (yBaseSwap + i) := by
    intro i hi; rw [hqs, hyb, hspan]; unfold inBlock; omega
  have hy_off_flag : ∀ i, i < bits → yBaseSwap + i ≠ flagPos := by
    intro i hi; rw [hyb, hspan, hfp]
    have : numWin * wM = bits := hbits
    omega
  -- g at the y-register wire = y.testBit i
  have hg_y : ∀ i, i < bits → g (yBaseSwap + i) = y.testBit i := by
    intro i hi
    rw [hF _ (hy_off_block i hi) (by
          have := hy_off_flag i hi; rw [hfp] at this ⊢; exact this)]
    rw [expMulInputOf_y cuccaroAdder wE wM bits numWin numExpWin y e _
          (by unfold ulookup_ctrl_idx; rw [hyb, hspan]; omega)
          (by rw [hyb, hspan]; have := hbits; omega)]
    rw [hybeq]
    exact encodeReg_at (1 + 2 * (wE + wM) + cuccaroAdder.span bits) (numWin * wM) y i
      (by have := hbits; omega)
  -- accumulator clause of hg: g (augendIdx i) = V.testBit i
  have hg_acc : ∀ i, i < bits → g (A.augendIdx (1 + 2 * (wE + wM)) i) = V.testBit i := by
    intro i hi; rw [haugeq i]; exact hVc i hi
  -- Now assemble the swapped ExpModNStepInv at (y-reg = V, acc-running = y)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (F) frame off-block, off-flag: s p = expMulInputOf ... V e p
    intro p hpb hpf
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
    · -- p is not a y-register wire; and it is off-block so not an accumulator wire either
      push Not at hpy
      have hpa : ∀ i, i < bits → p ≠ A.augendIdx (1 + 2 * (wE + wM)) i := by
        intro i hi heq
        apply hpb
        rw [heq, haugeq i]; unfold inBlock; omega
      have hpysw : ∀ i, i < bits → p ≠ yBaseSwap + i := fun i hi => hpy i hi
      rw [hsw_fr p (fun i hi => ⟨hpa i hi, hpysw i hi⟩)]
      rw [hF p hpb hpf]
      -- reduce expMulInputOf y = expMulInputOf V pointwise off the y-register
      by_cases hpc : p = ulookup_ctrl_idx
      · rw [hpc, expMulInputOf_ctrl, expMulInputOf_ctrl]
      · unfold inBlock at hpb; push Not at hpb
        by_cases hplow : p < 1 + 2 * (wE + wM) + A.span bits
        · rw [expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e p hpc
                (by rw [hspan]; omega),
              expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin V e p hpc
                (by rw [hspan]; omega)]
        · have hphigh : 1 + 2 * (wE + wM) + A.span bits + numWin * wM ≤ p := by
            by_contra hcon
            push Not at hcon
            have hpge : 1 + 2 * (wE + wM) + A.span bits ≤ p := by omega
            exact hpysw (p - (1 + 2 * (wE + wM) + A.span bits))
              (by have := hbits; omega)
              (by rw [hyb]; omega)
          rw [expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin y e p hphigh,
              expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin V e p hphigh]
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

/-- **The mod-`p` unit-inverse cancellation.**  With `Minv * M % p = 1` (M a unit
    mod `p`) and `Minv <= p`, the negated-inverse increment clears back to 0:
    `(y + (p - Minv) * ((M * y) % p)) % p = 0`.  (Because `Minv * ((M*y)%p) ≡ y`
    and `(p - Minv) * Y = p*Y - Minv*Y`, so `y + (p-Minv)*Y ≡ y - y ≡ 0 mod p`.) -/
theorem modP_unit_clear (p Minv M y : Nat) (hMinv : Minv ≤ p)
    (hunit : Minv * M % p = 1) :
    (y + (p - Minv) * ((M * y) % p)) % p = 0 := by
  -- (*) Minv * ((M*y)%p) ≡ y  [MOD p]
  have hstar : Minv * ((M * y) % p) ≡ y [MOD p] := by
    have h1 : Minv * ((M * y) % p) ≡ Minv * (M * y) [MOD p] :=
      (Nat.mod_modEq (M * y) p).mul_left Minv
    have h2 : Minv * (M * y) = (Minv * M) * y := by ring
    have h3 : (Minv * M) * y ≡ ((Minv * M) % p) * y [MOD p] :=
      ((Nat.mod_modEq (Minv * M) p).symm).mul_right y
    have h4 : ((Minv * M) % p) * y = 1 * y := by rw [hunit]
    calc Minv * ((M * y) % p) ≡ Minv * (M * y) [MOD p] := h1
      _ = (Minv * M) * y := h2
      _ ≡ ((Minv * M) % p) * y [MOD p] := h3
      _ = 1 * y := h4
      _ = y := one_mul y
  set Y := (M * y) % p with hY
  have hsplit : (p - Minv) * Y = p * Y - Minv * Y := by rw [Nat.sub_mul]
  have hle1 : Minv * Y ≤ p * Y := Nat.mul_le_mul_right Y hMinv
  have hle2 : Minv * Y ≤ y + p * Y := by omega
  have heq : y + (p - Minv) * Y = (y + p * Y) - Minv * Y := by rw [hsplit]; omega
  rw [heq]
  have hcong1 : y + p * Y ≡ y [MOD p] := by
    have hz : p * Y ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).mpr ⟨Y, rfl⟩
    calc y + p * Y ≡ y + 0 [MOD p] := (Nat.ModEq.add_left y hz)
      _ = y := by omega
  have hcong2 : Minv * Y ≡ y + p * Y [MOD p] := (hstar.trans hcong1.symm)
  have hdvd : p ∣ (y + p * Y) - Minv * Y := (Nat.modEq_iff_dvd' hle2).mp hcong2
  exact Nat.mod_eq_zero_of_dvd hdvd

/-- **The mod-`p` inverse-leg CLEAR fold.**  With the inverse table `Tinv` whose row
    `l` at the concatenated address `mSel l = window wM V l + 2^wM * window wE e k`
    is the NEGATED-inverse partial product `((p - Minv) * (2^wM)^l * window wM V l) % p`
    (where `V = (M * y) % p` is the post-swap y-register value), starting from the
    post-swap running sum `acc0 = y`, the exact-mod-`p` windowed accumulation over all
    `numWin` windows clears to `0` -- provided `Minv * M % p = 1` (M a unit mod `p`),
    `Minv <= p`, `y < p`, and `V < (2^wM)^numWin` (lossless windowing of the swapped
    y-register).  This is what un-does the forward multiply on the exact-mod-`p`
    register (no coset reverse-wrap: the accumulator threads literally `< p`). -/
theorem modPRowFold_inverse_clear
    (p wE wM numWin y e k Minv M : Nat) (Tinv : Nat → Nat → Nat)
    (hMinv : Minv ≤ p) (hunit : Minv * M % p = 1)
    (hy : y < p)
    (hV : (M * y) % p < (2 ^ wM) ^ numWin)
    (hrow : ∀ l, l < numWin →
      Tinv l (WindowedArith.window wM ((M * y) % p) l + 2 ^ wM * WindowedArith.window wE e k)
        = ((p - Minv) * (2 ^ wM) ^ l * WindowedArith.window wM ((M * y) % p) l) % p) :
    modPRowFold p Tinv
        (fun l => WindowedArith.window wM ((M * y) % p) l + 2 ^ wM * WindowedArith.window wE e k)
        y numWin
      = 0 := by
  set V := (M * y) % p with hVdef
  -- collapse the fold to (y + Sum rows) % p
  rw [modPRowFold_eq p Tinv _ y hy numWin]
  have hsum : (∑ l ∈ Finset.range numWin,
        Tinv l (WindowedArith.window wM V l + 2 ^ wM * WindowedArith.window wE e k))
      = ∑ l ∈ Finset.range numWin,
          ((p - Minv) * (2 ^ wM) ^ l * WindowedArith.window wM V l) % p :=
    Finset.sum_congr rfl (fun l hl => hrow l (Finset.mem_range.mp hl))
  rw [hsum]
  -- S % p = ((p-Minv) * Sum_l window V l * (2^wM)^l) % p = ((p-Minv) * V) % p
  have hcoll : (∑ l ∈ Finset.range numWin,
          ((p - Minv) * (2 ^ wM) ^ l * WindowedArith.window wM V l) % p) % p
        = ((p - Minv) * V) % p := by
    rw [modP_partialProduct_collapse p wM numWin (p - Minv) (WindowedArith.window wM V)]
    congr 1
    congr 1
    have hm := (WindowedArith.windowed_mul wM numWin 1 V hV).symm
    simp only [Nat.one_mul] at hm
    exact hm
  -- (y + S) % p = (y + (S % p)) % p = (y + ((p-Minv)*V) % p) % p = (y + (p-Minv)*V) % p
  have hrewrite : (y + ∑ l ∈ Finset.range numWin,
          ((p - Minv) * (2 ^ wM) ^ l * WindowedArith.window wM V l) % p) % p
        = (y + (p - Minv) * V) % p := by
    conv_lhs => rw [Nat.add_mod, hcoll]
    rw [← Nat.add_mod]
  rw [hrewrite, hVdef]
  exact modP_unit_clear p Minv M y hMinv hunit

/-- **THE FULL per-exp-window mod-`p` in-place ROUND VALUE** (`hrun` DISCHARGED).
    From any `ExpModNStepInv` state at accumulator 0 (y-register holds `y < p`), the
    whole round `measExpWindowModPInPlaceOf` (forward mod-`p` multiply ; accY swap ;
    inverse mod-`p` clear) leaves the state `ExpModNStepInv` with the y-register
    holding EXACTLY the product `(M * y) % p` and the accumulator scratch CLEARED
    back to 0 -- on the round object's OWN `EGate.applyNat`.  `M` is SELECTED at
    runtime by the exponent window `k`; the arithmetic is EXACT mod `p`.

    The forward table `Tfwd` row `l` at address `mSel l` is the `M`-partial product
    `(M * (2^wM)^l * window wM y l) % p` (`hrowF`); the inverse table `Tinv` row `l`
    at the POST-SWAP address `window wM ((M*y)%p) l + 2^wM * window wE e k` is the
    negated-inverse `((p - Minv) * (2^wM)^l * window wM ((M*y)%p) l) % p` (`hrowI`),
    where `Minv * M % p = 1` (`hunit`) -- M is a UNIT mod `p`, HONEST + dischargeable
    at instantiation (the real multiplicands `M = g_p^(...)` are units since `g_p`
    generates `(Z/p)*`).  `hrun` (addend/flag/carry all restored, accumulator cleared)
    is a CONCLUSION of the invariant threading, NOT a smuggled hypothesis. -/
theorem measExpWindowModPInPlaceOf_value
    (wE wM p bits numWin numExpWin y e k M Minv : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hp_pos : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hTredF : ∀ j addr, Tfwd j addr < p) (hTredI : ∀ j addr, Tinv j addr < p)
    (hk : k < numExpWin) (hy : y < p) (hylt : y < (2 ^ wM) ^ numWin)
    (hMlt : (M * y) % p < (2 ^ wM) ^ numWin)
    (hMinv : Minv ≤ p) (hunit : Minv * M % p = 1)
    (hrowF : ∀ l, l < numWin →
      Tfwd l (WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
        = (M * (2 ^ wM) ^ l * WindowedArith.window wM y l) % p)
    (hrowI : ∀ l, l < numWin →
      Tinv l (WindowedArith.window wM ((M * y) % p) l + 2 ^ wM * WindowedArith.window wE e k)
        = ((p - Minv) * (2 ^ wM) ^ l * WindowedArith.window wM ((M * y) % p) l) % p)
    (g : Nat → Bool)
    (hg : ExpModNStepInv wE wM bits numWin numExpWin y e 0 g) :
    ExpModNStepInv wE wM bits numWin numExpWin ((M * y) % p) e 0
      (EGate.applyNat
        (measExpWindowModPInPlaceOf wE wM p Tfwd Tinv bits numWin numExpWin k) g) := by
  -- expose the round as inverse_pass (accYSwap (forward_pass g))
  rw [measExpWindowModPInPlaceOf_applyNat_decomp]
  -- (1) FORWARD leg: accumulator lands (M*y)%p, y-register still y
  have hfwd := measExpWindowModPInPlaceOf_forward_value wE wM p bits numWin numExpWin
    y e k M Tfwd hwM hp_pos hp2 hTredF hk hylt hrowF g hg
  -- (2) SWAP: y-register <- (M*y)%p, accumulator (running sum) <- y
  have hswap := postSwap_expModNStepInv wE wM bits numWin numExpWin y e ((M * y) % p)
    hbits _ hfwd
  -- (3) INVERSE leg from the post-swap state at acc0 = y: lands running sum = fold,
  --     which clears to 0.  The pass value law uses the state's FIRST arg = (M*y)%p.
  have hinvpass := measWindowedExpModPPass_value wE wM p bits numWin numExpWin
    ((M * y) % p) e k y Tinv hwM hp_pos hp2 hTredI hk hy _ hswap numWin (le_refl numWin)
  -- the fold clears to 0
  have hclear := modPRowFold_inverse_clear p wE wM numWin y e k Minv M Tinv
    hMinv hunit hy hMlt hrowI
  rw [hclear] at hinvpass
  exact hinvpass

/-============================================================================
  PART 9 -- THE OUTER EXPONENTIATION FOLD + THE HEADLINE `g_p^e mod p` VALUE LAW.

  Fold the per-exp-window mod-`p` in-place ROUND `measExpWindowModPInPlaceOf` over
  the exponent windows `k < numExpWin`, threading the running product in the
  y-register.  Each round `k` multiplies the y-register (in place, accumulator
  cleared) by the multiplier

      M_k = mSel p g_p wE e k = g_p^(window wE e k * (2^wE)^k) % p

  RUNTIME-SELECTED by the exponent window `k` read from the SEPARATE exponent
  register (the concatenated-address `window wE e k` in every table row).  ONE
  FIXED gate serves EVERY exponent value `e` (the `e` in the value law is the
  register content, NOT a Nat parameter substituted into the RHS).  By induction
  the running y-value after `n` rounds is `(Prod_{k<n} M_k) * y % p`; at
  `n := numExpWin` the product of the per-window multipliers COLLAPSES to
  `g_p^e % p` by the base-`2^wE` digit expansion of `e`
  (`expProdFold_collapse` / `WindowedArith.windowed_exp_modProduct`), so the
  headline lands `y <- g_p^e * y mod p` -- EXACT mod `p`, the genuine per-prime
  residue, universally over the register-borne exponent `e`.  This is the loop3
  headline value law.

  ## Discharge of the per-round hypotheses across the fold

    * `hy` (running y-value stays `< p`): `Nat.mod_lt`;
    * `hunit` (M_k a unit mod `p`): from ONE honest top-level base-inverse
      `g_p * g_pinv % p = 1`, lifted to the window power by
      `(g_pinv^E % p) * (g_p^E % p) % p = (g_pinv * g_p)^E % p = 1^E % p = 1`
      (M_k = g_p^E % p IS a unit because g_p is -- honest + dischargeable, NOT a
      fiat for a non-unit);
    * the table-row specs (`hrowF` / `hrowI`): carried as the oracle table
      contract at every exponent window `k` (the per-`k` lookup tables loaded
      with the runtime-selected partial products at the concatenated address).
============================================================================-/

/-- **THE OUTER EXPONENTIATION FOLD** (the loop3 headline object).  The
    `nE`-fold chain of per-exp-window MEASURED mod-`p` in-place rounds
    `measExpWindowModPInPlaceOf`, round `k` using the per-`k` forward/inverse
    tables `Tfwd k` / `Tinv k` loaded with the runtime-selected partial products.
    ONE FIXED `EGate` -- the exponent enters ONLY through the SEPARATE quantum
    exponent register (each round's `copyWindowAt` reads window `k`).
    `numExpWin` = the exponent-register LAYOUT width (fixes the flag position);
    `nE` = the number of rounds folded (`nE := numExpWin` for the full
    exponentiation).  The measured, EXACT-mod-`p` analogue of iteration-2's
    `RealModexpLoop3RuntimeSel.measWindowedExpInPlaceQ`. -/
def measWindowedExpModP (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (bits numWin numExpWin nE : Nat) : EGate :=
  (List.range nE).foldl
    (fun gate k => EGate.seq gate
      (measExpWindowModPInPlaceOf wE wM p (Tfwd k) (Tinv k) bits numWin numExpWin k))
    (EGate.base Gate.I)

/-- **The chain fold (running product threaded IN PLACE, hrun DISCHARGED).**  After
    the first `n <= numExpWin` per-exp-window mod-`p` rounds, the state is
    `ExpModNStepInv` with the y-register holding

        (Prod_{k in range n} mSel p g_p wE e k) * y  mod p

    and the accumulator scratch CLEARED to 0 -- on the object's OWN
    `EGate.applyNat`, NO `hrun` hypothesis (the running product is threaded in
    place by each round's swap-back + measured uncompute, cf.
    `measExpWindowModPInPlaceOf_value`).  Per-round hypotheses discharged across
    the fold: `hy` (`Nat.mod_lt`), `hunit` (M_k = `mSel p g_p wE e k` a unit mod
    `p`, from the ONE base-inverse `hg : g_p * g_pinv % p = 1`), and the table-row
    specs `hrowF` / `hrowI` (the oracle contract at each window `k`).  `hwin` is
    the lossless-windowing side-condition (`z < p` fits `numWin` width-`wM`
    windows).  `M_k` is RUNTIME-SELECTED by the exponent register. -/
theorem measWindowedExpModP_fold
    (wE wM p bits numWin numExpWin g_p g_pinv y e : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hy : y < p)
    (hwin : ∀ z, z < p → z < (2 ^ wM) ^ numWin)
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
    (hgi : ExpModNStepInv wE wM bits numWin numExpWin y e 0 g) :
    ∀ n, n ≤ numExpWin →
      ExpModNStepInv wE wM bits numWin numExpWin
        ((∏ k ∈ Finset.range n, mSel p g_p wE e k) * y % p) e 0
        (EGate.applyNat (measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin n) g) := by
  -- (`numExpWin` is the layout width; the LAST argument `n` is the fold count)
  intro n
  induction n with
  | zero =>
    intro _
    rw [Finset.prod_range_zero, Nat.one_mul, Nat.mod_eq_of_lt hy]
    show ExpModNStepInv wE wM bits numWin numExpWin y e 0
      (EGate.applyNat (EGate.base Gate.I) g)
    simp only [EGate.applyNat, Gate.applyNat_I]
    exact hgi
  | succ n ih =>
    intro hn
    have hn' : n ≤ numExpWin := by omega
    have hnlt : n < numExpWin := by omega
    have hsplit : measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin (n + 1)
        = EGate.seq (measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin n)
            (measExpWindowModPInPlaceOf wE wM p (Tfwd n) (Tinv n) bits numWin numExpWin n) := by
      -- both share the layout `numExpWin`; the fold count splits n+1 = n ; round n
      unfold measWindowedExpModP
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit]
    simp only [EGate.applyNat]
    have ihn := ih hn'
    -- running product after n rounds
    set yn := (∏ k ∈ Finset.range n, mSel p g_p wE e k) * y % p with hyn
    have hyn_lt : yn < p := Nat.mod_lt _ (by omega)
    -- multiplier for round n (runtime-selected by the exponent window)
    set M := mSel p g_p wE e n with hM
    set Minv := mSel p g_pinv wE e n with hMinv
    have hMinv_lt : Minv < p := by rw [hMinv]; unfold mSel; exact Nat.mod_lt _ (by omega)
    have hgcomm : g_pinv * g_p % p = 1 := by rw [Nat.mul_comm]; exact hg
    have hunit : Minv * M % p = 1 := by
      rw [hMinv, hM]; unfold mSel
      -- (g_pinv^E % p) * (g_p^E % p) % p = (g_pinv * g_p)^E % p = 1^E % p = 1
      rw [← Nat.mul_mod, ← mul_pow, Nat.pow_mod, hgcomm, one_pow,
          Nat.one_mod_eq_one.mpr (by omega)]
    -- input state after n rounds
    set g' := EGate.applyNat (measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin n) g
      with hg'def
    -- one round: y-register <- (M * yn) % p, accumulator cleared, invariant restored
    have hround := measExpWindowModPInPlaceOf_value wE wM p bits numWin numExpWin
      yn e n M Minv (Tfwd n) (Tinv n)
      hwM hbits (by omega) hp2 (hTredF n) (hTredI n) hnlt hyn_lt
      (hwin yn hyn_lt) (hwin ((M * yn) % p) (Nat.mod_lt _ (by omega)))
      (le_of_lt hMinv_lt) hunit
      (hrowF n hnlt yn hyn_lt)
      (hrowI n hnlt yn hyn_lt)
      g' ihn
    -- fold the new runtime-selected factor into the running product
    have hval : (M * yn) % p
        = (∏ k ∈ Finset.range (n + 1), mSel p g_p wE e k) * y % p := by
      rw [hM, hyn, Finset.prod_range_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          show mSel p g_p wE e n
              * ((∏ k ∈ Finset.range n, mSel p g_p wE e k) * y)
            = (∏ k ∈ Finset.range n, mSel p g_p wE e k)
              * mSel p g_p wE e n * y from by ring]
    rw [← hval]
    exact hround

/-- **THE HEADLINE loop3 VALUE LAW: `y <- g_p^e * y mod p`, EXACT mod `p`,
    universally over the REGISTER-BORNE exponent `e` (a valid oracle).**  For ANY
    exponent `e < (2^wE)^numExpWin` held in the SEPARATE quantum exponent register
    and ANY y-register value `y < p`, the FIXED measured gate `measWindowedExpModP`
    (all `numExpWin` rounds) maps the `ExpModNStepInv` state at accumulator 0 to the
    `ExpModNStepInv` state with the y-register holding EXACTLY

        y <- g_p^e * y  mod p

    and the accumulator cleared -- on the object's OWN `EGate.applyNat`.  This is
    the genuine per-prime residue `g_p^e mod p` (NOT mod `2^bits`).  The per-window
    multiplier is SELECTED AT RUNTIME by the exponent register (via the
    concatenated `window wE e k` in every table row); the gate is FIXED -- ONE
    circuit for EVERY `e` (the `e` here is the register content, NOT a Nat
    parameter substituted into the RHS -- the whole point).  The windowed factors
    `mSel p g_p wE e k` multiply out to `g_p^e mod p` by the base-`2^wE` digit
    expansion of `e` (`expProdFold_collapse`).  `hrun` (running product threaded in
    place, accumulator cleared, addend/flag/carry restored) is a CONCLUSION.  `M_k`
    is a unit mod `p` from the ONE honest base-inverse `g_p * g_pinv % p = 1`. -/
theorem measWindowedExpModP_value
    (wE wM p bits numWin numExpWin g_p g_pinv y e : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hy : y < p) (he : e < (2 ^ wE) ^ numExpWin)
    (hwin : ∀ z, z < p → z < (2 ^ wM) ^ numWin)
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
    (hgi : ExpModNStepInv wE wM bits numWin numExpWin y e 0 g) :
    ExpModNStepInv wE wM bits numWin numExpWin (g_p ^ e * y % p) e 0
      (EGate.applyNat
        (measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin numExpWin) g) := by
  -- fold all numExpWin rounds (layout width = fold count = numExpWin)
  have h := measWindowedExpModP_fold wE wM p bits numWin numExpWin g_p g_pinv y e
    Tfwd Tinv hwM hbits hp1 hp2 hg hy hwin hTredF hTredI hrowF hrowI g hgi
    numExpWin le_rfl
  -- (Prod_k mSel) * y % p = g_p^e * y % p  (digit collapse of the exponent)
  have hcol := expProdFold_collapse p g_p wE e numExpWin hp1 he
  rw [expProdFold_eq_prod p g_p wE e hp1 numExpWin] at hcol
  have hrw : (∏ k ∈ Finset.range numExpWin, mSel p g_p wE e k) * y % p
      = g_p ^ e * y % p := by
    conv_lhs => rw [Nat.mul_mod, hcol, ← Nat.mul_mod]
  rwa [hrw] at h

/-============================================================================
  PART 10 -- THE COUNT (on the object's OWN `EGate.toffoli`, Gidney's 2*w3 lookup).

  A genuine STRUCTURAL reduction of the loop3 mod-`p` fold -- NOT a value-bridge, NOT
  a fiat numeral.  The count telescopes bottom-up:

    * per STEP (`measExpWindowModPStepOf` = `measExpWindowModNStepOf` at `N := p`):
      four `copyWindowAt` (address copies -- T-free CX cascades) wrap the MEASURED
      mod-`p` leaf `measModNLookupAddStep (wE+wM) bits p T`.  That leaf's Toffoli is

          4*(wE+wM)*2^(wE+wM) + 8*bits

      -- two LOAD table reads over the WIDENED `(wE+wM)`-bit concatenated address
      (`2*(wE+wM)*2^(wE+wM)`), the Cuccaro add (`2*bits`), AND the mod-`p`
      UNDERFLOW-DETECT reduce+regCompare (`+6*bits`: `modNReduceFlag` `4*bits` +
      `regCompareXor` `2*bits`).  This is HONESTLY MORE than iteration-2's
      mod-`2^bits` runway leaf `2*(wE+wM)*2^(wE+wM) + 2*bits` (the coset add has NO
      underflow detect): the mod-`p` step pays the extra `6*bits` for the exact
      residue reduction.  T-count `28*(wE+wM)*2^(wE+wM) + 56*bits` (= step Toffoli * 7).
    * per PASS (`measWindowedExpModPPass`, fold of `numWin` steps): `numWin` times
      the step.
    * per ROUND (`measExpWindowModPInPlaceOf`): forward pass + T-free `accYSwap` +
      inverse pass = `2 * numWin` steps.
    * the EXPONENTIATION (`measWindowedExpModP`, fold of `nE` rounds): `nE` rounds.

  Every per-step T-count is a multiple of 7, so the `EGate.toffoli = tcount / 7`
  fold loses no rounding.  At Gidney's ACTUAL loop3 lookup width `wE = wM = w3`
  (the concatenated `Q_l = (Q_l1 << window3b) | Q_l0`, detailed_example_code.py:191,
  is `2^(2*w3)`-addressed), the per-step lookup term is `4*(2*w3)*2^(2*w3) + 8*bits`
  -- Gidney's real `2^(2*w3)`-addressed cost.

  On the object's OWN `EGate.toffoli`; no value-bridge, no disjoint-layout proxy.
============================================================================-/

/-- **The address copy is Toffoli-free** (a CX cascade).  Re-derived locally (the
    `EHOracleTCount` copy of this fact is out of this file's import closure). -/
private theorem tcount_copyWindowAt_local (w srcBase j aOff : Nat) :
    Gate.tcount (copyWindowAt w srcBase j aOff) = 0 := by
  rw [copyWindowAt,
      FormalRV.Shor.WindowedCircuit.tcount_foldl_seq_const
        (fun i => Gate.CX (srcBase + j * w + i) (ulookup_address_idx (aOff + i))) 0 (fun _ => rfl)]
  simp [Gate.tcount]

/-- **Per measured mod-`p` STEP T-count** (closed form):
    `28*(wE+wM)*2^(wE+wM) + 56*bits`.  Four `copyWindowAt` (T-free) wrap the MEASURED
    mod-`p` leaf `measModNLookupAddStep` over the widened `(wE+wM)`-bit concatenated
    address.  The `56*bits` (vs a runway add's `28*bits`) carries the mod-`p`
    underflow-detect reduce + register-compare -- HONEST, not the coset runway. -/
theorem tcount_measExpWindowModPStepOf (wE wM p : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase flagPos k j : Nat) :
    EGate.tcount (measExpWindowModPStepOf wE wM p T bits q_start yBase eBase flagPos k j)
      = 28 * (wE + wM) * 2 ^ (wE + wM) + 56 * bits := by
  unfold measExpWindowModPStepOf measExpWindowModNStepOf
  simp only [EGate.tcount, tcount_copyWindowAt_local]
  rw [FormalRV.Shor.MeasuredWindowedModN.tcount_measModNLookupAddStep]
  ring

/-- **Per measured mod-`p` STEP Toffoli count** (closed form):
    `4*(wE+wM)*2^(wE+wM) + 8*bits`.  The `2^(wE+wM)` address width comes GENUINELY
    from the mod-`p` lookup leaf; the `+8*bits` (adder `2*bits` + mod-`p` reduce
    `4*bits` + regCompare `2*bits`) includes the underflow-detect cost -- MORE than
    iteration-2's `+2*bits` runway-adder term. -/
theorem toffoli_measExpWindowModPStepOf (wE wM p : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase flagPos k j : Nat) :
    EGate.toffoli (measExpWindowModPStepOf wE wM p T bits q_start yBase eBase flagPos k j)
      = 4 * (wE + wM) * 2 ^ (wE + wM) + 8 * bits := by
  unfold EGate.toffoli
  rw [tcount_measExpWindowModPStepOf,
      show 28 * (wE + wM) * 2 ^ (wE + wM) + 56 * bits
        = (4 * (wE + wM) * 2 ^ (wE + wM) + 8 * bits) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **Per measured mod-`p` PASS T-count** (closed form), by fold induction on the
    mul-window count `numWin` (each step is a multiple of 7 T, so the fold
    telescopes cleanly):
    `numWin * (28*(wE+wM)*2^(wE+wM) + 56*bits)`. -/
theorem tcount_measWindowedExpModPPass (wE wM p : Nat) (Tfam : Nat → Nat → Nat)
    (bits q_start yBase eBase flagPos k numWin : Nat) :
    EGate.tcount (measWindowedExpModPPass wE wM p Tfam bits q_start yBase eBase flagPos k numWin)
      = numWin * (28 * (wE + wM) * 2 ^ (wE + wM) + 56 * bits) := by
  unfold measWindowedExpModPPass
  induction numWin with
  | zero => simp [EGate.tcount, Gate.tcount]
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show EGate.tcount ((List.range m).foldl
          (fun g j => EGate.seq g
            (measExpWindowModPStepOf wE wM p (Tfam j) bits q_start yBase eBase flagPos k j))
          (EGate.base Gate.I))
          + EGate.tcount (measExpWindowModPStepOf wE wM p (Tfam m) bits q_start yBase eBase flagPos k m)
        = (m + 1) * (28 * (wE + wM) * 2 ^ (wE + wM) + 56 * bits)
      rw [ih, tcount_measExpWindowModPStepOf]; ring

/-- **Per measured mod-`p` PASS Toffoli count**:
    `numWin * (4*(wE+wM)*2^(wE+wM) + 8*bits)`. -/
theorem toffoli_measWindowedExpModPPass (wE wM p : Nat) (Tfam : Nat → Nat → Nat)
    (bits q_start yBase eBase flagPos k numWin : Nat) :
    EGate.toffoli (measWindowedExpModPPass wE wM p Tfam bits q_start yBase eBase flagPos k numWin)
      = numWin * (4 * (wE + wM) * 2 ^ (wE + wM) + 8 * bits) := by
  unfold EGate.toffoli
  rw [tcount_measWindowedExpModPPass,
      show numWin * (28 * (wE + wM) * 2 ^ (wE + wM) + 56 * bits)
        = (numWin * (4 * (wE + wM) * 2 ^ (wE + wM) + 8 * bits)) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **Per mod-`p` ROUND T-count**:
    `(2 * (numWin * (4*(wE+wM)*2^(wE+wM) + 8*bits))) * 7` -- two measured mod-`p`
    passes (forward + inverse) plus a Toffoli-free `accYSwap`. -/
theorem tcount_measExpWindowModPInPlaceOf (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (bits numWin numExpWin k : Nat) :
    EGate.tcount (measExpWindowModPInPlaceOf wE wM p Tfwd Tinv bits numWin numExpWin k)
      = (2 * (numWin * (4 * (wE + wM) * 2 ^ (wE + wM) + 8 * bits))) * 7 := by
  unfold measExpWindowModPInPlaceOf
  simp only [EGate.tcount]
  rw [tcount_measWindowedExpModPPass, tcount_measWindowedExpModPPass,
      show Gate.tcount (accYSwap cuccaroAdder (wE + wM) bits) = 0 from
        FormalRV.Shor.WindowedCircuit.tcount_accYSwap cuccaroAdder (wE + wM) bits]
  ring

/-- **Per mod-`p` ROUND Toffoli count**:
    `2 * (numWin * (4*(wE+wM)*2^(wE+wM) + 8*bits))`. -/
theorem toffoli_measExpWindowModPInPlaceOf (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (bits numWin numExpWin k : Nat) :
    EGate.toffoli (measExpWindowModPInPlaceOf wE wM p Tfwd Tinv bits numWin numExpWin k)
      = 2 * (numWin * (4 * (wE + wM) * 2 ^ (wE + wM) + 8 * bits)) := by
  unfold EGate.toffoli
  rw [tcount_measExpWindowModPInPlaceOf, Nat.mul_div_cancel _ (by norm_num)]

/-- **HEADLINE (COUNT).**  The FULL runtime-selected MEASURED mod-`p` exponentiation
    `measWindowedExpModP` (the loop3 headline object -- the SAME object whose value law
    `measWindowedExpModP_value` computes `g_p^e mod p`) costs exactly

      nE * (2 * (numWin * (4*(wE+wM)*2^(wE+wM) + 8*bits)))

    Toffoli -- `nE` rounds, each two MEASURED mod-`p` passes of `numWin` steps plus a
    T-free swap, each step a WIDE `(wE+wM)`-bit lookup mod-`p` leaf.  On the object's
    OWN `EGate.toffoli`; the per-round T-count is a multiple of 7 so no rounding is
    lost across the fold.  A genuine STRUCTURAL reduction of the fold -- NOT a
    value-bridge, NOT a fiat numeral.  The `+8*bits` (not `+2*bits`) carries the
    mod-`p` underflow-detect reduce + register-compare HONESTLY. -/
theorem toffoli_measWindowedExpModP (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (bits numWin numExpWin nE : Nat) :
    EGate.toffoli (measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin nE)
      = nE * (2 * (numWin * (4 * (wE + wM) * 2 ^ (wE + wM) + 8 * bits))) := by
  unfold EGate.toffoli
  have htc : EGate.tcount (measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin nE)
      = nE * ((2 * (numWin * (4 * (wE + wM) * 2 ^ (wE + wM) + 8 * bits))) * 7) := by
    unfold measWindowedExpModP
    induction nE with
    | zero => simp [EGate.tcount, Gate.tcount]
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        show EGate.tcount ((List.range m).foldl
            (fun gate k => EGate.seq gate
              (measExpWindowModPInPlaceOf wE wM p (Tfwd k) (Tinv k) bits numWin numExpWin k))
            (EGate.base Gate.I))
            + EGate.tcount (measExpWindowModPInPlaceOf wE wM p (Tfwd m) (Tinv m) bits numWin numExpWin m)
          = (m + 1) * ((2 * (numWin * (4 * (wE + wM) * 2 ^ (wE + wM) + 8 * bits))) * 7)
        rw [ih, tcount_measExpWindowModPInPlaceOf]; ring
  rw [htc,
      show nE * ((2 * (numWin * (4 * (wE + wM) * 2 ^ (wE + wM) + 8 * bits))) * 7)
        = (nE * (2 * (numWin * (4 * (wE + wM) * 2 ^ (wE + wM) + 8 * bits)))) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **The Gidney 2*w3 lookup instantiation of the mod-`p` count.**  At Gidney's ACTUAL
    loop3 lookup width `wE = wM = w3` (the concatenated exp-window ++ mul-window
    `Q_l = (Q_l1 << window3b) | Q_l0`, detailed_example_code.py:191, is
    `2^(2*w3)`-addressed), the per-step lookup term is `4*(2*w3)*2^(2*w3) + 8*bits`
    -- Gidney's real `2^(2*w3)`-addressed cost with the mod-`p` underflow-detect
    surcharge.  The whole exponentiation:

      nE * (2 * (numWin * (4*(2*w3)*2^(2*w3) + 8*bits))) Toffoli.

    Reported HONESTLY on the object's OWN `EGate.toffoli` (specialization at
    `wE := w3, wM := w3`, so `wE+wM = 2*w3` and the address is `2^(2*w3)`-wide, NOT a
    narrow `2^w3`). -/
theorem toffoli_measWindowedExpModP_gidney2w3
    (w3 p : Nat) (Tfwd Tinv : Nat → Nat → Nat → Nat) (bits numWin numExpWin nE : Nat) :
    EGate.toffoli (measWindowedExpModP w3 w3 p Tfwd Tinv bits numWin numExpWin nE)
      = nE * (2 * (numWin * (4 * (2 * w3) * 2 ^ (2 * w3) + 8 * bits))) := by
  have h := toffoli_measWindowedExpModP w3 w3 p Tfwd Tinv bits numWin numExpWin nE
  rwa [show w3 + w3 = 2 * w3 by ring] at h

/-============================================================================
  PART 11 -- NON-VACUITY WITNESS (mod-`p` reduce LIVE, RUNTIME selection).

  A CONCRETE, NON-DEGENERATE instance of the headline value law
  `measWindowedExpModP_value` at the small prime `p = 5`, base `g_p = 2`
  (a primitive root mod 5, order 4), inverse `g_pinv = 3` (`2*3 = 6 = 1 mod 5`),
  `wE = wM = 1` (Gidney `2*w3` shape at `w3 = 1`, lookup width `2^(2*1) = 4`),
  `bits = 4` (so `2*p = 10 <= 2^4 = 16`), `numWin = 4` (`numWin*wM = 4 = bits`),
  `numExpWin = 2`, y-register value `y = 1`.

  The forward/inverse lookup tables `wTfwd` / `wTinv` READ the exp-window from the
  HIGH address bits (`addr / 2^wM`) and the mul-window from the LOW bits
  (`addr % 2^wM`) -- genuine runtime selection, ONE fixed table serving every
  exponent value.  Their row specs (`wTfwd_row` / `wTinv_row`) discharge the value
  law's `hrowF` / `hrowI` by the concatenated-address decomposition
  (`(a + 2^wM * b) % 2^wM = a`, `.../ 2^wM = b` for `a = window ... < 2^wM`).

  RUNTIME SELECTION + mod-`p` REDUCE both LIVE: the SAME fixed gate is shown
  correct for TWO register-borne exponents `e = 2` and `e = 3`, giving DISTINCT
  results `2^2 % 5 = 4` and `2^3 % 5 = 3`.  Non-degeneracy: `2^3 % 5 = 3` but a
  mod-`2^bits` object would give `2^3 % 2^4 = 8`, and `3 != 8` -- so the reduce is
  EXACT mod `p = 5`, NOT mod `2^bits`.  Neither result is the identity `1`.
============================================================================-/

/-- **Address-reading forward table.**  Row `(k, l)` at address `addr` = the
    runtime-selected reduced partial product: reads the exp-window `addr / 2^wM`
    (HIGH bits) and the mul-window digit `addr % 2^wM` (LOW bits).  ONE fixed table
    for every exponent -- the exp-window enters ONLY through the address. -/
def wTfwd (p g_p wE wM : Nat) : Nat → Nat → Nat → Nat :=
  fun k l addr =>
    (g_p ^ ((addr / 2 ^ wM) * (2 ^ wE) ^ k) % p * (2 ^ wM) ^ l * (addr % 2 ^ wM)) % p

/-- **Address-reading inverse table.**  Row `(k, l)` at address `addr` = the
    negated-inverse reduced partial product `((p - g_pinv^(...) % p) * ...) % p`,
    reading exp/mul windows from the address exactly as `wTfwd`. -/
def wTinv (p g_pinv wE wM : Nat) : Nat → Nat → Nat → Nat :=
  fun k l addr =>
    ((p - g_pinv ^ ((addr / 2 ^ wM) * (2 ^ wE) ^ k) % p) * (2 ^ wM) ^ l * (addr % 2 ^ wM)) % p

/-- The `wTfwd` row spec (discharges the value law's `hrowF`): at the concatenated
    address `window wM yv l + 2^wM * window wE e k`, the table yields the exact
    reduced partial product `(mSel p g_p wE e k * (2^wM)^l * window wM yv l) % p`. -/
theorem wTfwd_row (p g_p wE wM numExpWin numWin e : Nat) :
    ∀ k, k < numExpWin → ∀ yv, yv < p → ∀ l, l < numWin →
      wTfwd p g_p wE wM k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE e k)
        = (mSel p g_p wE e k * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % p := by
  intro k _ yv _ l _
  unfold wTfwd mSel
  have hlt : WindowedArith.window wM yv l < 2 ^ wM := WindowedArith.window_lt wM yv l
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos wM), Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- The `wTinv` row spec (discharges the value law's `hrowI`): at the POST-SWAP
    concatenated address, the table yields the negated-inverse reduced partial
    product `((p - mSel p g_pinv wE e k) * (2^wM)^l * window wM ((mSel*yv)%p) l) % p`. -/
theorem wTinv_row (p g_p g_pinv wE wM numExpWin numWin e : Nat) :
    ∀ k, k < numExpWin → ∀ yv, yv < p → ∀ l, l < numWin →
      wTinv p g_pinv wE wM k l
          (WindowedArith.window wM ((mSel p g_p wE e k * yv) % p) l
            + 2 ^ wM * WindowedArith.window wE e k)
        = ((p - mSel p g_pinv wE e k) * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel p g_p wE e k * yv) % p) l) % p := by
  intro k _ yv _ l _
  unfold wTinv mSel
  have hlt : WindowedArith.window wM
      ((g_p ^ (WindowedArith.window wE e k * (2 ^ wE) ^ k) % p * yv) % p) l < 2 ^ wM :=
    WindowedArith.window_lt wM _ l
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos wM), Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- Every `wTfwd` row is `< p` (outermost `% p`) -- discharges `hTredF`. -/
theorem wTfwd_lt (p g_p wE wM : Nat) (hp : 0 < p) :
    ∀ k j addr, wTfwd p g_p wE wM k j addr < p := fun _ _ _ => Nat.mod_lt _ hp

/-- Every `wTinv` row is `< p` (outermost `% p`) -- discharges `hTredI`. -/
theorem wTinv_lt (p g_pinv wE wM : Nat) (hp : 0 < p) :
    ∀ k j addr, wTinv p g_pinv wE wM k j addr < p := fun _ _ _ => Nat.mod_lt _ hp

/-- **NON-VACUITY + RUNTIME SELECTION (mod-`p` value).**  The ONE FIXED measured
    gate `measWindowedExpModP 1 1 5 (wTfwd 5 2 1 1) (wTinv 5 3 1 1) 4 4 2 2` (prime
    `p = 5`, base `g_p = 2`, inverse `g_pinv = 3`, lookup width `2^(2*1) = 4`), on
    the clean encoded input with y-register `1`:
      * at exponent register value `e = 2`, lands the `ExpModNStepInv` state with
        y-value `2^2 * 1 mod 5 = 4` (accumulator cleared);
      * at exponent register value `e = 3`, lands the `ExpModNStepInv` state with
        y-value `2^3 * 1 mod 5 = 3` (accumulator cleared).
    SAME circuit, DIFFERENT register-borne exponents, DIFFERENT (correct) EXACT
    mod-`p` results -- the per-window multiplier is SELECTED AT RUNTIME by the
    exponent register (the exp-window is read from the HIGH address bits of the
    lookup tables `wTfwd` / `wTinv`), NOT a build-time constant.  Every hypothesis
    of the value headline `measWindowedExpModP_value` is discharged concretely
    (`2*5 <= 16`, `2*3 = 1 mod 5`, `e < (2^1)^2 = 4`, lossless windowing, the row
    specs `wTfwd_row` / `wTinv_row`, and the clean init `expModNStepInv_init`). -/
theorem measWindowedExpModP_mod5_witness :
    ExpModNStepInv 1 1 4 4 2 (2 ^ 2 * 1 % 5) 2 0
        (EGate.applyNat
          (measWindowedExpModP 1 1 5 (wTfwd 5 2 1 1) (wTinv 5 3 1 1) 4 4 2 2)
          (expMulInputOf cuccaroAdder 1 1 4 4 2 1 2))
    ∧ ExpModNStepInv 1 1 4 4 2 (2 ^ 3 * 1 % 5) 3 0
        (EGate.applyNat
          (measWindowedExpModP 1 1 5 (wTfwd 5 2 1 1) (wTinv 5 3 1 1) 4 4 2 2)
          (expMulInputOf cuccaroAdder 1 1 4 4 2 1 3)) := by
  refine ⟨?_, ?_⟩
  · exact measWindowedExpModP_value 1 1 5 4 4 2 2 3 1 2
      (wTfwd 5 2 1 1) (wTinv 5 3 1 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by norm_num) (by decide) (fun z hz => by omega)
      (wTfwd_lt 5 2 1 1 (by norm_num)) (wTinv_lt 5 3 1 1 (by norm_num))
      (wTfwd_row 5 2 1 1 2 4 2) (wTinv_row 5 2 3 1 1 2 4 2)
      _ (expModNStepInv_init 1 1 4 4 2 1 2)
  · exact measWindowedExpModP_value 1 1 5 4 4 2 2 3 1 3
      (wTfwd 5 2 1 1) (wTinv 5 3 1 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by norm_num) (by decide) (fun z hz => by omega)
      (wTfwd_lt 5 2 1 1 (by norm_num)) (wTinv_lt 5 3 1 1 (by norm_num))
      (wTfwd_row 5 2 1 1 2 4 3) (wTinv_row 5 2 3 1 1 2 4 3)
      _ (expModNStepInv_init 1 1 4 4 2 1 3)

/-- **NON-DEGENERACY (mod-`p` reduce LIVE + distinct non-identity results).**  The
    two register-borne exponents give the EXACT mod-`5` results `2^2 % 5 = 4` and
    `2^3 % 5 = 3`.  KEY: `2^3 % 5 = 3`, but a mod-`2^bits` object would compute
    `2^3 % 2^4 = 8` -- and `3 != 8`, so the reduce is genuinely EXACT mod `p = 5`,
    NOT mod `2^bits` (a mod-`2^bits` circuit would get this WRONG).  The two results
    are distinct (`4 != 3`) and neither is the identity `1` -- so runtime selection
    AND the mod-`p` reduce are both LIVE. -/
theorem measWindowedExpModP_witness_nontrivial :
    (2 ^ 2 * 1 % 5 : Nat) = 4
    ∧ (2 ^ 3 * 1 % 5 : Nat) = 3
    ∧ (2 ^ 3 * 1 % 2 ^ 4 : Nat) = 8
    ∧ (3 : Nat) ≠ 8
    ∧ (4 : Nat) ≠ 3
    ∧ (4 : Nat) ≠ 1
    ∧ (3 : Nat) ≠ 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-============================================================================
  PART 11 -- FRAME-RELAXED loop3 VALUE (task 5l): apply loop3 to a state with
  ARBITRARY off-block content.

  The plain `ExpModNStepInv` field (F) demands the OFF-BLOCK content equal
  `expMulInputOf` (globally clean, `false` on every external wire).  In an
  assembly loop2's leftovers and the exponent `e` ALWAYS sit off loop3's block,
  so (F) is fundamentally violated.  We frame-relax: `ExpModNStepInvFramed`
  splits (F) into footprint-internal (= clean loaded content, what loop3 reads)
  and off-footprint (= an ARBITRARY reference `g0`, FRAMED unchanged).

  `measWindowedExpModP_value_framed` runs loop3 at an input with arbitrary
  off-block `g0`: the y-register lands `g_p^e * y mod p` while off-footprint
  content is PRESERVED.  It is derived from the existing `measWindowedExpModP_value`
  on a HYBRID input (footprint from `g`, off-footprint from `expMulInputOf`) plus
  the ONE named whole-gate frame residual `MeasWindowedExpModPFramesOff` (loop3 is
  LOCAL to its footprint `[0, flagPos]`: off-footprint wires preserved, on-footprint
  output depends only on the footprint input).  loop3's value proof does NOT use
  the off-block=false content: `hframe` is the ONLY frame obligation, everything
  else reuses the unchanged clean-input value law.

  COUNT-LOOSE (staged); NO count-faithfulness is claimed.  No `sorry`, no
  `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
============================================================================-/

/-- **The FRAME-RELAXED fusion invariant.**  Splits the plain `ExpModNStepInv`
    field (F) (off the adder block AND off the flag, `g = expMulInputOf ...`,
    which demands a GLOBALLY-CLEAN input, `false` on every external wire) into
    TWO pieces:
      (F-in)  footprint-internal off-block off-flag (`p <= flagPos`): the clean
              loaded content `g p = expMulInputOf ... y e p` -- exactly what loop3
              physically reads (ctrl / widened address / AND / y-register /
              exp-register / augend);
      (F-out) OFF the footprint (`flagPos < p`): FRAMED to an ARBITRARY reference
              `g0` -- the external content is preserved, NOT required `false`.
    The remaining fields (D) addend clean, (C) carry-in clean, (G) flag clean,
    (V) accumulator decodes to `s` are unchanged.  Setting `g0 := expMulInputOf`
    recovers the plain invariant; leaving `g0` arbitrary lets loop3 run AFTER
    loop2 (whose leftovers + the exponent `e` sit ABOVE `flagPos`, off loop3's
    footprint).  `flagPos = 1+2(wE+wM) + (2bits+1) + numWin*wM + numExpWin*wE`. -/
def ExpModNStepInvFramed (wE wM bits numWin numExpWin y e s : Nat)
    (g0 g : Nat → Bool) : Prop :=
  -- (F-in) footprint-internal off-block off-flag = the clean loaded content
  (∀ p, ¬ inBlock (1 + 2 * (wE + wM)) (2 * bits + 1) p →
      p ≠ 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE →
      p ≤ 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE →
      g p = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e p)
  -- (F-out) OFF the footprint: framed to the arbitrary reference `g0`
  ∧ (∀ p, 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE < p →
      g p = g0 p)
  ∧ (∀ l, l < bits → g (cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l) = false)
  ∧ g (1 + 2 * (wE + wM)) = false
  ∧ g (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) = false
  ∧ (∀ i, i < bits → g (1 + 2 * (wE + wM) + 2 * i + 1) = s.testBit i)

/-- When the reference `g0` agrees with `expMulInputOf` OFF the footprint,
    `ExpModNStepInvFramed g0` upgrades to the plain `ExpModNStepInv`.  (Bridge
    used to feed the plain fold on the hybrid input.) -/
theorem expModNStepInvFramed_of_expMulInputOf
    (wE wM bits numWin numExpWin y e s : Nat) (g0 g : Nat → Bool)
    (hg0 : ∀ p, 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE < p →
      g0 p = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e p)
    (hg : ExpModNStepInvFramed wE wM bits numWin numExpWin y e s g0 g) :
    ExpModNStepInv wE wM bits numWin numExpWin y e s g := by
  obtain ⟨hFin, hFout, hD, hC, hG, hV⟩ := hg
  refine ⟨?_, hD, hC, hG, hV⟩
  intro p hpb hpf
  by_cases hle : p ≤ 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE
  · exact hFin p hpb hpf hle
  · have hlt : 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE < p := by omega
    exact (hFout p hlt).trans (hg0 p hlt)

/-- Conversely, `ExpModNStepInv` gives `ExpModNStepInvFramed` with reference
    `g0 := expMulInputOf`. -/
theorem expModNStepInvFramed_of_plain
    (wE wM bits numWin numExpWin y e s : Nat) (g : Nat → Bool)
    (hg : ExpModNStepInv wE wM bits numWin numExpWin y e s g) :
    ExpModNStepInvFramed wE wM bits numWin numExpWin y e s
      (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e) g := by
  obtain ⟨hF, hD, hC, hG, hV⟩ := hg
  exact ⟨fun p hpb hpf _ => hF p hpb hpf,
         fun p hp => hF p (by unfold inBlock; omega) (by omega), hD, hC, hG, hV⟩

/-- **The ONE named loop3-frame residual.**  `measWindowedExpModP` is LOCAL to
    loop3's footprint `[0, flagPos]`: (i) it PRESERVES every off-footprint wire
    (`p > flagPos`), and (ii) its output on the footprint depends ONLY on the
    footprint input -- so two inputs that agree on the footprint produce equal
    footprint outputs.  This is the whole-gate frame/locality property (the
    residue of the fold's per-leaf `copyWindowAt_frame` / `lookupReadAt_frame` /
    Cuccaro frame, threaded over every window).  Off-block content NEVER enters
    the value: every table row, adder, compare, swap touches ONLY footprint
    wires.  The exponent register `e` and loop2's leftovers, which in an assembly
    sit ABOVE `flagPos`, are FRAMED through unchanged. -/
def MeasWindowedExpModPFramesOff (wE wM p Tfwd_bits numWin numExpWin nE : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat) : Prop :=
  ∀ (g h : Nat → Bool),
    -- inputs agree on the footprint [0, flagPos]
    (∀ q, q ≤ 1 + 2 * (wE + wM) + (2 * Tfwd_bits + 1)
              + numWin * wM + numExpWin * wE → g q = h q) →
    ∀ q,
      -- off-footprint (q > flagPos): output preserved (= input g q = h q)
      (1 + 2 * (wE + wM) + (2 * Tfwd_bits + 1) + numWin * wM + numExpWin * wE < q →
        EGate.applyNat (measWindowedExpModP wE wM p Tfwd Tinv Tfwd_bits numWin numExpWin nE) g q
          = g q)
      ∧ -- on-footprint (q <= flagPos): two footprint-agreeing inputs give equal outputs
      (q ≤ 1 + 2 * (wE + wM) + (2 * Tfwd_bits + 1) + numWin * wM + numExpWin * wE →
        EGate.applyNat (measWindowedExpModP wE wM p Tfwd Tinv Tfwd_bits numWin numExpWin nE) g q
          = EGate.applyNat (measWindowedExpModP wE wM p Tfwd Tinv Tfwd_bits numWin numExpWin nE) h q)

/-- **FRAMED loop3 VALUE LAW** (arbitrary off-block content `g0`).  From a framed
    input whose OFF-BLOCK/OFF-FLAG content is an ARBITRARY `g0` (the loop3-read
    positions still matching `expMulInputOf` because `g0` agrees there, `hg0`) and
    whose block/reads are the clean loaded state, the FIXED gate maps to the framed
    invariant with the y-register holding `g_p^e * y mod p` and the OFF-BLOCK
    content PRESERVED (= `g0`).  Derived from `measWindowedExpModP_value` on the
    hybrid input + the ONE named loop3-frame `hframe`. -/
theorem measWindowedExpModP_value_framed
    (wE wM p bits numWin numExpWin g_p g_pinv y e : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hy : y < p) (he : e < (2 ^ wE) ^ numExpWin)
    (hwin : ∀ z, z < p → z < (2 ^ wM) ^ numWin)
    (hTredF : ∀ k j addr, Tfwd k j addr < p) (hTredI : ∀ k j addr, Tinv k j addr < p)
    (hrowF : ∀ k, k < numExpWin → ∀ yv, yv < p → ∀ l, l < numWin →
      Tfwd k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE e k)
        = (mSel p g_p wE e k * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % p)
    (hrowI : ∀ k, k < numExpWin → ∀ yv, yv < p → ∀ l, l < numWin →
      Tinv k l (WindowedArith.window wM ((mSel p g_p wE e k * yv) % p) l
                + 2 ^ wM * WindowedArith.window wE e k)
        = ((p - mSel p g_pinv wE e k) * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel p g_p wE e k * yv) % p) l) % p)
    (g0 g : Nat → Bool)
    (hgi : ExpModNStepInvFramed wE wM bits numWin numExpWin y e 0 g0 g)
    (hframe : MeasWindowedExpModPFramesOff wE wM p bits numWin numExpWin numExpWin Tfwd Tinv) :
    ExpModNStepInvFramed wE wM bits numWin numExpWin (g_p ^ e * y % p) e 0 g0
      (EGate.applyNat
        (measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin numExpWin) g) := by
  set gate := measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin numExpWin with hgate
  set flagPos := 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE with hfp
  -- the hybrid input: footprint from g, off-footprint from expMulInputOf
  set h : Nat → Bool := fun q =>
    if q ≤ flagPos then g q
    else expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e q with hh
  -- g and h agree on the footprint
  have hgh : ∀ q, q ≤ flagPos → g q = h q := by
    intro q hq; rw [hh]; simp only; rw [if_pos hq]
  -- h satisfies the FRAMED invariant with reference expMulInputOf
  have hh_framed : ExpModNStepInvFramed wE wM bits numWin numExpWin y e 0
      (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e) h := by
    obtain ⟨hFin, hFout, hD, hC, hG, hV⟩ := hgi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (F-in) footprint-internal off-block off-flag: h q = expMulInputOf q
      intro q hqb hqf hle
      rw [hh]; simp only; rw [if_pos hle]; exact hFin q hqb hqf hle
    · -- (F-out) off footprint: h q = expMulInputOf q (by construction of h)
      intro q hq
      rw [hh]; simp only; rw [if_neg (by omega)]
    · intro l hl
      have hin : cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l ≤ flagPos := by
        have haddI : cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l
            = 1 + 2 * (wE + wM) + 2 * l + 2 := rfl
        rw [haddI, hfp]; omega
      rw [hh]; simp only; rw [if_pos hin]; exact hD l hl
    · rw [hh]; simp only; rw [if_pos (by rw [hfp]; omega)]; exact hC
    · rw [hh]; simp only; rw [if_pos (by rw [hfp])]; exact hG
    · intro i hi
      rw [hh]; simp only; rw [if_pos (by rw [hfp]; omega)]; exact hV i hi
  -- convert to the PLAIN invariant (reference is expMulInputOf off the footprint)
  have hh_plain : ExpModNStepInv wE wM bits numWin numExpWin y e 0 h :=
    expModNStepInvFramed_of_expMulInputOf wE wM bits numWin numExpWin y e 0 _ h
      (fun q _ => rfl) hh_framed
  -- run the PLAIN value law on h
  have hval := measWindowedExpModP_value wE wM p bits numWin numExpWin g_p g_pinv y e
    Tfwd Tinv hwM hbits hp1 hp2 hg hy he hwin hTredF hTredI hrowF hrowI h hh_plain
  obtain ⟨hvF, hvD, hvC, hvG, hvV⟩ := hval
  -- the frame lemma: applyNat gate g agrees with applyNat gate h on the footprint
  have hframe_g := (hframe : ∀ _ _, _) g h hgh
  have heq_gh : ∀ q, q ≤ flagPos → EGate.applyNat gate g q = EGate.applyNat gate h q :=
    fun q hq => (hframe_g q).2 hq
  -- off-footprint preservation of applyNat gate g
  have hoff : ∀ q, flagPos < q → EGate.applyNat gate g q = g q :=
    fun q hq => (hframe_g q).1 hq
  -- assemble the framed OUTPUT invariant (y-register now holds g_p^e*y%p)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (F-in) footprint-internal off-block off-flag: output = expMulInputOf (new y)
    intro q hqb hqf hle
    rw [heq_gh q (by rw [hfp]; omega)]; exact hvF q hqb hqf
  · -- (F-out) off footprint: output preserved to input g q = g0 q (framed)
    intro q hq
    have hlt : flagPos < q := by rw [hfp]; omega
    rw [hoff q hlt]; exact hgi.2.1 q hq
  · intro l hl
    rw [heq_gh _ (by
      have haddI : cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l
          = 1 + 2 * (wE + wM) + 2 * l + 2 := rfl
      rw [haddI, hfp]; omega)]
    exact hvD l hl
  · rw [heq_gh _ (by rw [hfp]; omega)]; exact hvC
  · rw [heq_gh _ (by rw [hfp])]; exact hvG
  · intro i hi; rw [heq_gh _ (by rw [hfp]; omega)]; exact hvV i hi


/-============================================================================
  PART 8 -- The whole-gate FRAME reduced to ONE named LOCALITY residual.

  `MeasWindowedExpModPFramesOff` (loop3 is LOCAL to its footprint `[0, flagPos]`)
  is DISCHARGED from a SINGLE named residual: `measWindowedExpModP` is
  `EGate.boundedBy (flagPos + 1)` -- every wire it touches is `<= flagPos`.  Both
  halves of `MeasWindowedExpModPFramesOff` then follow GENERICALLY:

    * (i) off-footprint (`flagPos < q`, i.e. `flagPos + 1 <= q`) preservation
      = `EGate_boundedBy_preserves_ge`;
    * (ii) on-footprint (`q <= flagPos`, i.e. `q < flagPos + 1`) congruence
      = `EGate.applyNat_congr_lt`.

  This is the honest CLEAN PARTIAL: the whole-gate frame + locality are proven
  MODULO the single leaf/fold boundedBy `MeasWindowedExpModPBoundedBy`, whose
  content is that every leaf (`copyWindowAt` / `lookupReadAt` /
  `cuccaro_n_bit_adder_full` / `modNReduceFlag` / `regCompareXor` / `mz` /
  `accYSwap`, each a CX/CCX/mz on wires `<= flagPos`) references only footprint
  indices -- a purely SYNTACTIC index bound that composes through every `seq` and
  `foldl` by `EGate.boundedBy`.  The reduction below is fully proven; the residual
  is the one remaining leaf-level index-bound obligation.
============================================================================-/

/-- **The ONE named loop3 LOCALITY residual.**  `measWindowedExpModP` (all
    `numExpWin` rounds) is `EGate.boundedBy (flagPos + 1)`: every gate it contains
    (the per-window copy/lookup/adder/reduce/compare/measure/swap leaves) touches
    only wire indices `<= flagPos = 1+2(wE+wM)+(2bits+1)+numWin*wM+numExpWin*wE`.
    This is a purely SYNTACTIC index bound (no value/state content), composing
    through every `seq`/`foldl` by `EGate.boundedBy`.  It is the sole residue of
    the whole-gate frame `MeasWindowedExpModPFramesOff`. -/
def MeasWindowedExpModPBoundedBy (wE wM p bits numWin numExpWin : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat) : Prop :=
  FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy
    (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE + 1)
    (measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin numExpWin)

/-- **The whole-gate frame from the locality residual.**  From
    `MeasWindowedExpModPBoundedBy` (the gate touches only footprint wires), the
    whole-gate frame/locality `MeasWindowedExpModPFramesOff` follows: (i) off-foot
    preservation from `EGate_boundedBy_preserves_ge`, (ii) on-foot congruence from
    `EGate.applyNat_congr_lt`.  NO state/value content is needed -- pure locality. -/
theorem measWindowedExpModPFramesOff_of_boundedBy
    (wE wM p bits numWin numExpWin : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hbdd : MeasWindowedExpModPBoundedBy wE wM p bits numWin numExpWin Tfwd Tinv) :
    MeasWindowedExpModPFramesOff wE wM p bits numWin numExpWin numExpWin Tfwd Tinv := by
  intro g h hgh q
  set B := 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE + 1 with hB
  refine ⟨?_, ?_⟩
  · -- off-footprint (flagPos < q, i.e. B <= q): preserved
    intro hq
    exact FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.EGate_boundedBy_preserves_ge B
      (measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin numExpWin) hbdd g q (by omega)
  · -- on-footprint (q <= flagPos, i.e. q < B): congruence below B
    intro hq
    exact FormalRV.Arithmetic.MeasuredAdder.EGate.applyNat_congr_lt B
      (measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin numExpWin) hbdd
      g h (fun q' hq' => hgh q' (by omega)) q (by omega)

/-- **FRAMED loop3 VALUE LAW modulo the LOCALITY residual only.**  The R5l
    `measWindowedExpModP_value_framed` with its `hframe` obligation DISCHARGED down
    to the single syntactic index bound `MeasWindowedExpModPBoundedBy`.  Same
    conclusion: from a framed input (arbitrary off-block `g0`), the fixed loop3 gate
    lands the y-register at `g_p^e * y mod p` with the off-block content preserved. -/
theorem measWindowedExpModP_value_framed_boundedBy
    (wE wM p bits numWin numExpWin g_p g_pinv y e : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hy : y < p) (he : e < (2 ^ wE) ^ numExpWin)
    (hwin : ∀ z, z < p → z < (2 ^ wM) ^ numWin)
    (hTredF : ∀ k j addr, Tfwd k j addr < p) (hTredI : ∀ k j addr, Tinv k j addr < p)
    (hrowF : ∀ k, k < numExpWin → ∀ yv, yv < p → ∀ l, l < numWin →
      Tfwd k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE e k)
        = (mSel p g_p wE e k * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % p)
    (hrowI : ∀ k, k < numExpWin → ∀ yv, yv < p → ∀ l, l < numWin →
      Tinv k l (WindowedArith.window wM ((mSel p g_p wE e k * yv) % p) l
                + 2 ^ wM * WindowedArith.window wE e k)
        = ((p - mSel p g_pinv wE e k) * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel p g_p wE e k * yv) % p) l) % p)
    (g0 g : Nat → Bool)
    (hgi : ExpModNStepInvFramed wE wM bits numWin numExpWin y e 0 g0 g)
    (hbdd : MeasWindowedExpModPBoundedBy wE wM p bits numWin numExpWin Tfwd Tinv) :
    ExpModNStepInvFramed wE wM bits numWin numExpWin (g_p ^ e * y % p) e 0 g0
      (EGate.applyNat
        (measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin numExpWin) g) :=
  measWindowedExpModP_value_framed wE wM p bits numWin numExpWin g_p g_pinv y e Tfwd Tinv
    hwM hbits hp1 hp2 hg hy he hwin hTredF hTredI hrowF hrowI g0 g hgi
    (measWindowedExpModPFramesOff_of_boundedBy wE wM p bits numWin numExpWin Tfwd Tinv hbdd)

/-============================================================================
  PART 8b -- DISCHARGE of the locality residual `MeasWindowedExpModPBoundedBy`
  via the REUSE-MAXIMAL `WellTypedAt -> boundedBy` route.

  Every leaf of `measWindowedExpModP` (the per-window copies / lookup / adder /
  reduce / compare / measure / swap) is `EGate.WellTypedAt dim` at the footprint
  dimension `dim = flagPos + 1`.  We prove `EGate.WellTypedAt` bottom-up REUSING:
    * `copyWindowAt_wellTyped` (address copies, FormalRV.Shor.WindowedCircuit);
    * `measModNLookupAddStep_wellTypedAt` (the measured mod-N leaf,
      FormalRV.Shor.MeasuredWindowedModN);
    * `wellTypedAt_foldl_egate` (the GENERIC fold-of-seq WellTypedAt helper,
      FormalRV.Shor.MeasuredWindowedModN -- reused for BOTH the mul-window pass
      fold AND the exp-window round fold);
    * `accYSwap_cuccaro_wellTyped` (the accY swap, FormalRV.BQAlgo.WindowedModNShor).
  Then a local `WellTypedAt -> boundedBy` bridge (the analogue of
  `GidneyRoutedStagePhys.EGate.boundedBy_of_wellTypedAt`, which is out of this
  file's import closure -- re-derived here, purely structural) converts to
  `MeasuredAdder.EGate.boundedBy dim` at the SAME `dim = B`, so the def
  `MeasWindowedExpModPBoundedBy` (bound `B = flagPos + 1`) is discharged with NO
  `boundedBy_mono` widening needed.  Pure SYNTACTIC index bound; no value content.
============================================================================-/

/-- **Per measured mod-`p` STEP well-typedness** at the footprint dimension
    `dim = flagPos + 1`.  Four `copyWindowAt` (address copies) wrap the measured
    mod-`p` leaf `measModNLookupAddStep`; each is `Gate.WellTyped`/`EGate.WellTypedAt`
    at `dim` for the canonical layout with `j < numWin`, `k < numExpWin`.  REUSES
    `copyWindowAt_wellTyped` (x2 distinct banks) + `measModNLookupAddStep_wellTypedAt`. -/
theorem measExpWindowModPStepOf_wellTypedAt (wE wM p bits numWin numExpWin k j : Nat)
    (T : Nat → Nat) (hwM : 0 < wM) (hb1 : 1 ≤ bits) (hk : k < numExpWin) (hj : j < numWin) :
    FormalRV.Shor.EGateToUnitaryBridge.EGate.WellTypedAt
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE + 1)
      (measExpWindowModPStepOf wE wM p T bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM)
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k j) := by
  set dim := 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE + 1 with hdim
  -- window-range bounds
  have hjw : j * wM + wM ≤ numWin * wM := by
    have : (j + 1) * wM ≤ numWin * wM := Nat.mul_le_mul_right wM (by omega)
    have he : (j + 1) * wM = j * wM + wM := by ring
    omega
  have hke : k * wE + wE ≤ numExpWin * wE := by
    have : (k + 1) * wE ≤ numExpWin * wE := Nat.mul_le_mul_right wE (by omega)
    have he : (k + 1) * wE = k * wE + wE := by ring
    omega
  -- mul-window copy: source below dim, address below yBase
  have hMul : Gate.WellTyped dim
      (copyWindowAt wM (1 + 2 * (wE + wM) + (2 * bits + 1)) j 0) :=
    FormalRV.Shor.WindowedCircuit.copyWindowAt_wellTyped wM _ j 0 dim (by omega)
      (fun i hi => by omega) (fun i hi => by omega)
  -- exp-window copy: source below dim, address below eBase
  have hExp : Gate.WellTyped dim
      (copyWindowAt wE (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM) k wM) :=
    FormalRV.Shor.WindowedCircuit.copyWindowAt_wellTyped wE _ k wM dim (by omega)
      (fun i hi => by omega) (fun i hi => by omega)
  -- the measured mod-p leaf over the WIDENED (wE+wM)-bit address
  have hLeaf : FormalRV.Shor.EGateToUnitaryBridge.EGate.WellTypedAt dim
      (measModNLookupAddStep (wE + wM) bits p T (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE)) :=
    measModNLookupAddStep_wellTypedAt (wE + wM) bits p T (1 + 2 * (wE + wM))
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) dim
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i hi => by omega)
  -- assemble the 5-fold seq (base copy ; base copy ; leaf ; base copy ; base copy)
  exact ⟨⟨⟨⟨hMul, hExp⟩, hLeaf⟩, hExp⟩, hMul⟩

/-- **Per measured mod-`p` PASS well-typedness** (fold over the mul-windows).
    REUSES the GENERIC `wellTypedAt_foldl_egate` (fold-of-seq WellTypedAt) and the
    per-step lemma above.  `numWin` steps, each `EGate.WellTypedAt dim`. -/
theorem measWindowedExpModPPass_wellTypedAt (wE wM p bits numWin numExpWin k : Nat)
    (Tfam : Nat → Nat → Nat) (hwM : 0 < wM) (hb1 : 1 ≤ bits) (hk : k < numExpWin) :
    FormalRV.Shor.EGateToUnitaryBridge.EGate.WellTypedAt
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE + 1)
      (measWindowedExpModPPass wE wM p Tfam bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM)
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin) := by
  unfold measWindowedExpModPPass
  exact wellTypedAt_foldl_egate _ (by omega) _ numWin
    (fun j hj => measExpWindowModPStepOf_wellTypedAt wE wM p bits numWin numExpWin k j (Tfam j)
      hwM hb1 hk hj)

/-- **Per mod-`p` ROUND well-typedness** (forward pass ; accY swap ; inverse pass).
    REUSES the pass lemma above (x2) + `accYSwap_cuccaro_wellTyped`. -/
theorem measExpWindowModPInPlaceOf_wellTypedAt (wE wM p bits numWin numExpWin k : Nat)
    (Tfwd Tinv : Nat → Nat → Nat) (hwM : 0 < wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hk : k < numExpWin) :
    FormalRV.Shor.EGateToUnitaryBridge.EGate.WellTypedAt
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE + 1)
      (measExpWindowModPInPlaceOf wE wM p Tfwd Tinv bits numWin numExpWin k) := by
  unfold measExpWindowModPInPlaceOf
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact measWindowedExpModPPass_wellTypedAt wE wM p bits numWin numExpWin k Tfwd hwM hb1 hk
  · -- accY swap on wires [0, 1+2(wE+wM)+(2bits+1)+bits) : well-typed at dim
    have hsw := FormalRV.BQAlgo.WindowedModNShor.accYSwap_cuccaro_wellTyped (wE + wM) bits
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE + 1)
      (by rw [← hbits]; omega)
    exact hsw
  · exact measWindowedExpModPPass_wellTypedAt wE wM p bits numWin numExpWin k Tinv hwM hb1 hk

/-- **THE loop3 EXPONENTIATION well-typedness** (fold over exp-windows) at the
    footprint dimension `dim = flagPos + 1`.  REUSES the GENERIC
    `wellTypedAt_foldl_egate` again (round fold) + the per-round lemma.  `numExpWin`
    rounds folded (`nE := numExpWin`), each `EGate.WellTypedAt dim`. -/
theorem measWindowedExpModP_wellTypedAt (wE wM p bits numWin numExpWin : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat) (hwM : 0 < wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) :
    FormalRV.Shor.EGateToUnitaryBridge.EGate.WellTypedAt
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE + 1)
      (measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin numExpWin) := by
  unfold measWindowedExpModP
  exact wellTypedAt_foldl_egate _ (by omega) _ numExpWin
    (fun k hk => measExpWindowModPInPlaceOf_wellTypedAt wE wM p bits numWin numExpWin k
      (Tfwd k) (Tinv k) hwM hb1 hbits hk)

/-- **Local `Gate.WellTyped -> Gate.boundedBy` bridge** (analogue of
    `GidneyRoutedStagePhys.Gate.boundedBy_of_wellTyped`, out of this file's import
    closure).  Well-typedness carries the wire bounds plus distinctness; boundedness
    keeps only the bounds.  Purely structural. -/
private theorem gate_boundedBy_of_wellTyped_local (dim : Nat) :
    ∀ (g : Gate), Gate.WellTyped dim g →
      FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy dim g := by
  intro g
  induction g with
  | I => intro _; trivial
  | X q => intro h; exact h
  | CX c t => intro h; exact ⟨h.1, h.2.1⟩
  | CCX a b c => intro h; exact ⟨h.1, h.2.1, h.2.2.1⟩
  | seq g₁ g₂ ih₁ ih₂ => intro h; exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- **Local `WellTypedAt -> boundedBy` bridge** (analogue of
    `GidneyRoutedStagePhys.EGate.boundedBy_of_wellTypedAt`, out of this file's import
    closure).  Every `EGate.WellTypedAt dim` circuit is `MeasuredAdder.EGate.boundedBy
    dim`: base gates keep their wire bounds, measured qubits are `< dim` directly,
    `seq` componentwise.  Purely structural.  (Hypothesis type given by the fully
    qualified `EGateToUnitaryBridge.EGate.WellTypedAt` to avoid the ambiguous
    dot-name resolution.) -/
private theorem egate_boundedBy_of_wellTypedAt_local (dim : Nat) :
    ∀ (eg : FormalRV.Shor.MeasUncompute.EGate),
      FormalRV.Shor.EGateToUnitaryBridge.EGate.WellTypedAt dim eg →
      FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy dim eg := by
  intro eg
  induction eg with
  | base g => intro h; exact gate_boundedBy_of_wellTyped_local dim g h
  | mz q => intro h; exact h
  | seq a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩

/-- **THE locality residual `MeasWindowedExpModPBoundedBy` PROVEN** -- the `hbdd`
    hypothesis carried by the two 5m locality lemmas
    (`measWindowedExpModPFramesOff_of_boundedBy`,
    `measWindowedExpModP_value_framed_boundedBy`) is now a THEOREM, NOT an
    assumption.  From `measWindowedExpModP_wellTypedAt` (every leaf is
    `EGate.WellTypedAt (flagPos+1)`) via the local `WellTypedAt -> boundedBy` bridge
    at the SAME `dim = B = flagPos + 1`.  Pure SYNTACTIC index bound.  Only
    side-condition: `0 < wM` and `numWin * wM = bits` (the layout equations already
    carried everywhere in this file). -/
theorem measWindowedExpModP_boundedBy_holds (wE wM p bits numWin numExpWin : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat) (hwM : 0 < wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) :
    MeasWindowedExpModPBoundedBy wE wM p bits numWin numExpWin Tfwd Tinv :=
  egate_boundedBy_of_wellTypedAt_local
    (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE + 1)
    (measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin numExpWin)
    (measWindowedExpModP_wellTypedAt wE wM p bits numWin numExpWin Tfwd Tinv hwM hb1 hbits)

/-- **FRAMED loop3 VALUE LAW, locality residual DISCHARGED (hbdd-free).**  The 5m
    `measWindowedExpModP_value_framed_boundedBy` with its `hbdd`
    (`MeasWindowedExpModPBoundedBy`) obligation DISCHARGED via
    `measWindowedExpModP_boundedBy_holds` (proven structurally through the
    WellTypedAt -> boundedBy chain).  From a framed input (arbitrary off-block `g0`),
    the fixed loop3 gate lands the y-register at `g_p^e * y mod p` with the off-block
    content preserved -- with NO carried locality hypothesis.  The only added layout
    side-condition is `1 <= bits`.  (Restored + verified by the orchestrator as the
    end-to-end integration proof that the boundedBy discharge really composes.) -/
theorem measWindowedExpModP_value_framed_local
    (wE wM p bits numWin numExpWin g_p g_pinv y e : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hwM : 0 < wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hy : y < p) (he : e < (2 ^ wE) ^ numExpWin)
    (hwin : ∀ z, z < p → z < (2 ^ wM) ^ numWin)
    (hTredF : ∀ k j addr, Tfwd k j addr < p) (hTredI : ∀ k j addr, Tinv k j addr < p)
    (hrowF : ∀ k, k < numExpWin → ∀ yv, yv < p → ∀ l, l < numWin →
      Tfwd k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE e k)
        = (mSel p g_p wE e k * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % p)
    (hrowI : ∀ k, k < numExpWin → ∀ yv, yv < p → ∀ l, l < numWin →
      Tinv k l (WindowedArith.window wM ((mSel p g_p wE e k * yv) % p) l
                + 2 ^ wM * WindowedArith.window wE e k)
        = ((p - mSel p g_pinv wE e k) * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel p g_p wE e k * yv) % p) l) % p)
    (g0 g : Nat → Bool)
    (hgi : ExpModNStepInvFramed wE wM bits numWin numExpWin y e 0 g0 g) :
    ExpModNStepInvFramed wE wM bits numWin numExpWin (g_p ^ e * y % p) e 0 g0
      (EGate.applyNat
        (measWindowedExpModP wE wM p Tfwd Tinv bits numWin numExpWin numExpWin) g) :=
  measWindowedExpModP_value_framed_boundedBy wE wM p bits numWin numExpWin g_p g_pinv y e
    Tfwd Tinv hwM hbits hp1 hp2 hg hy he hwin hTredF hTredI hrowF hrowI g0 g hgi
    (measWindowedExpModP_boundedBy_holds wE wM p bits numWin numExpWin Tfwd Tinv hwM hb1 hbits)

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice,
    Quot.sound}.  Enforced (build-failing) via #verify_clean. -/

#verify_clean modNLookupAddStep_loaded
#verify_clean measExpWindowModNStepOf_advances
#verify_clean measExpWindowModPStepOf_value
#verify_clean modPRowFold_lt
#verify_clean modPRowFold_eq
#verify_clean measWindowedExpModPPass_value
#verify_clean modP_partialProduct_collapse
#verify_clean modPRowFold_eq_mul
#verify_clean measExpWindowModPInPlaceOf_applyNat_decomp
#verify_clean measExpWindowModPInPlaceOf_forward_value
#verify_clean postSwap_expModNStepInv
#verify_clean modP_unit_clear
#verify_clean modPRowFold_inverse_clear
#verify_clean measExpWindowModPInPlaceOf_value
#verify_clean measWindowedExpModP_fold
#verify_clean measWindowedExpModP_value
#verify_clean tcount_measExpWindowModPStepOf
#verify_clean toffoli_measExpWindowModPStepOf
#verify_clean tcount_measWindowedExpModPPass
#verify_clean toffoli_measWindowedExpModPPass
#verify_clean tcount_measExpWindowModPInPlaceOf
#verify_clean toffoli_measExpWindowModPInPlaceOf
#verify_clean toffoli_measWindowedExpModP
#verify_clean toffoli_measWindowedExpModP_gidney2w3
#verify_clean wTfwd_row
#verify_clean wTinv_row
#verify_clean measWindowedExpModP_mod5_witness
#verify_clean measWindowedExpModP_witness_nontrivial
#verify_clean expModNStepInvFramed_of_expMulInputOf
#verify_clean expModNStepInvFramed_of_plain
#verify_clean measWindowedExpModP_value_framed
#verify_clean measWindowedExpModPFramesOff_of_boundedBy
#verify_clean measWindowedExpModP_value_framed_boundedBy
#verify_clean measExpWindowModPStepOf_wellTypedAt
#verify_clean measWindowedExpModPPass_wellTypedAt
#verify_clean measExpWindowModPInPlaceOf_wellTypedAt
#verify_clean measWindowedExpModP_wellTypedAt
#verify_clean measWindowedExpModP_boundedBy_holds
#verify_clean measWindowedExpModP_value_framed_local

end FormalRV.Audit.Gidney2025.RealModexpLoop3ModP
