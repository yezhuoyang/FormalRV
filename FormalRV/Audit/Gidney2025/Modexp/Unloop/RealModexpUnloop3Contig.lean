/-
  FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917), unloop3 -- the UNCOMPUTE of the per-prime
  residue register `Q_residue`, enabling per-prime register reuse.  It is the
  PAPER-FAITHFUL reverse of loop3 (detailed_example_code.py:250 = an explicit
  un-multiply via inverse tables + measured uncompute).

  ## The obstruction and its resolution (mirroring `ModExpAtUnmul`)

  Unlike loop2 (a plain reversible `Gate`, so `unloop2 := reverse(loop2)` applies
  directly -- see `RealModexpUnloop2Contig`), loop3 `rowLoop3QuantumModPE` is a
  MEASURED `EGate`: its inner mod-p lookup-add `measModNLookupAddStep` contains two
  `EGate.mz` addend-word clears (`MeasuredWindowedModN.lean:51`).  A measured gate
  is NOT Boolean-reversible, so `Gate.reverse` does not apply to it.

  The FAITHFUL uncompute mirrors the repo's OWN precedent `ModExpAtUnmul.lean`:
  replace each measured `mz`-clear by a REVERSIBLE second-read (Bennett uncompute),
  yielding a fully-reversible pure `Gate` TWIN that AGREES with the measured loop3
  on clean-scratch inputs, then set `unloop3 := Gate.reverse(twin)` and cancel via
  `applyNat_reverse_cancel`.  The repo ALREADY provides the reversible twin of the
  measured inner step: `WindowedCircuit.modNLookupAddStep` is `measModNLookupAddStep`
  with the two `mzList` clears replaced by full reversible re-reads, and the
  agreement is `MeasuredWindowedModN.measModNLookupAddStep_applyNat_eq` -- THE
  bridge (the measured step's `applyNat` = the reversible `modNLookupAddStep` on
  clean ancillas).  So the reversible loop3 twin is loop3's EGate hierarchy with
  every `measModNLookupAddStep` replaced by `modNLookupAddStep` and every
  `EGate.base h` replaced by the pure `Gate` `h`.

  ## What THIS file delivers

    * `rowLoop3Rev ...` -- the reversible-Gate twin of loop3 (`rowLoop3QuantumModPE`),
      a pure `Gate` (no `EGate.mz`), threading `modNLookupAddStep` through
      copy/step/pass/round/fold.
    * `measExpWindowModNStepOfRev_agrees` -- the STEP-level agreement: the reversible
      twin step has the same `Gate.applyNat` action as the measured
      `measExpWindowModNStepOf`'s `EGate.applyNat`, on any `ExpModNStepInvE` state
      (via `measModNLookupAddStep_applyNat_eq` on the loaded address state).
    * `measWindowedExpModPPassRev_agrees` / `measExpWindowModPInPlaceOfERev_agrees`
      / `measWindowedExpModPERev_agrees` -- the fold transports, carrying BOTH the
      `ExpModNStepInvE` invariant (from the proven measured value chain) and the
      per-level agreement.
    * `rowLoop3Rev_agrees` -- MILESTONE 1: `EGate.applyNat (rowLoop3QuantumModPE ...)`
      = `Gate.applyNat (rowLoop3Rev ...)` on the clean `ExpModNStepInvE` input.
    * `rowLoop3Rev_wellTyped` -- the twin is `Gate.WellTyped` at a covering dimension.
    * `unloop3Contig := Gate.reverse (rowLoop3Rev ...)`.
    * `unloop3Contig_restores` -- HEADLINE: `unloop3 (rowLoop3Rev f) = f` for every
      `f`, via `applyNat_reverse_cancel`.
    * `loop3_unloop3_residue_restored` -- the payoff on the clean input: running the
      MEASURED loop3 then unloop3 restores the clean state (Q_residue cleared, the
      exponent register `Q_dlog` and y-register back to their pre-loop3 values), via
      `rowLoop3Rev_agrees`.  So Q_residue is REUSABLE for the next prime.
    * `unloop3Contig_restores_witness` -- a concrete theorem-instance non-vacuity.

  ## Numerical confidence (established elsewhere)

  The validated paper simulator confirms unloop3 restores `Q_residue` to its start
  (thread-dump: unloop3 -> Q_residue cleared, dlog_restored).  So the SEMANTIC
  (uncompute the residue for reuse) is validated; this file is the Lean construction.

  ## Reuse

  `Gate.reverse` + `applyNat_reverse_cancel` (`GateReversible`), `reverse_wellTyped`
  (`GatePerm`), `measModNLookupAddStep_applyNat_eq` (`MeasuredWindowedModN`), the
  `ExpModNStepInvE` invariant + value chain (`RealModexpLoop3EBase`), and the
  `ModExpAtUnmul` reversible-twin PATTERN.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  NOT wired into any aggregate root.  ASCII-only comments.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3EBase
import FormalRV.Shor.GidneyInPlace.Gate.Def.GateReversible
import FormalRV.Shor.GidneyInPlace.Gate.Def.GatePerm

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredWindowedModN
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.RealModexpLoop3Windowed (mSel)
open FormalRV.BQAlgo.WindowedModNShor (accYSwap_cuccaro_wellTyped)
open FormalRV.Shor.GidneyInPlace.GateReversible (Gate.reverse applyNat_reverse_cancel)
open FormalRV.Shor.GidneyInPlace.GatePerm (reverse_wellTyped)

/-============================================================================
  PART 1 -- The reversible-Gate TWIN of loop3, mirroring the EGate hierarchy.

  Every leaf `EGate.base h` becomes the pure `Gate` `h`; the single MEASURED leaf
  `measModNLookupAddStep` becomes the reversible `modNLookupAddStep` (its own twin,
  already in `WindowedModN/Step.lean`); every `EGate.seq a b` becomes `Gate.seq`.
============================================================================-/

/-- **Reversible twin of `measExpWindowModNStepOf`** -- a pure `Gate`.  The four
    `copyWindowAt` gates are unchanged (they were already reversible `EGate.base`);
    the MEASURED `measModNLookupAddStep` is replaced by its reversible twin
    `modNLookupAddStep` (`WindowedModN/Step.lean:22`). -/
def measExpWindowModNStepOfRev (wE wM bits N : Nat) (T : Nat → Nat)
    (q_start yBase eBase flagPos k j : Nat) : Gate :=
  Gate.seq (Gate.seq (Gate.seq (Gate.seq
    (copyWindowAt wM yBase j 0)
    (copyWindowAt wE eBase k wM))
    (modNLookupAddStep (wE + wM) bits N T q_start flagPos))
    (copyWindowAt wE eBase k wM))
    (copyWindowAt wM yBase j 0)

/-- Reversible twin of `measExpWindowModPStepOf` (= the mod-`p` step at `N := p`). -/
def measExpWindowModPStepOfRev (wE wM p : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase flagPos k j : Nat) : Gate :=
  measExpWindowModNStepOfRev wE wM bits p T q_start yBase eBase flagPos k j

/-- Reversible twin of `measWindowedExpModPPass` (the mul-window fold). -/
def measWindowedExpModPPassRev (wE wM p : Nat) (Tfam : Nat → Nat → Nat)
    (bits q_start yBase eBase flagPos k numWin : Nat) : Gate :=
  (List.range numWin).foldl
    (fun g j => Gate.seq g
      (measExpWindowModPStepOfRev wE wM p (Tfam j) bits q_start yBase eBase flagPos k j))
    Gate.I

/-- Reversible twin of `measExpWindowModPInPlaceOfE` (forward pass ; accY swap ;
    inverse pass), reading the exponent at the EXTERNAL base `eBase`. -/
def measExpWindowModPInPlaceOfERev (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (bits numWin numExpWin eBase k : Nat) : Gate :=
  Gate.seq
    (Gate.seq
      (measWindowedExpModPPassRev wE wM p Tfwd bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        eBase
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)
      (accYSwap cuccaroAdder (wE + wM) bits))
    (measWindowedExpModPPassRev wE wM p Tinv bits (1 + 2 * (wE + wM))
      (1 + 2 * (wE + wM) + (2 * bits + 1))
      eBase
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)

/-- Reversible twin of `measWindowedExpModPE` (the outer exponentiation fold). -/
def measWindowedExpModPERev (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (bits numWin numExpWin eBase nE : Nat) : Gate :=
  (List.range nE).foldl
    (fun gate k => Gate.seq gate
      (measExpWindowModPInPlaceOfERev wE wM p (Tfwd k) (Tinv k) bits numWin numExpWin eBase k))
    Gate.I

/-- **Reversible twin of `rowLoop3QuantumModPE`** -- the pure `Gate` mirror of the
    loop3 headline object at `wE = wM = w3`, using the same address-reading tables. -/
def rowLoop3Rev (w3 p g_p g_pinv bits numWin numExpWin eBase : Nat) : Gate :=
  measWindowedExpModPERev w3 w3 p (wTfwd p g_p w3 w3) (wTinv p g_pinv w3 w3)
    bits numWin numExpWin eBase numExpWin

/-============================================================================
  PART 2 -- STEP-LEVEL AGREEMENT.

  The reversible twin step and the measured step share the SAME four copy gates and
  differ ONLY in the middle mod-p lookup-add: `modNLookupAddStep` (reversible) vs
  `measModNLookupAddStep` (measured).  On any `ExpModNStepInvE` state, the two
  copies produce the loaded address state `g2` on which the bridge
  `measModNLookupAddStep_applyNat_eq` proves the two middles coincide, so the full
  step outputs coincide.  The `g2`-derivation MIRRORS the proven measured advance
  `measExpWindowModNStepOf_advances_E` (RealModexpLoop3EBase).
============================================================================-/

/-- **THE STEP AGREEMENT (external `eBase`).**  On any `ExpModNStepInvE` state, the
    reversible twin step `measExpWindowModNStepOfRev` has the SAME `Gate.applyNat`
    action as the measured `measExpWindowModNStepOf`'s `EGate.applyNat`, at the
    canonical loop3 layout with the exponent register at the EXTERNAL base `eBase`. -/
theorem measExpWindowModNStepOfRev_agrees
    (wE wM bits N numWin numExpWin eBase y e k j s : Nat) (T : Nat → Nat)
    (hwM : 0 < wM) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hTred : ∀ addr, T addr < N)
    (hk : k < numExpWin) (hj : j < numWin) (hs : s < N)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase)
    (g : Nat → Bool)
    (hg : ExpModNStepInvE wE wM bits numWin numExpWin eBase y e s g) :
    Gate.applyNat
      (measExpWindowModNStepOfRev wE wM bits N T (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        eBase
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE)
        k j) g
      = EGate.applyNat
        (measExpWindowModNStepOf wE wM bits N T (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + (2 * bits + 1))
          eBase
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE)
          k j) g := by
  obtain ⟨hF, hE, hD, hC, hG, hV⟩ := hg
  obtain ⟨hEB_hi, hEB_lo⟩ := hEB
  set q_start := 1 + 2 * (wE + wM) with hqs
  set yBase := 1 + 2 * (wE + wM) + (2 * bits + 1) with hyb
  set flagPos := 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE with hfp
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hjw_le : j * wM + wM ≤ numWin * wM := by
    have h1 : (j + 1) * wM ≤ numWin * wM := Nat.mul_le_mul_right wM (by omega)
    have h2 : (j + 1) * wM = j * wM + wM := by ring
    omega
  have hke_le : k * wE + wE ≤ numExpWin * wE := by
    have h1 : (k + 1) * wE ≤ numExpWin * wE := Nat.mul_le_mul_right wE (by omega)
    have h2 : (k + 1) * wE = k * wE + wE := by ring
    omega
  have hctrlM : ∀ i k', i < wM → k' < wM →
      yBase + j * wM + i ≠ ulookup_address_idx (0 + k') :=
    copyWindowAt_ctrl_ne wM yBase j 0 (by rw [hyb]; omega)
  have hctrlE : ∀ i k', i < wE → k' < wE →
      eBase + k * wE + i ≠ ulookup_address_idx (wM + k') :=
    copyWindowAt_ctrl_ne wE eBase k wM (by omega)
  have hy_out : ∀ i, i < wM →
      ¬ inBlock q_start (2 * bits + 1) (yBase + j * wM + i) := by
    intro i hi; rw [hqs, hyb]; unfold inBlock; omega
  -- pre-copy (g) register values (from the invariant frame + the clean input)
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
  have hg_e : ∀ i, i < wE →
      g (eBase + k * wE + i)
        = encodeReg eBase (numExpWin * wE) e (eBase + k * wE + i) := by
    intro i hi
    have h := hE (k * wE + i) (by omega)
    rwa [show eBase + (k * wE + i) = eBase + k * wE + i by ring] at h
  -- g1 = copy mul-window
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
  -- g2 = copy exp-window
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
  have haddr_lt_qs : ∀ i, i < wE + wM → ulookup_address_idx i < q_start := by
    intro i hi; unfold ulookup_address_idx; rw [hqs]; omega
  have haddend_frame : ∀ l, l < bits →
      g2 (cuccaroAdder.addendIdx q_start l) = false := by
    intro l hl
    have hval : cuccaroAdder.addendIdx q_start l = q_start + 2 * l + 2 := rfl
    rw [hval,
        hg2_frame _ (fun i hi => by have := haddr_lt_qs (wM + i) (by omega); omega),
        hg1_frame _ (fun i hi => by have := haddr_lt_qs i (by omega); omega),
        ← hval]
    exact hD l hl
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
  have hvlt : v < 2 ^ (wE + wM) :=
    concat_lt wE wM _ _ (WindowedArith.window_lt wM y j) (WindowedArith.window_lt wE e k)
  have hw2 : 0 < wE + wM := by omega
  have hq2 : 2 * (wE + wM) < q_start := by rw [hqs]; omega
  have hflag_hi : q_start + 2 * bits + 1 ≤ flagPos := by rw [hqs, hfp]; omega
  -- THE BRIDGE: the reversible middle = the measured middle on the loaded g2.
  have hmid := measModNLookupAddStep_applyNat_eq (wE + wM) bits N T q_start flagPos v s g2
    hw2 hvlt hq2 hN_pos hN2 hs (hTred v) hflag_hi
    hg2_ctrl hg2_addr hg2_and haddend_frame hg2_acc hg2_cin hg2_flag
  -- assemble: both sides = copyWindowAt wM (copyWindowAt wE (MID g2)); MID coincide by hmid.
  show Gate.applyNat (copyWindowAt wM yBase j 0)
        (Gate.applyNat (copyWindowAt wE eBase k wM)
          (Gate.applyNat (modNLookupAddStep (wE + wM) bits N T q_start flagPos)
            (Gate.applyNat (copyWindowAt wE eBase k wM)
              (Gate.applyNat (copyWindowAt wM yBase j 0) g))))
      = EGate.applyNat
          (measExpWindowModNStepOf wE wM bits N T q_start yBase eBase flagPos k j) g
  have hmeas : EGate.applyNat
        (measExpWindowModNStepOf wE wM bits N T q_start yBase eBase flagPos k j) g
      = Gate.applyNat (copyWindowAt wM yBase j 0)
          (Gate.applyNat (copyWindowAt wE eBase k wM)
            (EGate.applyNat (measModNLookupAddStep (wE + wM) bits N T q_start flagPos) g2)) := by
    simp only [measExpWindowModNStepOf, EGate.applyNat]
    rfl
  rw [hmeas]
  -- the two copy prefixes both produce g2; replace the reversible middle by the measured one.
  show Gate.applyNat (copyWindowAt wM yBase j 0)
        (Gate.applyNat (copyWindowAt wE eBase k wM)
          (Gate.applyNat (modNLookupAddStep (wE + wM) bits N T q_start flagPos) g2))
      = Gate.applyNat (copyWindowAt wM yBase j 0)
          (Gate.applyNat (copyWindowAt wE eBase k wM)
            (EGate.applyNat (measModNLookupAddStep (wE + wM) bits N T q_start flagPos) g2))
  rw [hmid]

/-- The mod-`p` step agreement (`N := p` instance of the general step agreement). -/
theorem measExpWindowModPStepOfRev_agrees
    (wE wM p bits numWin numExpWin eBase y e k j s : Nat) (T : Nat → Nat)
    (hwM : 0 < wM) (hp_pos : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hTred : ∀ addr, T addr < p)
    (hk : k < numExpWin) (hj : j < numWin) (hs : s < p)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase)
    (g : Nat → Bool)
    (hg : ExpModNStepInvE wE wM bits numWin numExpWin eBase y e s g) :
    Gate.applyNat
      (measExpWindowModPStepOfRev wE wM p T bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        eBase
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k j) g
      = EGate.applyNat
        (measExpWindowModPStepOf wE wM p T bits (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + (2 * bits + 1))
          eBase
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k j) g :=
  measExpWindowModNStepOfRev_agrees wE wM bits p numWin numExpWin eBase y e k j s T
    hwM hp_pos hp2 hTred hk hj hs hEB g hg

/-============================================================================
  PART 3 -- The PASS-level agreement (fold over mul-windows `j`).

  By induction on `n <= numWin`.  The measured value chain `measWindowedExpModPPass_value_E`
  supplies the `ExpModNStepInvE` invariant at each depth (so the step's hypotheses
  hold); the IH gives the reversible/measured running states coincide; the per-window
  step agreement matches the next window.
============================================================================-/

/-- Peel the last step of the reversible pass fold over `range (n+1)`. -/
theorem measWindowedExpModPPassRev_succ (wE wM p : Nat) (Tfam : Nat → Nat → Nat)
    (bits q_start yBase eBase flagPos k n : Nat) (g0 : Nat → Bool) :
    Gate.applyNat (measWindowedExpModPPassRev wE wM p Tfam bits q_start yBase eBase flagPos k (n + 1)) g0
      = Gate.applyNat (measExpWindowModPStepOfRev wE wM p (Tfam n) bits q_start yBase eBase flagPos k n)
          (Gate.applyNat (measWindowedExpModPPassRev wE wM p Tfam bits q_start yBase eBase flagPos k n) g0) := by
  unfold measWindowedExpModPPassRev
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Gate.applyNat_seq]

/-- **PASS-level agreement (external `eBase`).**  The reversible mul-window pass
    agrees with the measured `measWindowedExpModPPass` on any `ExpModNStepInvE` state
    (running sum `acc0 < p`), for every prefix of `n <= numWin` windows. -/
theorem measWindowedExpModPPassRev_agrees
    (wE wM p bits numWin numExpWin eBase y e k acc0 : Nat)
    (Tfam : Nat → Nat → Nat) (hwM : 0 < wM) (hp_pos : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hTred : ∀ j addr, Tfam j addr < p)
    (hk : k < numExpWin) (hacc0 : acc0 < p)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase)
    (g : Nat → Bool)
    (hg : ExpModNStepInvE wE wM bits numWin numExpWin eBase y e acc0 g) :
    ∀ n, n ≤ numWin →
      Gate.applyNat
        (measWindowedExpModPPassRev wE wM p Tfam bits (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + (2 * bits + 1))
          eBase
          (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k n) g
        = EGate.applyNat
          (measWindowedExpModPPass wE wM p Tfam bits (1 + 2 * (wE + wM))
            (1 + 2 * (wE + wM) + (2 * bits + 1))
            eBase
            (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k n) g := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [measWindowedExpModPPassRev, measWindowedExpModPPass, List.range_zero,
      List.foldl_nil, EGate.applyNat, Gate.applyNat_I]
  | succ n ih =>
    intro hn
    have hn' : n ≤ numWin := by omega
    have hnW : n < numWin := by omega
    -- measured pass split (same as the value proof)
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
    rw [hsplit, measWindowedExpModPPassRev_succ]
    simp only [EGate.applyNat]
    -- the invariant at depth n (running sum modPRowFold ... n), from the measured value chain
    have hinv := measWindowedExpModPPass_value_E wE wM p bits numWin numExpWin eBase y e k acc0
      Tfam hwM hp_pos hp2 hTred hk hacc0 hEB g hg n hn'
    have hlt : modPRowFold p Tfam
        (fun l => WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k)
        acc0 n < p :=
      modPRowFold_lt p Tfam _ acc0 hp_pos hacc0 n
    -- IH: the reversible/measured running states coincide at depth n
    rw [ih hn']
    -- window n's step agrees on the common measured depth-n state
    exact measExpWindowModPStepOfRev_agrees wE wM p bits numWin numExpWin eBase y e k n
      (modPRowFold p Tfam
        (fun l => WindowedArith.window wM y l + 2 ^ wM * WindowedArith.window wE e k) acc0 n)
      (Tfam n) hwM hp_pos hp2 (hTred n) hk hnW hlt hEB _ hinv

/-============================================================================
  PART 4 -- The ROUND-level agreement (forward pass ; accY swap ; inverse pass).

  The forward pass agrees on the clean-input state (`hg : inv y e 0`); the accY swap
  is a pure `Gate` (identical on both sides); the inverse pass agrees on the
  post-swap state (which is `ExpModNStepInvE` via `postSwap_expModNStepInvE`, applied
  to the forward-pass result `measExpWindowModPInPlaceOfE_forward_value`).
============================================================================-/

/-- The reversible round `applyNat` decomposition (structural, `rfl`). -/
theorem measExpWindowModPInPlaceOfERev_applyNat_decomp
    (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (bits numWin numExpWin eBase k : Nat) (g : Nat → Bool) :
    Gate.applyNat (measExpWindowModPInPlaceOfERev wE wM p Tfwd Tinv bits numWin numExpWin eBase k) g
      = Gate.applyNat
          (measWindowedExpModPPassRev wE wM p Tinv bits (1 + 2 * (wE + wM))
            (1 + 2 * (wE + wM) + (2 * bits + 1))
            eBase
            (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)
          (Gate.applyNat (accYSwap cuccaroAdder (wE + wM) bits)
            (Gate.applyNat
              (measWindowedExpModPPassRev wE wM p Tfwd bits (1 + 2 * (wE + wM))
                (1 + 2 * (wE + wM) + (2 * bits + 1))
                eBase
                (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)
              g)) := by
  simp only [measExpWindowModPInPlaceOfERev, Gate.applyNat_seq]

/-- **ROUND-level agreement (external `eBase`).**  The reversible in-place round
    agrees with the measured `measExpWindowModPInPlaceOfE` on the clean invariant-0
    input (y-register `y < p`).  Same forward/inverse row hypotheses as the measured
    round value law. -/
theorem measExpWindowModPInPlaceOfERev_agrees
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
    (g : Nat → Bool)
    (hg : ExpModNStepInvE wE wM bits numWin numExpWin eBase y e 0 g) :
    Gate.applyNat (measExpWindowModPInPlaceOfERev wE wM p Tfwd Tinv bits numWin numExpWin eBase k) g
      = EGate.applyNat (measExpWindowModPInPlaceOfE wE wM p Tfwd Tinv bits numWin numExpWin eBase k) g := by
  rw [measExpWindowModPInPlaceOfERev_applyNat_decomp, measExpWindowModPInPlaceOfE_applyNat_decomp]
  -- (1) forward pass agrees on the clean input
  have hfwdAgree := measWindowedExpModPPassRev_agrees wE wM p bits numWin numExpWin eBase y e k 0
    Tfwd hwM hp_pos hp2 hTredF hk hp_pos hEB g hg numWin (le_refl numWin)
  rw [hfwdAgree]
  -- accYSwap is a pure Gate: EGate.applyNat (EGate.base g) = Gate.applyNat g (definitional)
  set fwd := EGate.applyNat
      (measWindowedExpModPPass wE wM p Tfwd bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        eBase
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin) g with hfwddef
  -- the forward-pass value law gives the invariant at (M*y)%p on `fwd`
  have hfwdVal := measExpWindowModPInPlaceOfE_forward_value wE wM p bits numWin numExpWin
    eBase y e k M Tfwd hwM hp_pos hp2 hTredF hk hylt hEB hrowF g hg
  -- post-swap invariant at ((M*y)%p) e y
  have hswap := postSwap_expModNStepInvE wE wM bits numWin numExpWin eBase y e ((M * y) % p)
    hbits hEB _ hfwdVal
  set sw := Gate.applyNat (accYSwap cuccaroAdder (wE + wM) bits) fwd with hswdef
  -- (2) inverse pass agrees on the post-swap invariant state (running sum y < p)
  have hinvAgree := measWindowedExpModPPassRev_agrees wE wM p bits numWin numExpWin eBase
    ((M * y) % p) e k y Tinv hwM hp_pos hp2 hTredI hk hy hEB sw hswap numWin (le_refl numWin)
  exact hinvAgree

/-============================================================================
  PART 5 -- The OUTER EXPONENTIATION FOLD agreement + `rowLoop3Rev_agrees`.

  Mirrors `measWindowedExpModP_fold_E`: at each of the `numExpWin` rounds the
  measured value chain supplies the `ExpModNStepInvE` invariant (y-register holds
  the running product), so the reversible round agrees with the measured round on it.
============================================================================-/

/-- Peel the last round of the reversible outer fold over `range (n+1)`. -/
theorem measWindowedExpModPERev_succ (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (bits numWin numExpWin eBase n : Nat) (g0 : Nat → Bool) :
    Gate.applyNat (measWindowedExpModPERev wE wM p Tfwd Tinv bits numWin numExpWin eBase (n + 1)) g0
      = Gate.applyNat (measExpWindowModPInPlaceOfERev wE wM p (Tfwd n) (Tinv n) bits numWin numExpWin eBase n)
          (Gate.applyNat (measWindowedExpModPERev wE wM p Tfwd Tinv bits numWin numExpWin eBase n) g0) := by
  unfold measWindowedExpModPERev
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Gate.applyNat_seq]

/-- **OUTER FOLD agreement (external `eBase`).**  The reversible outer exponentiation
    fold agrees with the measured `measWindowedExpModPE` on the clean invariant-0
    input, for every prefix of `n <= numExpWin` rounds.  Same hypotheses as the
    measured fold value law `measWindowedExpModP_fold_E`. -/
theorem measWindowedExpModPERev_agrees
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
      Gate.applyNat (measWindowedExpModPERev wE wM p Tfwd Tinv bits numWin numExpWin eBase n) g
        = EGate.applyNat (measWindowedExpModPE wE wM p Tfwd Tinv bits numWin numExpWin eBase n) g := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [measWindowedExpModPERev, measWindowedExpModPE, List.range_zero, List.foldl_nil,
      EGate.applyNat, Gate.applyNat_I]
  | succ n ih =>
    intro hn
    have hn' : n ≤ numExpWin := by omega
    have hnlt : n < numExpWin := by omega
    -- measured fold split (same as the value proof)
    have hsplit : measWindowedExpModPE wE wM p Tfwd Tinv bits numWin numExpWin eBase (n + 1)
        = EGate.seq (measWindowedExpModPE wE wM p Tfwd Tinv bits numWin numExpWin eBase n)
            (measExpWindowModPInPlaceOfE wE wM p (Tfwd n) (Tinv n) bits numWin numExpWin eBase n) := by
      unfold measWindowedExpModPE
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit, measWindowedExpModPERev_succ]
    simp only [EGate.applyNat]
    -- invariant at depth n (from the measured value chain), running product yn
    have ihn := measWindowedExpModP_fold_E wE wM p bits numWin numExpWin eBase g_p g_pinv y e
      Tfwd Tinv hwM hbits hp1 hp2 hg hy hwin hEB hTredF hTredI hrowF hrowI g hgi n hn'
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
    -- IH: reversible/measured running states coincide at depth n
    rw [ih hn']
    -- round n agrees on the measured depth-n state
    exact measExpWindowModPInPlaceOfERev_agrees wE wM p bits numWin numExpWin eBase
      yn e n M Minv (Tfwd n) (Tinv n)
      hwM hbits (by omega) hp2 (hTredF n) (hTredI n) hnlt hyn_lt
      (hwin yn hyn_lt) (hwin ((M * yn) % p) (Nat.mod_lt _ (by omega)))
      (le_of_lt hMinv_lt) hunit hEB
      (hrowF n hnlt yn hyn_lt)
      _ ihn

/-- **[MILESTONE 1] -- `rowLoop3Rev_agrees`.**  The reversible-Gate twin
    `rowLoop3Rev` has the SAME `Gate.applyNat` action on the clean `ExpModNStepInvE`
    input as the MEASURED loop3 headline object `rowLoop3QuantumModPE`'s
    `EGate.applyNat`.  PROVED by folding the per-round agreement
    `measExpWindowModPInPlaceOfERev_agrees` (built on the pass/step agreement, whose
    crux is the reversible/measured mod-`p` lookup-add bridge
    `measModNLookupAddStep_applyNat_eq`) across all `numExpWin` rounds, threading the
    `ExpModNStepInvE` invariant from the proven measured value chain
    `measWindowedExpModP_fold_E`.  This is the reversible twin that `unloop3` reverses. -/
theorem rowLoop3Rev_agrees
    (w3 p g_p g_pinv bits numWin numExpWin eBase S : Nat)
    (hw3 : 0 < w3) (hbits : numWin * w3 = bits) (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ numExpWin)
    (hwin : ∀ z, z < p → z < (2 ^ w3) ^ numWin)
    (hEB : EBaseOK w3 w3 bits numWin numExpWin eBase)
    (g : Nat → Bool)
    (hgi : ExpModNStepInvE w3 w3 bits numWin numExpWin eBase 1 S 0 g) :
    Gate.applyNat (rowLoop3Rev w3 p g_p g_pinv bits numWin numExpWin eBase) g
      = EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits numWin numExpWin eBase) g := by
  unfold rowLoop3Rev rowLoop3QuantumModPE
  exact measWindowedExpModPERev_agrees w3 w3 p bits numWin numExpWin eBase g_p g_pinv 1 S
    (wTfwd p g_p w3 w3) (wTinv p g_pinv w3 w3)
    hw3 hbits hp1 hp2 hg (by omega) hwin hEB
    (wTfwd_lt p g_p w3 w3 (by omega)) (wTinv_lt p g_pinv w3 w3 (by omega))
    (wTfwd_row p g_p w3 w3 numExpWin numWin S)
    (wTinv_row p g_p g_pinv w3 w3 numExpWin numWin S)
    g hgi numExpWin (le_refl numExpWin)

/-============================================================================
  PART 6 -- WELL-TYPEDNESS of the reversible twin (bottom-up).

  Covering dimension `dimRev = eBase + numExpWin*wE + 1` (spans the exponent
  register at the top; the flag sits below `eBase` by `EBaseOK`).  The single
  placement side-condition is `EBaseOK` plus positivity of the widths.
============================================================================-/

/-- Local re-derivation of `modNLookupAddStep` well-typedness (the library lemma is
    `private`).  Read+add+read+reduce+read+compare+read; every leaf is well-typed
    when the adder block fits and the flag is placed correctly. -/
theorem modNLookupAddStep_wellTyped_local (w bits N : Nat) (T : Nat → Nat)
    (q_start flagPos dim : Nat) (hw : 0 < w)
    (hq : 2 * w + 1 ≤ q_start) (h_ws : q_start + 2 * bits + 1 ≤ dim)
    (h_flag : flagPos < dim) (h_ne : flagPos ≠ q_start + 2 * bits)
    (h_add : ∀ i, i < bits → flagPos ≠ q_start + 2 * i + 2) :
    Gate.WellTyped dim (modNLookupAddStep w bits N T q_start flagPos) := by
  have h_look : Gate.WellTyped dim
      (lookupReadAt w (addendIdx q_start) bits T) := by
    apply FormalRV.BQAlgo.WindowedModNShor.lookupReadAt_wellTyped w bits
      (addendIdx q_start) T dim hw (by omega)
    intro j hj
    unfold addendIdx ulookup_and_idx
    constructor <;> omega
  exact ⟨h_look,
    cuccaro_n_bit_adder_full_wellTyped bits q_start dim h_ws,
    h_look,
    FormalRV.BQAlgo.WindowedModNShor.modNReduceFlag_wellTyped bits q_start N flagPos dim
      h_ws h_flag h_ne h_add,
    h_look,
    FormalRV.BQAlgo.WindowedModNShor.regCompareXor_wellTyped bits q_start flagPos dim
      h_ws h_flag h_ne,
    h_look⟩

/-- Covering dimension for the reversible twin. -/
def dimRev (wE wM bits numWin numExpWin eBase : Nat) : Nat :=
  eBase + numExpWin * wE + 1

/-- **The reversible step twin is well-typed** at `dimRev`, for `k < numExpWin`,
    `j < numWin`, under `EBaseOK` and the width positivity. -/
theorem measExpWindowModNStepOfRev_wellTyped
    (wE wM bits N numWin numExpWin eBase k j : Nat)
    (T : Nat → Nat) (hwM : 0 < wM) (hwE : 0 < wE) (hb1 : 1 ≤ bits)
    (hk : k < numExpWin) (hj : j < numWin)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase) :
    Gate.WellTyped (dimRev wE wM bits numWin numExpWin eBase)
      (measExpWindowModNStepOfRev wE wM bits N T (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        eBase
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k j) := by
  obtain ⟨hEB_hi, hEB_lo⟩ := hEB
  set dim := dimRev wE wM bits numWin numExpWin eBase with hdimdef
  have hdim_val : dim = eBase + numExpWin * wE + 1 := rfl
  have hjm : j * wM + wM ≤ numWin * wM := by
    have h1 : (j + 1) * wM ≤ numWin * wM := Nat.mul_le_mul_right wM (by omega)
    have h2 : (j + 1) * wM = j * wM + wM := by ring
    omega
  have hkm : k * wE + wE ≤ numExpWin * wE := by
    have h1 : (k + 1) * wE ≤ numExpWin * wE := Nat.mul_le_mul_right wE (by omega)
    have h2 : (k + 1) * wE = k * wE + wE := by ring
    omega
  -- copyWindowAt wM yBase j 0
  have hMul : Gate.WellTyped dim
      (copyWindowAt wM (1 + 2 * (wE + wM) + (2 * bits + 1)) j 0) :=
    copyWindowAt_wellTyped wM _ j 0 dim (by rw [hdim_val]; omega)
      (fun i hi => by rw [hdim_val]; omega) (fun i hi => by omega)
  -- copyWindowAt wE eBase k wM
  have hExp : Gate.WellTyped dim (copyWindowAt wE eBase k wM) :=
    copyWindowAt_wellTyped wE eBase k wM dim (by rw [hdim_val]; omega)
      (fun i hi => by rw [hdim_val]; omega) (fun i hi => by omega)
  -- modNLookupAddStep
  have hMid : Gate.WellTyped dim
      (modNLookupAddStep (wE + wM) bits N T (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE)) :=
    modNLookupAddStep_wellTyped_local (wE + wM) bits N T (1 + 2 * (wE + wM))
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) dim
      (by omega) (by omega)
      (by rw [hdim_val]; omega)
      (by rw [hdim_val]; omega)
      (by omega)
      (fun i hi => by omega)
  exact ⟨⟨⟨⟨hMul, hExp⟩, hMid⟩, hExp⟩, hMul⟩

/-- Local foldl-`seq` well-typedness lifter (matches the reversible pass/fold shape). -/
theorem wellTyped_foldl_seq_local (G : Nat → Gate) (dim : Nat) :
    ∀ (l : List Nat) (init : Gate), Gate.WellTyped dim init →
      (∀ i ∈ l, Gate.WellTyped dim (G i)) →
      Gate.WellTyped dim (l.foldl (fun g i => Gate.seq g (G i)) init) := by
  intro l
  induction l with
  | nil => intro init hinit _; exact hinit
  | cons a t ih =>
    intro init hinit h
    simp only [List.foldl_cons]
    exact ih (Gate.seq init (G a))
      ⟨hinit, h a (List.mem_cons.mpr (Or.inl rfl))⟩
      (fun i hi => h i (List.mem_cons.mpr (Or.inr hi)))

/-- The reversible mul-window pass is well-typed at `dimRev` (fold over `j`). -/
theorem measWindowedExpModPPassRev_wellTyped
    (wE wM p bits numWin numExpWin eBase k : Nat) (Tfam : Nat → Nat → Nat)
    (hwM : 0 < wM) (hwE : 0 < wE) (hb1 : 1 ≤ bits) (hk : k < numExpWin)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase) :
    Gate.WellTyped (dimRev wE wM bits numWin numExpWin eBase)
      (measWindowedExpModPPassRev wE wM p Tfam bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        eBase
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin) := by
  unfold measWindowedExpModPPassRev
  apply wellTyped_foldl_seq_local _ (dimRev wE wM bits numWin numExpWin eBase)
    (List.range numWin) Gate.I (by show 0 < dimRev wE wM bits numWin numExpWin eBase; unfold dimRev; omega)
  intro j hj
  have hjW : j < numWin := List.mem_range.mp hj
  exact measExpWindowModNStepOfRev_wellTyped wE wM bits p numWin numExpWin eBase k j
    (Tfam j) hwM hwE hb1 hk hjW hEB

/-- The reversible in-place round is well-typed at `dimRev`. -/
theorem measExpWindowModPInPlaceOfERev_wellTyped
    (wE wM p bits numWin numExpWin eBase k : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (hwM : 0 < wM) (hwE : 0 < wE) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hk : k < numExpWin)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase) :
    Gate.WellTyped (dimRev wE wM bits numWin numExpWin eBase)
      (measExpWindowModPInPlaceOfERev wE wM p Tfwd Tinv bits numWin numExpWin eBase k) := by
  obtain ⟨hEB_hi, hEB_lo⟩ := hEB
  unfold measExpWindowModPInPlaceOfERev
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact measWindowedExpModPPassRev_wellTyped wE wM p bits numWin numExpWin eBase k Tfwd
      hwM hwE hb1 hk ⟨hEB_hi, hEB_lo⟩
  · exact accYSwap_cuccaro_wellTyped (wE + wM) bits
      (dimRev wE wM bits numWin numExpWin eBase) (by unfold dimRev; omega)
  · exact measWindowedExpModPPassRev_wellTyped wE wM p bits numWin numExpWin eBase k Tinv
      hwM hwE hb1 hk ⟨hEB_hi, hEB_lo⟩

/-- The reversible outer exponentiation fold is well-typed at `dimRev`. -/
theorem measWindowedExpModPERev_wellTyped
    (wE wM p bits numWin numExpWin eBase : Nat) (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hwM : 0 < wM) (hwE : 0 < wE) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase) :
    Gate.WellTyped (dimRev wE wM bits numWin numExpWin eBase)
      (measWindowedExpModPERev wE wM p Tfwd Tinv bits numWin numExpWin eBase numExpWin) := by
  unfold measWindowedExpModPERev
  apply wellTyped_foldl_seq_local _ (dimRev wE wM bits numWin numExpWin eBase)
    (List.range numExpWin) Gate.I (by show 0 < dimRev wE wM bits numWin numExpWin eBase; unfold dimRev; omega)
  intro k hk
  have hkE : k < numExpWin := List.mem_range.mp hk
  exact measExpWindowModPInPlaceOfERev_wellTyped wE wM p bits numWin numExpWin eBase k
    (Tfwd k) (Tinv k) hwM hwE hb1 hbits hkE hEB

/-- **`rowLoop3Rev` is well-typed** at `dimRev` (`wE = wM = w3`). -/
theorem rowLoop3Rev_wellTyped
    (w3 p g_p g_pinv bits numWin numExpWin eBase : Nat)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits) (hbits : numWin * w3 = bits)
    (hEB : EBaseOK w3 w3 bits numWin numExpWin eBase) :
    Gate.WellTyped (dimRev w3 w3 bits numWin numExpWin eBase)
      (rowLoop3Rev w3 p g_p g_pinv bits numWin numExpWin eBase) := by
  unfold rowLoop3Rev
  exact measWindowedExpModPERev_wellTyped w3 w3 p bits numWin numExpWin eBase
    (wTfwd p g_p w3 w3) (wTinv p g_pinv w3 w3) hw3 hw3 hb1 hbits hEB

/-============================================================================
  PART 7 -- unloop3 := reverse(rowLoop3Rev), and the RESTORE headline.

  `rowLoop3Rev` is a fully-reversible pure `Gate` that AGREES with the measured
  loop3 on clean inputs (`rowLoop3Rev_agrees`); it is the paper's un-multiply target
  (detailed_example_code.py:250).  `unloop3 := Gate.reverse(rowLoop3Rev)` is its
  genuine left inverse (`applyNat_reverse_cancel` at `dimRev`).  Composed after the
  MEASURED loop3 (via the agreement), unloop3 restores the clean state -- Q_residue
  cleared, the exponent register and y-register back to their pre-loop3 values.
============================================================================-/

/-- **`unloop3`** -- the paper-faithful uncompute of loop3's per-prime residue, the
    LITERAL reverse of the reversible loop3 TWIN (which agrees with the MEASURED
    loop3 on clean inputs).  A genuine inverse (the twin is a reversible `Gate`). -/
def unloop3Contig (w3 p g_p g_pinv bits numWin numExpWin eBase : Nat) : Gate :=
  Gate.reverse (rowLoop3Rev w3 p g_p g_pinv bits numWin numExpWin eBase)

/-- **`unloop3` is well-typed** (reverse preserves well-typedness). -/
theorem unloop3Contig_wellTyped
    (w3 p g_p g_pinv bits numWin numExpWin eBase : Nat)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits) (hbits : numWin * w3 = bits)
    (hEB : EBaseOK w3 w3 bits numWin numExpWin eBase) :
    Gate.WellTyped (dimRev w3 w3 bits numWin numExpWin eBase)
      (unloop3Contig w3 p g_p g_pinv bits numWin numExpWin eBase) :=
  reverse_wellTyped (rowLoop3Rev w3 p g_p g_pinv bits numWin numExpWin eBase)
    (dimRev w3 w3 bits numWin numExpWin eBase)
    (rowLoop3Rev_wellTyped w3 p g_p g_pinv bits numWin numExpWin eBase hw3 hb1 hbits hEB)

/-- **** HEADLINE (twin) -- rowLoop3Rev ; unloop3 = identity **.**  For EVERY input
    `f`, running the reversible loop3 TWIN `rowLoop3Rev` and then `unloop3` (its
    reverse) restores `f` exactly.  Discharged by `applyNat_reverse_cancel` with its
    side-condition `rowLoop3Rev_wellTyped` at `dimRev`. -/
theorem unloop3Contig_restores
    (w3 p g_p g_pinv bits numWin numExpWin eBase : Nat)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits) (hbits : numWin * w3 = bits)
    (hEB : EBaseOK w3 w3 bits numWin numExpWin eBase) (f : Nat → Bool) :
    Gate.applyNat (unloop3Contig w3 p g_p g_pinv bits numWin numExpWin eBase)
        (Gate.applyNat (rowLoop3Rev w3 p g_p g_pinv bits numWin numExpWin eBase) f)
      = f :=
  applyNat_reverse_cancel (rowLoop3Rev w3 p g_p g_pinv bits numWin numExpWin eBase)
    (dimRev w3 w3 bits numWin numExpWin eBase)
    (rowLoop3Rev_wellTyped w3 p g_p g_pinv bits numWin numExpWin eBase hw3 hb1 hbits hEB) f

/-- **THE PAYOFF -- the MEASURED loop3 ; unloop3 restores the clean state.**  On
    the clean `ExpModNStepInvE` input `g` (y-register `1`, exponent `S` in the
    EXTERNAL register at `eBase`), running the MEASURED loop3 `rowLoop3QuantumModPE`
    and then `unloop3` returns `g` EXACTLY -- Q_residue is cleared and the exponent
    register `Q_dlog` and the y-register are back to their pre-loop3 values, so
    Q_residue is REUSABLE for the next prime.  This is the semantic the validated
    simulator confirms (unloop3 -> Q_residue cleared, dlog_restored), proved via the
    twin agreement `rowLoop3Rev_agrees` (which replaces the measured loop3 by its
    reversible twin) + the reverse-cancel `unloop3Contig_restores`. -/
theorem loop3_unloop3_residue_restored
    (w3 p g_p g_pinv bits numWin numExpWin eBase S : Nat)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits) (hbits : numWin * w3 = bits)
    (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ numExpWin)
    (hwin : ∀ z, z < p → z < (2 ^ w3) ^ numWin)
    (hEB : EBaseOK w3 w3 bits numWin numExpWin eBase)
    (g : Nat → Bool)
    (hgi : ExpModNStepInvE w3 w3 bits numWin numExpWin eBase 1 S 0 g) :
    Gate.applyNat (unloop3Contig w3 p g_p g_pinv bits numWin numExpWin eBase)
        (EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits numWin numExpWin eBase) g)
      = g := by
  rw [← rowLoop3Rev_agrees w3 p g_p g_pinv bits numWin numExpWin eBase S
        hw3 hbits hp1 hp2 hg hS hwin hEB g hgi]
  exact unloop3Contig_restores w3 p g_p g_pinv bits numWin numExpWin eBase hw3 hb1 hbits hEB g

/-============================================================================
  PART 8 -- NON-VACUITY WITNESS (concrete instance, theorem-instance).

  The same concrete layout as `RealModexpLoop3EBase`'s `rowLoop3QuantumModP_value_E`
  witness: `p = 5`, `g_p = 2` (primitive root mod 5), `g_pinv = 3`, `w3 = 1`,
  `bits = 4`, `numWin = 4`, `numExpWin = 2`, external exponent base `eBase = 30`
  (well above the internal flag position `20`), `S = 3`.  We build the clean
  `ExpModNStepInvE` input by hand and instantiate the RESTORE payoff: the MEASURED
  loop3 then unloop3 returns the input EXACTLY (Q_residue cleared, dlog restored).
  #eval of `rowLoop3QuantumModPE`'s applyNat is too slow at this width, so we use a
  theorem-instance (all hypotheses discharged at concrete numerals), NOT `decide`.
============================================================================-/

/-- The concrete clean input at external base `eBase = 30`: BELOW `eBase` use the
    canonical loaded content `expMulInputOf ... 1 S`; AT `[30, 32)` place the
    exponent register holding `S` via `encodeReg` (a genuine relocation of the
    exponent off the internal slot `[18, 20)`). -/
def witInputE (S : Nat) : Nat → Bool := fun q =>
  if 30 ≤ q ∧ q < 30 + 2 * 1 then encodeReg 30 (2 * 1) S q
  else expMulInputOf cuccaroAdder 1 1 4 4 2 1 S q

/-- The witness input satisfies `ExpModNStepInvE` at accumulator 0 for `S < 4`.
    (Mirror of `RealModexpLoop3EBase`'s private `witnessInputE_inv`.) -/
theorem witInputE_inv (S : Nat) (hS : S < 4) :
    ExpModNStepInvE 1 1 4 4 2 30 1 S 0 (witInputE S) := by
  have hspan : cuccaroAdder.span 4 = 2 * 4 + 1 := rfl
  refine expModNStepInv_init_E 1 1 4 4 2 30 1 S (witInputE S) ?_ ?_ ?_ ?_ ?_ ?_
  · intro q hpb hpf hpe
    unfold witInputE
    rw [if_neg (by omega)]
  · intro i hi
    unfold witInputE
    rw [if_pos (by omega)]
  · intro l hl
    have haddI : cuccaroAdder.addendIdx (1 + 2 * (1 + 1)) l = 1 + 2 * (1 + 1) + 2 * l + 2 := rfl
    unfold witInputE
    rw [haddI, if_neg (by omega)]
    exact expMulInputOf_low cuccaroAdder 1 1 4 4 2 1 S _
      (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)
  · unfold witInputE
    rw [if_neg (by omega)]
    exact expMulInputOf_low cuccaroAdder 1 1 4 4 2 1 S _
      (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)
  · unfold witInputE
    rw [if_neg (by omega)]
    show expMulInputOf cuccaroAdder 1 1 4 4 2 1 S 20 = false
    unfold expMulInputOf encodeReg
    rw [if_neg (by unfold ulookup_ctrl_idx; omega), if_neg (by rw [hspan]; omega),
        if_neg (by rw [hspan]; omega)]
  · intro i hi
    rw [Nat.zero_testBit]
    unfold witInputE
    rw [if_neg (by omega)]
    exact expMulInputOf_low cuccaroAdder 1 1 4 4 2 1 S _
      (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)

/-- **NON-VACUITY (concrete, theorem-instance).**  At `p = 5`, `g_p = 2`,
    `g_pinv = 3`, `w3 = 1`, `bits = 4`, `numWin = 4`, `numExpWin = 2`, `eBase = 30`,
    `S = 3`, the placement side-conditions all hold at concrete numerals, so the
    MEASURED loop3 `rowLoop3QuantumModPE 1 5 2 3 4 4 2 30` followed by
    `unloop3Contig 1 5 2 3 4 4 2 30` restores the clean witness input `witInputE 3`
    EXACTLY -- a checked instance of the RESTORE payoff (Q_residue reusable). -/
theorem unloop3Contig_restores_witness :
    Gate.applyNat (unloop3Contig 1 5 2 3 4 4 2 30)
        (EGate.applyNat (rowLoop3QuantumModPE 1 5 2 3 4 4 2 30) (witInputE 3))
      = witInputE 3 :=
  loop3_unloop3_residue_restored 1 5 2 3 4 4 2 30 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun z hz => by omega)
    (by unfold EBaseOK; refine ⟨by norm_num, by norm_num⟩)
    (witInputE 3) (witInputE_inv 3 (by norm_num))

/-! ## Verification gate -- headlines + witness axiom-clean
    {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig.measExpWindowModNStepOfRev_agrees
#verify_clean FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig.rowLoop3Rev_agrees
#verify_clean FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig.rowLoop3Rev_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig.unloop3Contig_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig.unloop3Contig_restores
#verify_clean FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig.loop3_unloop3_residue_restored
#verify_clean FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig.unloop3Contig_restores_witness

end FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig
