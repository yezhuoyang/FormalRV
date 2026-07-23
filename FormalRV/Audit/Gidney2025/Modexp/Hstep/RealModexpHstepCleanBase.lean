/-
  FormalRV.Audit.Gidney2025.RealModexpHstepCleanBase
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- ARROW A0 of the hstep discharge: the
  per-prime CLEAN loop2 BASE `ModNStepInvAt w bits N numWin y q_start yBase
  flagPos 0 f` established from an EXPLICIT canonical from-|0..0> state.

  ## Where this sits (the hstep discharge chain)

  The last genuine circuit-wiring ledger item of the modexp value-correctness is
  `hstep` (GAP-3).  `seam_provides_perPrimeStep_hout`
  (RealModexpHstepSeamConnect.lean) closes arrow A1 (seam output ->
  `perPrimeStep_advance`'s `hout`), but consumes the per-prime CLEAN loop2 base

      hbase : ModNStepInvAt w bits (pj j - 1) numWin e B2 yBase2 flagPos2 0 f

  (also the sole non-trivial precondition of `loop2loop3_framed_input_at_fixed`,
  which discharges the SECOND A0 obligation `Loop2Loop3FramedInputAtFixed`).  So
  BOTH A0 obligations reduce to producing exactly this `ModNStepInvAt ... 0`.

  ## What this delivers (the A0 clean-base constructor, ADDITIVE)

  `ModNStepInvAt` (RealModexpLoop2Measured.lean:295) is an 8-field bundle:
    ctrl (wire 0 = true), addr/andc (unary lookup scratch clean), yenc (y-register
    = encodeReg y), addend/acc/cin (adder block clean, accumulator = s), flag.

  KEY HONEST FINDING: the clean base is NOT the all-false state -- the lookup
  CONTROL wire `ulookup_ctrl_idx = 0` must be `true`, and the y-register must hold
  the EXPONENT `y` (= `e`).  So the canonical from-|0..0>-derived clean base is the
  explicit state

      canonCleanBase w yBase numWin y
        := fun p => (p = ulookup_ctrl_idx) || encodeReg yBase (numWin*w) y p

  i.e. |0..0> with ONE ctrl qubit flipped on (a single X on wire 0) and the
  exponent `y` loaded into the y-register (an X-ladder = `encodeReg`).  Every OTHER
  footprint wire (address / AND / addend / accumulator / carry-in / flag) is `0`,
  which is EXACTLY what the accumulator-`0` clean base requires (`s = 0` =>
  `(0).testBit i = false`).

  `modNStepInvAt_of_canonCleanBase` PROVES `ModNStepInvAt w bits N numWin y q_start
  yBase flagPos 0 (canonCleanBase ..)` from the honest fixed-layout config alone
  (`0 < w`, `2*w < q_start`, `q_start + (2*bits+1) <= yBase`, `yBase +
  numWin*w <= flagPos`, `0 < yBase`).  So arrow A0's `ModNStepInvAt ... 0`
  obligation is DISCHARGED for the canonical init state -- no carried hypothesis.

  This is the cleanest, most reusable A0 start: it establishes that the per-prime
  clean base IS provable from a from-|0..0> init (ctrl flip + exponent load), and
  is generic over the per-prime layout data (w/bits/N/numWin/y/q_start/yBase/
  flagPos).  What it does NOT yet do: wire this canonical state to the GLOBAL
  full-circuit |0..0> init at each prime's DISJOINT base (the layout arithmetic
  that identifies each prime's B2/yBase2/flagPos2 block inside the whole circuit)
  -- that per-prime-disjoint-block identification remains the bounded residual of
  A0 (see ASSEMBLY_MAP.md).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
-/
import FormalRV.Audit.Gidney2025.Modexp.Loop2.RealModexpLoop2Measured
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpHstepCleanBase

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.Gidney2025.RealModexpLoop2Measured

noncomputable section

/-- **The canonical per-prime CLEAN loop2 base state, from-|0..0>.**  This is the
    all-|0> state with (i) the unary-lookup CONTROL qubit `ulookup_ctrl_idx = 0`
    flipped ON (a single `X` gate), and (ii) the exponent `y` loaded into the
    y-register `[yBase, yBase + numWin*w)` (an `encodeReg` X-ladder).  Every other
    wire -- address (`1+2i`), AND-ancilla (`1+2i+1`), adder addend/accumulator/
    carry-in (at `q_start`), and the flag (`flagPos`) -- is `0`.  This is exactly
    the accumulator-`0` clean base the loop2->loop3 seam consumes. -/
def canonCleanBase (w yBase numWin y : Nat) : Nat → Bool :=
  fun p => (p = ulookup_ctrl_idx) || encodeReg yBase (numWin * w) y p

/-- The canonical base sets the control wire `ulookup_ctrl_idx = 0` to `true`. -/
theorem canonCleanBase_ctrl (w yBase numWin y : Nat) :
    canonCleanBase w yBase numWin y ulookup_ctrl_idx = true := by
  unfold canonCleanBase
  simp

/-- Below the y-register (`p < yBase`), the canonical base agrees with the pure
    control state (the y-`encodeReg` disjunct is `false`). -/
theorem canonCleanBase_below (w yBase numWin y p : Nat) (hp : p < yBase) :
    canonCleanBase w yBase numWin y p = decide (p = ulookup_ctrl_idx) := by
  unfold canonCleanBase encodeReg
  have : ¬ (yBase ≤ p ∧ p < yBase + numWin * w) := by omega
  simp [this]

/-- On the y-register (`yBase <= p < yBase + numWin*w`, and `p != 0`), the canonical
    base agrees with `encodeReg yBase (numWin*w) y`. -/
theorem canonCleanBase_onY (w yBase numWin y p : Nat)
    (h0 : ulookup_ctrl_idx < yBase) (hlo : yBase ≤ p) :
    canonCleanBase w yBase numWin y p = encodeReg yBase (numWin * w) y p := by
  unfold canonCleanBase
  have hne : ¬ (p = ulookup_ctrl_idx) := by omega
  simp [hne]

/-- **★ ARROW A0 (canonical from-|0..0> clean base): `ModNStepInvAt ... 0`.**
    The canonical clean-base state `canonCleanBase w yBase numWin y` (|0..0> with the
    lookup control flipped on + the exponent `y` loaded into the y-register)
    satisfies the accumulator-`0` clean-base predicate

        ModNStepInvAt w bits N numWin y q_start yBase flagPos 0
          (canonCleanBase w yBase numWin y)

    -- exactly the `hbase` the loop2->loop3 seam / `perPrimeStep_advance` consume --
    from the honest fixed-layout config alone (no carried hypothesis).  Generic over
    `w/bits/N/numWin/y/q_start/yBase/flagPos`, so reusable for every CRT prime `j` at
    its own disjoint base block. -/
theorem modNStepInvAt_of_canonCleanBase
    (w bits N numWin y q_start yBase flagPos : Nat)
    (hw : 0 < w) (hq : 2 * w < q_start)
    (hyBase : q_start + (2 * bits + 1) ≤ yBase)
    (hflag_y : yBase + numWin * w ≤ flagPos) :
    ModNStepInvAt w bits N numWin y q_start yBase flagPos 0
      (canonCleanBase w yBase numWin y) := by
  -- ctrl wire 0 is below the y-register (0 < 2w < q_start <= yBase).
  have h0y : ulookup_ctrl_idx < yBase := by unfold ulookup_ctrl_idx; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ctrl : g 0 = true
    exact canonCleanBase_ctrl w yBase numWin y
  · -- addr : address wires 1+2i (i<w) are false, below yBase and != 0
    intro i hi
    rw [canonCleanBase_below w yBase numWin y _ (by unfold ulookup_address_idx; omega)]
    simp [ulookup_address_idx, ulookup_ctrl_idx]
  · -- andc : AND wires 1+2i+1 (i<w) are false
    intro i hi
    rw [canonCleanBase_below w yBase numWin y _ (by unfold ulookup_and_idx; omega)]
    simp [ulookup_and_idx, ulookup_ctrl_idx]
  · -- yenc : y-register = encodeReg y (the canonical state IS encodeReg there)
    intro j i hj hi
    have hjw_le : j * w + w ≤ numWin * w := by
      have h1 : (j + 1) * w ≤ numWin * w := Nat.mul_le_mul_right w (by omega)
      have h2 : (j + 1) * w = j * w + w := by ring
      omega
    exact canonCleanBase_onY w yBase numWin y _ h0y (by omega)
  · -- addend : q_start+2k+2 (k<bits) is false, below yBase and != 0
    intro k hk
    rw [canonCleanBase_below w yBase numWin y _ (by unfold addendIdx; omega)]
    simp [addendIdx, ulookup_ctrl_idx]
  · -- acc : q_start+2i+1 (i<bits) = (0).testBit i = false
    intro i hi
    rw [canonCleanBase_below w yBase numWin y _ (by omega)]
    simp [ulookup_ctrl_idx, Nat.zero_testBit]
  · -- cin : q_start is false (below yBase, > 0)
    rw [canonCleanBase_below w yBase numWin y _ (by omega)]
    have : ¬ (q_start = ulookup_ctrl_idx) := by unfold ulookup_ctrl_idx; omega
    simp [this]
  · -- flag : flagPos is false (above the y-register, > 0)
    unfold canonCleanBase encodeReg
    have hnc : ¬ (flagPos = ulookup_ctrl_idx) := by unfold ulookup_ctrl_idx; omega
    have hny : ¬ (yBase ≤ flagPos ∧ flagPos < yBase + numWin * w) := by omega
    simp [hnc, hny]

#verify_clean FormalRV.Audit.Gidney2025.RealModexpHstepCleanBase.modNStepInvAt_of_canonCleanBase

/-- **Non-vacuity of the A0 clean base.**  The layout config of
    `modNStepInvAt_of_canonCleanBase` is CO-SATISFIABLE at a NON-DEGENERATE
    layout (`w=2, bits=3, N=4, numWin=2, y=5` (nonzero exponent), `q_start=13`
    (loop2's canonical base), `yBase=20, flagPos=24`), so the clean base is
    established on a concrete state whose y-register genuinely encodes a nonzero
    exponent (`canonCleanBase 2 20 2 5` has the ctrl wire on and `y=5` loaded --
    NOT the trivial all-false state).  Witnesses that A0's `ModNStepInvAt ... 0`
    obligation is provably instantiable, not vacuous. -/
theorem modNStepInvAt_of_canonCleanBase_witness :
    ModNStepInvAt 2 3 4 2 5 13 20 24 0 (canonCleanBase 2 20 2 5) :=
  modNStepInvAt_of_canonCleanBase 2 3 4 2 5 13 20 24
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#verify_clean FormalRV.Audit.Gidney2025.RealModexpHstepCleanBase.modNStepInvAt_of_canonCleanBase_witness

end

end FormalRV.Audit.Gidney2025.RealModexpHstepCleanBase
