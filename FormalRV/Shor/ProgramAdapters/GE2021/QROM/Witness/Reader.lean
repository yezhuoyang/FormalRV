/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Witness.Reader
  ───────────────────────────────────────────────────────
  OBLIGATION DISCHARGED: **ANTI-VACUITY** at `EGate` level — the shipped configuration is
  non-degenerate, its layout really is segmented, its layout precondition is SATISFIED (not
  assumed), the read VARIES with the address, and the control is LOAD-BEARING.

  ★ WITNESS is legitimately a SINK: a non-degeneracy witness must satisfy the FUNCTIONAL column's
  hypotheses and the LAYOUT precondition AT ONCE, so it imports both.  Nothing imports it.

  ## What this module DELIBERATELY does not import

  * `FormalRV.Shor.ProgramAdapters.CircEGateRail` / `EGateFlatten` / `QROM/Shipped/Lowering.lean` —
    every statement here is at `EGate` level.  The two `Circ`-level witnesses live in
    `QROM/Witness/Program.lean`.
  * `GE2021/QROM/Workspace.lean` — the witnesses below concern the read, not the frame.

  Moved verbatim from `GE2021QROMForall` §3 (`read_is_conditioned`) and §7.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Config
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Functional
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForall

open FormalRV.Contract
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo

set_option autoImplicit false
set_option maxRecDepth 100000

/-- **★ The control is load-bearing, ∀ parameters**: with the control low the decoded output is
`0`, so `functionalCorrect_reader` is genuinely conditioned and not a constant write. -/
theorem read_is_conditioned (c : SegCfg) (h : SegPre c) (hctrl : c.st c.ctrl = false) :
    decodeWord c (EGate.applyNat c.impl c.st) = 0 :=
  FormalRV.Shor.WindowedCircuit.decodeReg_eq_zero c.pos c.W _
    (fun i hi => read_bit_ctrl_low c h hctrl i hi)

/-! ## ANTI-VACUITY

Everything above would be true of an empty configuration space, a no-op circuit, or a degenerate
layout.  These are the witnesses that it is none of those. -/

/-- The witnessed configuration is NON-DEGENERATE: depth ≥ 2 (a real AND tree, 7 nodes), width
≥ 2, and the word spans ≥ 2 SEGMENTS — so the segment-major layout is genuinely exercised and not
silently flat. -/
theorem cfg3_nondegenerate (f : Nat → Bool) :
    2 ≤ (cfg3 f).d ∧ 2 ≤ (cfg3 f).W ∧ 2 ≤ ((cfg3 f).W - 1) / (cfg3 f).segLen + 1
      ∧ (cfg3 f).segLen < (cfg3 f).W := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 2 ≤ 3; decide
  · show 2 ≤ 6; decide
  · show 2 ≤ (6 - 1) / 3 + 1; decide
  · show 3 < 6; decide

/-- The layout really is SEGMENTED: bit 2 and bit 3 are adjacent in the word but 3 wires apart on
the register, because bit 3 opens a new segment.  A flat layout could not do this. -/
theorem cfg3_layout_is_segmented (f : Nat → Bool) :
    (cfg3 f).pos 0 = 0 ∧ (cfg3 f).pos 1 = 1 ∧ (cfg3 f).pos 2 = 2
      ∧ (cfg3 f).pos 3 = 5 ∧ (cfg3 f).pos 4 = 6 ∧ (cfg3 f).pos 5 = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show posSeg 0 5 1 3 0 = 0; decide
  · show posSeg 0 5 1 3 1 = 1; decide
  · show posSeg 0 5 1 3 2 = 2; decide
  · show posSeg 0 5 1 3 3 = 5; decide
  · show posSeg 0 5 1 3 4 = 6; decide
  · show posSeg 0 5 1 3 5 = 7; decide

/-- The witnessed layout satisfies the injectivity condition — and it is NOT the trivial `W ≤ 1`
disjunct. -/
theorem cfg3_layoutOK : SegLayoutOK 6 1 3 5 := by decide

/-- The entry state used below: only the control (wire 20) and the three address bits are set. -/
def st3 (a : Nat) : Nat → Bool :=
  fun q => if q = 20 then true
           else if q = 10 then a.testBit 0
           else if q = 11 then a.testBit 1
           else if q = 12 then a.testBit 2
           else false

/-- **The six disjointness hypotheses HOLD at the shipped layout**, for ANY entry state whose
AND-tree and target slots are clean.  The layout half is checked, not assumed; the two cleanliness
halves are the caller's obligation and are supplied per state below. -/
theorem segPre3_gen (f : Nat → Bool)
    (hanc : ∀ i, i < 3 → f (13 + i) = false)
    (hword : ∀ j, j < 6 → f (posSeg 0 5 1 3 j) = false) : SegPre (cfg3 f) where
  layout := show SegLayoutOK 6 1 3 5 by decide
  anc_out := by
    show ∀ i j, i < 3 → j < 6 → 13 + i ≠ posSeg 0 5 1 3 j
    intro i j hi hj; interval_cases i <;> interval_cases j <;> decide
  anc_addr := by
    show ∀ i i', i < 3 → i' < 3 → 13 + i ≠ 10 + i'
    intro i i' _ _; omega
  addr_out := by
    show ∀ i j, i < 3 → j < 6 → 10 + i ≠ posSeg 0 5 1 3 j
    intro i j hi hj; interval_cases i <;> interval_cases j <;> decide
  ctrl_out := by
    show ∀ j, j < 6 → 20 ≠ posSeg 0 5 1 3 j
    intro j hj; interval_cases j <;> decide
  ctrl_anc := by
    show ∀ i, i < 3 → 20 ≠ 13 + i
    intro i _; omega
  anc_clean := hanc
  word_clean := hword

/-- The layout precondition HOLDS at the shipped configuration on the address-loaded entry state. -/
theorem segPre3 (a : Nat) : SegPre (cfg3 (st3 a)) :=
  segPre3_gen (st3 a)
    (by intro i hi; interval_cases i <;> simp [st3])
    (by intro j hj; interval_cases j <;> simp [st3, posSeg])

theorem ctrl_held3 (a : Nat) : (st3 a) 20 = true := by simp [st3]

/-- The address really decodes to `a` for `a < 8` — so the reads below are at DISTINCT addresses
and not three copies of one read. -/
theorem addr3 : (cfg3 (st3 0)).addr = 0 ∧ (cfg3 (st3 1)).addr = 1 ∧ (cfg3 (st3 2)).addr = 2 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **★ THE READ VARIES WITH THE ADDRESS** — three distinct addresses give three distinct decoded
words, on the SHIPPED program's `EGate` image.  Together with `read_is_conditioned` (control low ⟹
output 0) this rules out both degenerate readings: a constant write, and a no-op. -/
theorem shipped_read_varies :
    decodeWord (cfg3 (st3 0)) (EGate.applyNat reader3 (st3 0)) = 3
      ∧ decodeWord (cfg3 (st3 1)) (EGate.applyNat reader3 (st3 1)) = 8
      ∧ decodeWord (cfg3 (st3 2)) (EGate.applyNat reader3 (st3 2)) = 13 := by
  have key : ∀ a : Nat, decodeWord (cfg3 (st3 a)) (EGate.applyNat reader3 (st3 a))
      = (cfg3 (st3 a)).word % 2 ^ 6 :=
    fun a => functionalCorrect_reader (cfg3 (st3 a)) ⟨segPre3 a, ctrl_held3 a⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [key 0]; decide
  · rw [key 1]; decide
  · rw [key 2]; decide

/-- **★ The control is load-bearing ON THE SHIPPED PROGRAM**: with wire 20 low the reader writes
nothing, at an address whose table row is non-zero. -/
theorem shipped_control_load_bearing :
    decodeWord (cfg3 (fun _ => false)) (EGate.applyNat reader3 (fun _ => false)) = 0
      ∧ (cfg3 (fun _ => false)).word ≠ 0 := by
  constructor
  · rw [← cfg3_impl (fun _ => false)]
    exact read_is_conditioned _
      (segPre3_gen (fun _ => false) (fun _ _ => rfl) (fun _ _ => rfl)) rfl
  · decide

end FormalRV.Shor.ProgramAdapters.GE2021QROMForall

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.read_is_conditioned
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.cfg3_nondegenerate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.cfg3_layout_is_segmented
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.cfg3_layoutOK
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.segPre3_gen
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.segPre3
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.ctrl_held3
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.addr3
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.shipped_read_varies
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.shipped_control_load_bearing
