/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Functional
  ───────────────────────────────────────────────────
  OBLIGATION DISCHARGED: **`Contract.FunctionalCorrect`** for the segment-major QROM reader, at
  ∀ depth / ∀ width / ∀ layout / ∀ table / ∀ entry state.  Nothing else.

  Every proof below is an APPLICATION of `MeasUncomputeAt`'s existing depth induction.  No induction
  on `d` occurs in this file.

  ## What this module DELIBERATELY does not import

  * `GE2021/QROM/Workspace.lean` — the frame and the AND-tree reset are proved independently of the
    read, and neither column may lean on the other.
  * `FormalRV.Shor.ProgramAdapters.CircEGateRail` / `CircEGateBridge` / `GateLang` — no `Circ`,
    no program.  The shipped program's version is `QROM/Shipped/Functional.lean`.
  * `FormalRV.Shor.ProgramAdapters.EGateFlatten` — no flattener is needed at `EGate` level.

  Verified in isolation with exactly this import list.

  Moved verbatim from `GE2021QROMForall` §3.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Config
import FormalRV.Contract.Instances.EGateIR
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForall

open FormalRV.Contract
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo

set_option autoImplicit false
set_option maxRecDepth 100000

/-- **The per-bit read, control-conditioned.**  Direct instantiation of
`unaryQROMAt_selects_word`; the `c.st c.ctrl &&` is why the control is load-bearing rather than
decorative. -/
theorem read_bit_base (c : SegCfg) (h : SegPre c) (j : Nat) (hj : j < c.W) :
    EGate.applyNat c.impl c.st (c.pos j) = (c.st c.ctrl && c.word.testBit j) := by
  have := unaryQROMAt_selects_word c.pos c.W c.tab c.addrBase c.ancBase h.pos_inj
    c.d c.ctrl c.base c.st h.anc_out h.anc_addr h.addr_out h.ctrl_out h.ctrl_anc h.anc_clean j hj
  rw [show c.impl = unaryQROMAt c.pos c.W c.tab c.addrBase c.ancBase c.d c.ctrl c.base from rfl,
      this, h.word_clean j hj, Bool.false_xor]
  rfl

/-- **The read, with the control HELD**: the reader writes exactly `T[tOff + base + addr]`. -/
theorem read_bit (c : SegCfg) (h : SegPre c) (hctrl : c.st c.ctrl = true)
    (j : Nat) (hj : j < c.W) :
    EGate.applyNat c.impl c.st (c.pos j) = c.word.testBit j := by
  rw [read_bit_base c h j hj, hctrl, Bool.true_and]

/-- **The read, with the control LOW**: the target stays clean.  This is the check whose absence
lets a lookup "pass" while writing nothing unconditionally. -/
theorem read_bit_ctrl_low (c : SegCfg) (h : SegPre c) (hctrl : c.st c.ctrl = false)
    (j : Nat) (hj : j < c.W) :
    EGate.applyNat c.impl c.st (c.pos j) = false := by
  rw [read_bit_base c h j hj, hctrl, Bool.false_and]

/-- **★ FUNCTIONAL CORRECTNESS, ∀ depth / ∀ width / ∀ layout / ∀ table / ∀ entry state.**

The decoded output is `T[tOff + base + addr] mod 2^W`.  The `mod` is not slack: the reader has `W`
target wires, so a table row wider than `W` bits is truncated BY THE CIRCUIT, and writing the
statement without it would be a claim the gadget does not support. -/
theorem functionalCorrect_reader :
    FunctionalCorrect (EGateIR.interp SegCfg.st)
      (fun c => SegPre c ∧ c.st c.ctrl = true)
      (fun c f => decodeWord c f) (fun c => c.word % 2 ^ c.W) SegCfg.impl := by
  rintro c ⟨h, hctrl⟩
  show decodeReg c.pos c.W (EGate.applyNat c.impl c.st) = _
  exact FormalRV.Shor.WindowedCircuit.decodeReg_eq_mod_of_testBit c.pos c.W c.word _
    (fun i hi => read_bit c h hctrl i hi)

/-- The un-truncated form, under the range side condition a caller normally has. -/
theorem functionalCorrect_reader_exact :
    FunctionalCorrect (EGateIR.interp SegCfg.st)
      (fun c => SegPre c ∧ c.st c.ctrl = true ∧ c.word < 2 ^ c.W)
      (fun c f => decodeWord c f) (fun c => c.word) SegCfg.impl := by
  rintro c ⟨h, hctrl, hfit⟩
  rw [functionalCorrect_reader c ⟨h, hctrl⟩]
  exact Nat.mod_eq_of_lt hfit

end FormalRV.Shor.ProgramAdapters.GE2021QROMForall

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.read_bit_base
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.read_bit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.read_bit_ctrl_low
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.functionalCorrect_reader
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.functionalCorrect_reader_exact
