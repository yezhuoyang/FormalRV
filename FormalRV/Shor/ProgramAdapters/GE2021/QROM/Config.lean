/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Config
  ───────────────────────────────────────────────
  SHARED SUPPORT: the reader's CONFIGURATION vocabulary — `SegCfg`, its derived fields, the layout
  precondition `SegPre`, and the output decoder.

  ## Which obligation this discharges

  NONE.  `Contract` obligations are stated about a family `Cfg → C`; this module is that `Cfg`, and
  nothing more.  `impl` is literally `MeasUncomputeAt.unaryQROMAt` at `pos := posSeg …` — no new
  circuit is invented here.

  ## What this module DELIBERATELY does not import

  * `FormalRV.Contract.*` — the configuration is not an obligation; `QROM/Functional.lean` and
    `QROM/Workspace.lean` add `Contract.Instances.EGateIR` on top of this, independently.
  * `FormalRV.Shor.ProgramAdapters.CircEGateRail` / `CircEGateBridge` / `GateLang` — no `Circ`.
    The shipped-program configuration lives in `QROM/Shipped/Config.lean`.

  Moved verbatim from `GE2021QROMForall` §2–§3.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Layout
import FormalRV.Shor.MeasUncomputeAt
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForall

open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## The reader as a configuration-indexed family -/

/-- A call site of the segment-major reader: the twelve layout parameters `unaryQROMSeg` takes,
the table it reads, and the entry state the caller supplies. -/
structure SegCfg where
  /-- Address-register width (the unary tree's depth). -/
  d : Nat
  /-- Output word width. -/
  W : Nat
  /-- Address bit `i` lives at `addrBase + i`. -/
  addrBase : Nat
  /-- AND-tree ancilla `i` lives at `ancBase + i`. -/
  ancBase : Nat
  /-- Base index of the segment-major output layout. -/
  posBase : Nat
  /-- Stride WITHIN a segment. -/
  posStride : Nat
  /-- Bits per segment. -/
  segLen : Nat
  /-- Stride BETWEEN segments. -/
  segStride : Nat
  /-- The sub-tree control wire. -/
  ctrl : Nat
  /-- Covered address base of this sub-tree (`0` at the root). -/
  base : Nat
  /-- Table offset: the gadget reads `T[tOff + base + addr]`. -/
  tOff : Nat
  /-- The table. -/
  tbl : Nat → Nat
  /-- The caller's entry state. -/
  st : Nat → Bool

namespace SegCfg

/-- Where word bit `j` is written. -/
def pos (c : SegCfg) : Nat → Nat := posSeg c.posBase c.segStride c.posStride c.segLen

/-- The table as `unaryQROMAt` consumes it — the `tOff` shift folded in. -/
def tab (c : SegCfg) : Nat → Nat := fun a => c.tbl (c.tOff + a)

/-- The address the entry state presents. -/
def addr (c : SegCfg) : Nat := decodeReg (fun i => c.addrBase + i) c.d c.st

/-- The word the reader is specified to write: `T[tOff + base + addr]`. -/
def word (c : SegCfg) : Nat := c.tab (c.base + c.addr)

/-- **The implementation** — the repo's own position-parameterized measured QROM. -/
def impl (c : SegCfg) : EGate :=
  unaryQROMAt c.pos c.W c.tab c.addrBase c.ancBase c.d c.ctrl c.base

end SegCfg

/-- **The layout precondition**: `unaryQROMAt_selects_word`'s six disjointness/cleanliness
hypotheses (read verbatim off `MeasUncomputeAt.lean:259-272`), plus the injectivity condition and
the clean-target condition a WRITE (as opposed to an XOR) needs.

Every field is load-bearing; `QROM/Witness/Reader.lean` refutes the ones a reader might take for
bookkeeping. -/
structure SegPre (c : SegCfg) : Prop where
  /-- `hpos_inj`, in decidable form. -/
  layout : SegLayoutOK c.W c.posStride c.segLen c.segStride
  /-- H1: ancillas are off the word. -/
  anc_out : ∀ i j, i < c.d → j < c.W → c.ancBase + i ≠ c.pos j
  /-- H2: ancillas are off the address register. -/
  anc_addr : ∀ i i', i < c.d → i' < c.d → c.ancBase + i ≠ c.addrBase + i'
  /-- H3: the address register is off the word. -/
  addr_out : ∀ i j, i < c.d → j < c.W → c.addrBase + i ≠ c.pos j
  /-- H4: the control is off the word. -/
  ctrl_out : ∀ j, j < c.W → c.ctrl ≠ c.pos j
  /-- H5: the control is off the ancillas. -/
  ctrl_anc : ∀ i, i < c.d → c.ctrl ≠ c.ancBase + i
  /-- H6: the ancillas enter clean. -/
  anc_clean : ∀ i, i < c.d → c.st (c.ancBase + i) = false
  /-- The target word enters clean, so the XOR is a WRITE. -/
  word_clean : ∀ j, j < c.W → c.st (c.pos j) = false

/-- `hpos_inj` for this configuration. -/
theorem SegPre.pos_inj {c : SegCfg} (h : SegPre c) :
    ∀ j k, j < c.W → k < c.W → c.pos j = c.pos k → j = k :=
  posSeg_injective c.posBase c.segStride c.posStride c.segLen c.W h.layout

/-- The output decoder: read the `W`-bit word back out of the segment-major slots. -/
def decodeWord (c : SegCfg) (f : Nat → Bool) : Nat := decodeReg c.pos c.W f

end FormalRV.Shor.ProgramAdapters.GE2021QROMForall

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.SegPre.pos_inj
