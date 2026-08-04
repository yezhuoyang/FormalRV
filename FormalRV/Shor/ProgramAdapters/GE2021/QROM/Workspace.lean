/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Workspace
  ──────────────────────────────────────────────────
  OBLIGATIONS DISCHARGED: **`Contract.RestoresBorrowed`** (the frame) and **`Contract.ResetSafe`**
  (the AND-tree comes back to `0`) for the segment-major QROM reader, at ∀ parameters.  Nothing
  else.

  Both are UNCONDITIONAL — no precondition at all — which is exactly why they belong in their own
  module: nothing in the workspace column needs the read, the layout precondition, or the address.

  ## What this module DELIBERATELY does not import

  * `GE2021/QROM/Functional.lean` — the workspace column is independent of the value column.
  * `FormalRV.Shor.ProgramAdapters.CircEGateRail` / `CircEGateBridge` / `GateLang` — no `Circ`.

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

/-- **The reader's workspace roles.**  `borrowed` is the INFINITE frame — every wire that is
neither a word slot nor an AND-ancilla — which is exactly `Contract.Obligation` §3's observation
that the frame condition IS `RestoresBorrowed` at an infinite role.  `reset` is the AND-tree, the
first genuinely non-vacuous use of that slot on a real gadget. -/
def readerRoles : WorkspaceRoles SegCfg (Nat → Bool) where
  clean := fun _ _ => False
  borrowed := fun c o => ∃ p, (∀ j, j < c.W → p ≠ c.pos j)
    ∧ (∀ i, i < c.d → p ≠ c.ancBase + i) ∧ o = EGateIR.wire p
  reset := fun c o v => (∃ i, i < c.d ∧ o = EGateIR.wire (c.ancBase + i)) ∧ v = 0

/-- **★ THE FRAME, ∀ parameters** — `unaryQROMAt_frame`, as `RestoresBorrowed`.  No precondition at
all: the frame of this gadget is unconditional. -/
theorem restoresBorrowed_reader :
    RestoresBorrowed (EGateIR.interp SegCfg.st) (fun _ => True) readerRoles SegCfg.impl := by
  rintro c _ o ⟨p, hw, ha, rfl⟩
  show (if EGate.applyNat c.impl c.st p then 1 else 0) = (if c.st p then 1 else 0)
  rw [show c.impl = unaryQROMAt c.pos c.W c.tab c.addrBase c.ancBase c.d c.ctrl c.base from rfl,
      unaryQROMAt_frame c.pos c.W c.tab c.addrBase c.ancBase c.d c.ctrl c.base c.st p hw ha]

/-- **★ THE ADDRESS IS PRESERVED, ∀ parameters** — the corollary a lookup caller actually needs,
read off the frame at `p := addrBase + i`. -/
theorem address_preserved (c : SegCfg) (h : SegPre c) (i : Nat) (hi : i < c.d) :
    EGate.applyNat c.impl c.st (c.addrBase + i) = c.st (c.addrBase + i) :=
  unaryQROMAt_frame c.pos c.W c.tab c.addrBase c.ancBase c.d c.ctrl c.base c.st (c.addrBase + i)
    (fun j hj => h.addr_out i j hi hj)
    (fun i' hi' => fun heq => h.anc_addr i' i hi' hi heq.symm)

/-- **★ THE ANCILLAS ARE CLEARED, ∀ parameters** — `unaryQROMAt_anc_cleared`, as `ResetSafe`.
Zero side conditions: the measurement-based uncompute clears its tree from ANY input state. -/
theorem resetSafe_reader :
    ResetSafe (EGateIR.interp SegCfg.st) (fun _ => True) readerRoles SegCfg.impl := by
  rintro c _ o v ⟨⟨i, hi, rfl⟩, rfl⟩
  show (if EGate.applyNat c.impl c.st (c.ancBase + i) then 1 else 0) = 0
  rw [show c.impl = unaryQROMAt c.pos c.W c.tab c.addrBase c.ancBase c.d c.ctrl c.base from rfl,
      unaryQROMAt_anc_cleared c.pos c.W c.tab c.addrBase c.ancBase c.d c.ctrl c.base c.st i hi]
  rfl

end FormalRV.Shor.ProgramAdapters.GE2021QROMForall

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.restoresBorrowed_reader
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.address_preserved
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.resetSafe_reader
