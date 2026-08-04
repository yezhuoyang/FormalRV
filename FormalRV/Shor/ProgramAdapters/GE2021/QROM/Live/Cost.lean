/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Live.Cost
  ──────────────────────────────────────────────────
  OBLIGATION DISCHARGED: the **Toffoli count** of the SHIPPED QROM reader, at the configuration
  `ge2021FullShor` actually calls.  Nothing else.

  ## ★ This is a TRANSPLANT, not a proof

  The count was already proved, in full generality, on the repo's circuit object:

      MeasUncomputeAt.toffoli_unaryQROMAt :
        EGate.toffoli (unaryQROMAt pos W T addrBase ancBase d ctrl base) = 2 ^ d - 1

  at EVERY depth, width, layout and table.  And `SegCfg.impl` (QROM/Config.lean:83) IS
  `unaryQROMAt` at the configuration's fields — not a lookalike.

  So the program's count needs no induction over `Circ.instantiate` and no fuel bookkeeping.  It
  needs exactly one thing that was missing: that a COUNT survives the `eflat` quotient, the way
  `EGateFlatten.applyNat_eq_of_eflat_eq` already made the ACTION survive it.  That is
  `CircEGateRail.toffoli_eq_of_eflat_eq`, and with it the shipped program inherits the count from
  the theorem the repo already had.

  I had started writing a fresh `∀ fuel, 6d+5 ≤ fuel` induction before checking whether the count
  existed.  It did.  The lesson is the standing one: grep before proving.

  ## Separation

  ONE obligation.  No `*.Layout`, no `*.Functional`, no `*.Workspace`.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Live.Config
import FormalRV.Shor.MeasUncomputeAt
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForall

open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.CircEGateRail
open FormalRV.Shor.ProgramAdapters.EGateFlatten

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## The reader's count, from the repo's own theorem -/

/-- **The reader costs `2^d - 1` Toffolis** — `toffoli_unaryQROMAt` at this configuration's
fields, unfolded through `SegCfg.impl`.  No new argument. -/
theorem readerLive_toffoli : EGate.toffoli readerLive = 2 ^ 3 - 1 :=
  toffoli_unaryQROMAt _ _ _ _ _ _ _ _

/-- **★★★ THE SHIPPED PROGRAM'S QROM COSTS `2^d - 1` TOFFOLIS.**

The program's `EGate` image and the reader are DIFFERENT terms — they differ by `.seq` association
and `Gate.I` padding — but they flatten to the same 43 atoms (`live_eflat_eq`), and a count cannot
tell those apart.  So the count transports. -/
theorem progLive_toffoli :
    EGate.toffoli (toEGate liveEnv arrs progLive) = 2 ^ 3 - 1 := by
  rw [toffoli_eq_of_eflat_eq live_eflat_eq]
  exact readerLive_toffoli

/-- **★ ANTI-VACUITY.**  `2^3 - 1 = 7`, not zero — the gadget really does emit Toffolis, so the
count above is not the trivially-true statement about an empty circuit. -/
theorem progLive_toffoli_nonzero :
    EGate.toffoli (toEGate liveEnv arrs progLive) = 7 ∧ (0 : Nat) < 7 := by
  refine ⟨?_, by decide⟩
  rw [progLive_toffoli]
  decide

end FormalRV.Shor.ProgramAdapters.GE2021QROMForall

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.readerLive_toffoli
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.progLive_toffoli
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.progLive_toffoli_nonzero
