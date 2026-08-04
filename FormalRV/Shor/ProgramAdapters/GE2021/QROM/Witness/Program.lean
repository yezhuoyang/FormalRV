/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Witness.Program
  ────────────────────────────────────────────────────────
  OBLIGATION DISCHARGED: **ANTI-VACUITY** at `Circ` level — the identified object is a real 43-atom
  measured circuit (not an identity two flattenings would trivially share), the shipped program is
  FULLY INLINED at its fuel (a residual `.call` would read as the identity and make every
  program-side theorem a no-op), and the read varies with the address ON THE PROGRAM.

  ★ WITNESS is a SINK: nothing imports this file.

  ## What this module DELIBERATELY does not import

  * `GE2021/QROM/Shipped/Functional.lean` and `GE2021/QROM/Shipped/Workspace.lean` — the
    non-vacuity checks route through the LOWERING and the `EGate`-level witnesses, not through the
    obligations, so a broken obligation cannot make its own witness pass.

  Moved verbatim from `GE2021QROMForall` §5 (`eSeg_eflat_length`) and §7.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Lowering
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Witness.Reader
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForall

open FormalRV.Contract
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.CircEGateRail
open FormalRV.Shor.ProgramAdapters.EGateFlatten

set_option autoImplicit false
set_option maxRecDepth 100000

/-- The atom list is 43 long — the object being identified is a real 43-gate measured circuit, not
an identity that any two flattenings would trivially share. -/
theorem eSeg_eflat_length : (eflat eSeg).length = 43 := by decide

/-- The paired fuel obligation, restated here so this module's claims carry it: at fuel 23 the
shipped reader is fully inlined.  A residual `.call` reads as the IDENTITY under BOTH `Circ.denote`
and `EGate.applyNat`, so without this every program-side theorem would be a no-op. -/
theorem shipped_fully_inlined : segProg.hasCall = false := segProg_hasCall

/-- …and the same three reads on the `Circ` PROGRAM, through the rail. -/
theorem shipped_program_read_varies :
    decodeWord (cfg3 (st3 0))
        (Circ.denote segEnv FormalRV.Shor.Program.GidneyPrograms.arrs segProg
          (st3 0, fun _ => false)).1 = 3
      ∧ decodeWord (cfg3 (st3 1))
        (Circ.denote segEnv FormalRV.Shor.Program.GidneyPrograms.arrs segProg
          (st3 1, fun _ => false)).1 = 8 := by
  constructor
  · rw [segProg_denote (st3 0, fun _ => false)]; exact shipped_read_varies.1
  · rw [segProg_denote (st3 1, fun _ => false)]; exact shipped_read_varies.2.1

end FormalRV.Shor.ProgramAdapters.GE2021QROMForall

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.eSeg_eflat_length
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.shipped_fully_inlined
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.shipped_program_read_varies
