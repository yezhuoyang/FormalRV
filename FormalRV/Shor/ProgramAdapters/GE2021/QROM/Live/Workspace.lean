/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Live.Workspace
  ───────────────────────────────────────────────────────
  OBLIGATIONS DISCHARGED: **`Contract.RestoresBorrowed`** and **`Contract.ResetSafe`** for the
  GE2021 lookup reader **at the configuration `ge2021FullShor` actually calls**.  Nothing else.

  Both are `Shipped/Workspace.lean`'s ∀-parameter theorems instantiated at `Live/Config.lean`'s
  configuration, on the same single new input (`live_lowersToReader`) the functional column uses.

  Kept apart from `Live/Functional.lean` deliberately: a consumer that needs the footprint claim
  must not be made to import the read.  See `FormalRV/Contract/README.md`, "the tier is the
  obligation, not the gadget".
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Live.Config
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Workspace
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForall

open FormalRV.Contract
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)

set_option autoImplicit false
set_option maxRecDepth 100000

/-- **★ The reader restores every borrowed wire**, at the live configuration: anything that is
neither an output position nor an AND-tree ancilla comes back unchanged. -/
theorem progLive_restoresBorrowed :
    RestoresBorrowed (CircIR.denoteInterp liveEnv arrs id) (fun _ => True)
      (WorkspaceRoles.pull Prod.fst
        { clean := fun _ _ => False
          borrowed := fun s o => ∃ p, (∀ j, j < (cfgLive s.1).W → p ≠ (cfgLive s.1).pos j)
            ∧ (∀ i, i < (cfgLive s.1).d → p ≠ (cfgLive s.1).ancBase + i) ∧ o = EGateIR.wire p
          reset := fun s o v => (∃ i, i < (cfgLive s.1).d
            ∧ o = EGateIR.wire ((cfgLive s.1).ancBase + i)) ∧ v = 0 })
      (fun _ => progLive) :=
  restoresBorrowed_of_lowersToReader liveEnv arrs id
    (fun s => cfgLive s.1) (fun _ => progLive)
    (fun _ => progLive_mzFragment) (fun _ => rfl) (fun _ => live_lowersToReader _)

/-- **★ The AND-tree ancillae are returned to `|0⟩`**, at the live configuration — the measured
uncompute really does clear them. -/
theorem progLive_resetSafe :
    ResetSafe (CircIR.denoteInterp liveEnv arrs id) (fun _ => True)
      (WorkspaceRoles.pull Prod.fst
        { clean := fun _ _ => False
          borrowed := fun s o => ∃ p, (∀ j, j < (cfgLive s.1).W → p ≠ (cfgLive s.1).pos j)
            ∧ (∀ i, i < (cfgLive s.1).d → p ≠ (cfgLive s.1).ancBase + i) ∧ o = EGateIR.wire p
          reset := fun s o v => (∃ i, i < (cfgLive s.1).d
            ∧ o = EGateIR.wire ((cfgLive s.1).ancBase + i)) ∧ v = 0 })
      (fun _ => progLive) :=
  resetSafe_of_lowersToReader liveEnv arrs id
    (fun s => cfgLive s.1) (fun _ => progLive)
    (fun _ => progLive_mzFragment) (fun _ => rfl) (fun _ => live_lowersToReader _)

end FormalRV.Shor.ProgramAdapters.GE2021QROMForall

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.progLive_restoresBorrowed
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.progLive_resetSafe
