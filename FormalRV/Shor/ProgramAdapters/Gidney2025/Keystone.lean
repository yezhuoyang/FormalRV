/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Keystone
  ─────────────────────────────────────────────────
  THE SEAM between the frozen Gidney 2025 program and the certified keystone — Gidney2025's
  INSTANTIATION of the paper-agnostic weld, and nothing else.

  `Shor/Program/Gidney2025Direct.lean` defines the modular exponentiation as a `Circ` program whose
  every modular addition is the gadget `gidneyModAddRegMeasKeep`.  `Arithmetic/ModAddReg/Gidney/`
  certifies the `EGate` object `gidneyModAddRegMeasured` — functional, workspace (×3), layout, cost.
  This module is the arrow between them, and it lives HERE because of rule R8: `Shor/Program/` may
  not import proofs, so the weld must be adapter-side.

  ## ★ THIS FILE NO LONGER DEFINES THE WELD

  It used to hold `Weld` plus five transports whose statements and proofs mentioned no Gidney2025
  identifier, and whose single Gidney2025 import was used by no proof term.  GE2021 had grown an
  independent copy of the same idea (`GE2021/QROM/Shipped/Lowering.lean`'s `LowersToReader`, with
  four hand-written transports).  Two developments, one idea, nine transports.

  All of it now lives ONCE in `ProgramAdapters/CircEGateWeld.lean`, beside `CircEGateRail` which it
  rides.  This module re-exports it into the `Gidney2025Keystone` namespace so the paper's own
  modules — `Weld.lean` (discharge by `decide`), `Instances.lean`, `ForallCertificates.lean`,
  `Shipped.lean` — read exactly as before, and so that the Gidney2025-specific narrative above has
  a home.  The gates moved with the proofs: they are in `CircEGateWeld.lean`.

  What each re-exported name means is documented at its definition; briefly:

      Weld env aenv Pre prog egate := ∀ c, Pre c → eflat (toEGate env aenv (prog c)) = eflat (egate c)

  with `functionalCorrect_of_weld`, `returnsZero_of_weld`, `resetSafe_of_weld`,
  `restoresBorrowed_of_weld` (each additionally needing `mzFragment`), and `tcount_of_weld` (which
  needs the weld and nothing else, because resource is a property of the emitted term).

  ⚠ HONEST STATUS, unchanged: the transports are proved outright; the WELD is a hypothesis here.
  It is discharged by kernel `decide` at three settings in `Gidney2025/Weld.lean` and symbolically
  at ∀ width in `Gidney2025/Forall.lean`.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateWeld

namespace FormalRV.Shor.ProgramAdapters.Gidney2025Keystone

/-! The paper-agnostic weld and its transports, under Gidney2025's own namespace.  One definition
repo-wide; see `ProgramAdapters/CircEGateWeld.lean`. -/

export FormalRV.Shor.ProgramAdapters.CircEGateWeld
  (Weld functionalCorrect_of_weld returnsZero_of_weld resetSafe_of_weld restoresBorrowed_of_weld
   tcount_of_weld)

end FormalRV.Shor.ProgramAdapters.Gidney2025Keystone
