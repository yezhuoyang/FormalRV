/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Config
  ───────────────────────────────────────────────────────
  SHARED SUPPORT: the SHIPPED reader's configuration — `segEnv`'s twelve parameters, verbatim, and
  the frozen library's table read through `arrs` rather than transcribed.

  ## Which obligation this discharges

  NONE.  It only names the configuration at which the ∀-parameter reader is instantiated.

  ## What this module DELIBERATELY does not import

  * `FormalRV.Shor.ProgramAdapters.CircEGateRail` / `EGateFlatten` — the `Circ`→`EGate` lowering
    is `QROM/Shipped/Lowering.lean`'s job, not this file's.
  * `GE2021/QROM/Functional.lean` and `GE2021/QROM/Workspace.lean` — a configuration must not carry
    an obligation.

  Moved verbatim from `GE2021QROMForall` §5.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Config
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForall

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.BQAlgo

set_option autoImplicit false
set_option maxRecDepth 100000

/-- The frozen library's table, read through `arrs` rather than transcribed. -/
def tblT : Nat → Nat :=
  fun a => (GExpr.idx "T" (.lit a)).eval [] FormalRV.Shor.Program.GidneyPrograms.arrs

/-- The shipped reader's configuration: `segEnv`'s twelve parameters, verbatim. -/
def cfg3 (f : Nat → Bool) : SegCfg :=
  { d := 3, W := 6, addrBase := 10, ancBase := 13, posBase := 0, posStride := 1,
    segLen := 3, segStride := 5, ctrl := 20, base := 0, tOff := 0, tbl := tblT, st := f }

/-- The `EGate` reader that configuration denotes. -/
def reader3 : EGate := (cfg3 (fun _ => false)).impl

theorem cfg3_impl (f : Nat → Bool) : (cfg3 f).impl = reader3 := rfl

end FormalRV.Shor.ProgramAdapters.GE2021QROMForall

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.cfg3_impl
