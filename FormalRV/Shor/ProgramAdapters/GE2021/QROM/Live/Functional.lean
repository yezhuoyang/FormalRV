/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Live.Functional
  ────────────────────────────────────────────────────────
  OBLIGATION DISCHARGED: **`Contract.FunctionalCorrect`** for the GE2021 lookup reader **at the
  configuration `ge2021FullShor` actually calls**.  Nothing else.

  This is not a new proof.  It is `Shipped/Functional.lean`'s ∀-parameter
  `functionalCorrect_of_lowersToReader` instantiated at `Live/Config.lean`'s configuration — which
  is the whole point of having stated that theorem generically.  The only new input is
  `live_lowersToReader`, discharged by `decide` on a 43-atom flattening.

  See `Live/Config.lean` for why the shipped `cfg3` configuration was the wrong one.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Live.Config
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Functional
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForall

open FormalRV.Contract
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)

set_option autoImplicit false
set_option maxRecDepth 100000

/-- **★★★ THE READ, ON THE PROGRAM THE PAPER CHAIN ACTUALLY RUNS.**

At every entry state satisfying the layout precondition, the `Circ` program reached through
`gidneyGadgets` at the string `"unaryQROMSeg"` — instantiated at the environment `gLaRunwayAt`
supplies at `fullEnvG` — decodes to the table word `T[tOff + base]` truncated to `W` bits. -/
theorem progLive_functionalCorrect :
    FunctionalCorrect (CircIR.denoteInterp liveEnv arrs id)
      (fun s => SegPre (cfgLive s.1) ∧ (cfgLive s.1).st (cfgLive s.1).ctrl = true)
      (fun s t => decodeWord (cfgLive s.1) (Prod.fst t))
      (fun s => (cfgLive s.1).word % 2 ^ (cfgLive s.1).W)
      (fun _ => progLive) :=
  functionalCorrect_of_lowersToReader liveEnv arrs id
    (fun s => cfgLive s.1) (fun _ => progLive)
    (fun _ => progLive_mzFragment) (fun _ => rfl) (fun _ => live_lowersToReader _)

end FormalRV.Shor.ProgramAdapters.GE2021QROMForall

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.progLive_functionalCorrect
