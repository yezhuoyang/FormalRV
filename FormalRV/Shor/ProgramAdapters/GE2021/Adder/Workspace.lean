/-
  FormalRV.Shor.ProgramAdapters.GE2021.Adder.Workspace
  ───────────────────────────────────────────────────
  OBLIGATIONS DISCHARGED: **`Contract.RestoresBorrowed`** and **`Contract.PreservesInvariant`**
  for GE2021's library Cuccaro adder.  Nothing else.

  ## What this module DELIBERATELY does not import

  * `GE2021/Adder/Functional.lean` — the workspace column does not depend on the value column;
    that independence is the point of the split.
  * `GE2021/Adder/Layout.lean`, `GE2021/Adder/Witness.lean`.
  * `FormalRV.Shor.Program.GE2021Paper`.

  Moved verbatim from `GE2021AdderCertificate` §3.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Adder.Anchor
import FormalRV.Arithmetic.AdderContract
import FormalRV.Arithmetic.AdderContractBackends
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Contract
open FormalRV.Arithmetic.AdderContract

set_option autoImplicit false
set_option maxRecDepth 40000

/-- **The borrowed workspace is restored** — the addend register bit-for-bit AND the whole frame
outside the block, in one certificate.  Transported along the same agreement. -/
theorem libAdder_restoresBorrowed (env : VarEnv) :
    RestoresBorrowed (CircIR.interp env AddSite.f) (Pre cuccaroAdder)
      (roles cuccaroAdder) libAdder :=
  SameAction.restoresBorrowed (libAdder_sameAction env) (fun _ => rfl)
    (restoresBorrowed cuccaroAdder)

/-- **The workspace invariant is re-established**, so repeated calls are in contract — which is what
`gRunwayAdd` needs, since it calls this once per carry-runway piece. -/
theorem libAdder_preservesInvariant (env : VarEnv) :
    PreservesInvariant (CircIR.interp env AddSite.f) (Pre cuccaroAdder)
      (ancInv cuccaroAdder) libAdder :=
  SameAction.preservesInvariant (libAdder_sameAction env) (fun _ => rfl)
    (preservesInvariant cuccaroAdder)

end FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate.libAdder_restoresBorrowed
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate.libAdder_preservesInvariant
