/-
  FormalRV.Shor.ProgramAdapters.GE2021.Adder.Functional
  ────────────────────────────────────────────────────
  OBLIGATION DISCHARGED: **`Contract.FunctionalCorrect`** for GE2021's library Cuccaro adder,
  and nothing else.

  ## What this module DELIBERATELY does not import

  * `GE2021/Adder/Workspace.lean`, `GE2021/Adder/Layout.lean`, `GE2021/Adder/Witness.lean` — the
    four columns are independently provable; importing one must not drag in the others.
  * `FormalRV.Shor.Program.GE2021Paper` — no paper module is needed to state or prove the adder's
    functional correctness.
  * `FormalRV.Contract.Instances.CircIR`'s layout API (`confinedTo`) is not used here.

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

/-- **★★ FUNCTIONAL CORRECTNESS OF THE PROGRAM'S ADDER.**  The augend register decodes to the sum,
for every call site satisfying the adder's own precondition.  Transported from
`AdderContract.functionalCorrect`; no arithmetic is re-proved here. -/
theorem libAdder_functionalCorrect (env : VarEnv) :
    FunctionalCorrect (CircIR.interp env AddSite.f) (Pre cuccaroAdder)
      (decode cuccaroAdder) (eval cuccaroAdder) libAdder :=
  functionalCorrect_transport cuccaroAdder (CircIR.interp env AddSite.f) libAdder
    (fun _ => rfl) (fun c hc => libAdder_sameAction env c hc)

end FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate.libAdder_functionalCorrect
