import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25BorrowedInputs
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25StorageFacts
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25LocalSource
import FormalRV.QParamSpecSys.CallTemplateSynthesis

/-! The extraction region's canonical named storage and primitive-memory contract, assembled
from saved proofs. Source-call/service assembly and physical protocol/SSA admission remain
separate; registering this template does not by itself admit a caller. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25LocalContract
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25LocalMemory
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000
#eval IO.FS.writeFile "compiler/_scratch/resource-review/surface25-contract-stage.txt" "storage"

def storage : CallLifetimeContract.Certificate timing program.env fields
    "surfaceRound" 0 202175 bodyOps := PermutedPrimitiveStorage.ofCachedRun (fields := fields)
  (name := "surfaceRound") (start := 0) (finish := 202175)
  executed events Surface25BorrowedInputs.input_permutation Surface25BorrowedInputs.local_inputs
  Surface25StorageFacts.budget Surface25StorageFacts.named
  0 Surface25StorageFacts.named_return Surface25Memory.memory.uniqueInputs
  (by exact Surface25LocalMemory.exact_peak.le.trans (by decide +kernel))
  (by decide +kernel) (by decide +kernel) Surface25StorageFacts.windows
  Surface25StorageFacts.preserved
  (congrArg List.length Surface25StorageFacts.private_returns)
  Surface25StorageFacts.ready

#eval IO.FS.writeFile "compiler/_scratch/resource-review/surface25-contract-stage.txt" "local proof"

def localProof := CallContractAssembly.LocalProof.ofStorage storage
#eval IO.FS.writeFile "compiler/_scratch/resource-review/surface25-contract-stage.txt" "template"
def template := CallTemplateSynthesis.Template.ofProof localProof
#eval IO.FS.writeFile "compiler/_scratch/resource-review/surface25-contract-stage.txt" "canonical equalities"

theorem canonical_storage : CallLifetimeContract.certify timing program.env fields
    "surfaceRound" 0 202175 bodyOps = some storage := CallLifetimeContract.certify_eq storage

theorem canonical_template : CallTemplateSynthesis.seed timing fields program.env
    "surfaceRound" 0 202175 bodyOps (bodyOps.map CallMemory.Action.primitive) = some template :=
  CallTemplateSynthesis.seed_eq template
#eval IO.FS.writeFile "compiler/_scratch/resource-review/surface25-contract-stage.txt" "resource facts"

theorem exact_peak : localProof.memory.final.peak = 1133 := by
  have peak := PermutedPrimitiveStorage.ofCachedRun_peak (fields := fields)
    (name := "surfaceRound") (start := 0) (finish := 202175)
    executed events Surface25BorrowedInputs.input_permutation Surface25BorrowedInputs.local_inputs
    Surface25StorageFacts.budget Surface25StorageFacts.named
    0 Surface25StorageFacts.named_return Surface25Memory.memory.uniqueInputs
    (by exact Surface25LocalMemory.exact_peak.le.trans (by decide +kernel))
    (by decide +kernel) (by decide +kernel) Surface25StorageFacts.windows
    Surface25StorageFacts.preserved
    (congrArg List.length Surface25StorageFacts.private_returns)
    Surface25StorageFacts.ready
  exact peak.trans Surface25LocalMemory.exact_peak
#eval IO.FS.writeFile "compiler/_scratch/resource-review/surface25-contract-stage.txt" "private-return fact"

theorem no_private_returns : CallLifetimeContract.retained
    (SourceServices.localInputs program.env bodyOps) storage.ledger = [] := by
  exact List.eq_nil_of_length_eq_zero storage.returnedCount
#eval IO.FS.writeFile "compiler/_scratch/resource-review/surface25-contract-stage.txt" "return-readiness fact"

theorem ready : storage.ledger.live.all (fun lease ↦ decide (lease.busyUntil ≤ 202175)) = true :=
  storage.returnReady
#eval IO.FS.writeFile "compiler/_scratch/resource-review/surface25-contract-stage.txt" "source and proof gates"

theorem exact_source : Materialize.Expands program.gadgets program.witness
    (Surface25LocalSource.gadget.formals.zip
      (Surface25LocalSource.args.map (FormalRV.QEC.Parametric.IdxExpr.eval program.env)))
    ["surfaceRound"] 0 Surface25LocalSource.gadget.body template.ops := Surface25LocalSource.source

#verify_clean storage
#verify_clean localProof
#verify_clean template
#verify_clean canonical_storage
#verify_clean canonical_template
#verify_clean exact_peak
#verify_clean no_private_returns
#verify_clean ready
#verify_clean exact_source
end FormalRV.Audit.SystemPaperInputs.Surface25LocalContract
