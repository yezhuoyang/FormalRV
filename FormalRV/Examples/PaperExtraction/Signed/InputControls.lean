import FormalRV.Examples.PaperExtraction.Signed.Automatic

namespace FormalRV.Examples.PaperExtraction.Signed.InputControls
open Automatic
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def changedDecoder := machineInput.map (fun field ↦
  if field.1 == "decoder_latency_ns" then (field.1, field.2 + 1) else field)

theorem changed_decoder_refused : ¬ changedDecoder.Perm machineFields := by decide +kernel

def changedBudget := specificationInput.map (fun field ↦
  if field.1 == "runtime_ns_max" then (field.1, field.2 + 1) else field)

theorem changed_budget_refused : ¬ changedBudget.Perm specFields := by decide +kernel

def localContract := "spec probe:\n  resource { qubits: 1 total, runtime: 1 ns }\n"

-- These are executable tests of the elaboration/parser boundary, not kernel theorems.
-- In particular, they introduce no proposition that downstream resource proofs can use.
run_cmd do
  let read := FormalRV.QParamSpecSys.SpecificationInput.read
  if (read localContract "").isOk then
    throwError "undeclared contract was accepted"
  unless (read localContract "gadget probe[data: 1](q) spans 1 ns:\n").isOk do
    throwError "contract for an actual target gadget was rejected"
  if (read (localContract ++ "gadget probe[data: 1](q) spans 1 ns:\n") "").isOk then
    throwError "specification input declared its own gadget"
  Lean.logInfo "PASS: undeclared, declared, and self-declared specification scope controls"

#verify_clean changed_decoder_refused
#verify_clean changed_budget_refused
end FormalRV.Examples.PaperExtraction.Signed.InputControls
