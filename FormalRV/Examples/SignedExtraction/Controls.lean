import FormalRV.Examples.SignedExtraction.five_negative
import FormalRV.Examples.SignedExtraction.five
import FormalRV.Examples.SignedExtraction.yy
import FormalRV.Compile.Extraction.ExtractionMeasurementCount

/-!
# Negative controls for the signed-extraction checker

This module checks that the committed `five.sysprog` and `five_negative.sysprog` artifacts are the programs certified
in `five` and `five_negative` (`five_artifact_current`, `five_negative_artifact_current`), and that the
signed-extraction checker refuses mutated operation lists: a dropped sign gate (`missing_sign_refused`), a wrong
controlled axis, a missing or early decoder, missing zero or plus preparations, missing measurements and truncated
rounds (`wrong_controlled_axis_refused`, ..., `truncated_rounds_refused`). It also proves the measurement counts
`complete_measurement_count` and `eight_measurements`.
-/

namespace FormalRV.Examples.SignedExtraction.Controls
open FormalRV.System.SysProg FormalRV.Compile
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_def currentFive from "FormalRV/Examples/SignedExtraction/five.sysprog"
sys_def currentFiveNegative from "FormalRV/Examples/SignedExtraction/five_negative.sysprog"

theorem five_artifact_current : currentFive = five.program := by rfl
theorem five_negative_artifact_current : currentFiveNegative = five_negative.program := by rfl

def withoutSign := five_negative.dataOps.filter (fun op ↦ op.kind != .gate1q 3)

theorem missing_sign_refused :
    SignedExtraction.check five_negative.source five_negative.code five_negative.timing
      five_negative.program.env withoutSign five_negative.decoder
      (withoutSign ++ [five_negative.decoder]) = false := by decide +kernel

def wrongY := yy.dataOps.map fun op ↦
  if op.kind = .gate2q 2 then
    { op with kind := .gate2q 0, qubits := op.qubits.map (fun site ↦ {site with pauli := none}) }
  else op

theorem wrong_controlled_axis_refused :
    SignedExtraction.check yy.source yy.code yy.timing yy.program.env wrongY yy.decoder
      (wrongY ++ [yy.decoder]) = false := by decide +kernel

theorem missing_decoder_refused :
    SignedExtraction.check yy.source yy.code yy.timing yy.program.env yy.dataOps yy.decoder
      yy.dataOps = false := by decide +kernel

theorem early_decoder_refused :
    SignedExtraction.check yy.source yy.code yy.timing yy.program.env yy.dataOps
      {yy.decoder with startAt := ⟨.lit 0, .ns⟩}
      (yy.dataOps ++ [{yy.decoder with startAt := ⟨.lit 0, .ns⟩}]) = false := by decide +kernel

def withoutReset := yy.dataOps.filter fun op ↦
  match op.kind with | .requestAncilla _ => false | _ => true

theorem missing_zero_preparation_refused :
    SignedExtraction.check yy.source yy.code yy.timing yy.program.env withoutReset yy.decoder
      (withoutReset ++ [yy.decoder]) = false := by decide +kernel

def withoutH := yy.dataOps.filter (fun op ↦ op.kind != .gate1q 0)

theorem missing_plus_preparation_refused :
    SignedExtraction.check yy.source yy.code yy.timing yy.program.env withoutH yy.decoder
      (withoutH ++ [yy.decoder]) = false := by decide +kernel

def withoutMeasurements := yy.dataOps.filter (fun op ↦ !ExtractionMeasurementCount.measured op)

theorem missing_measurement_refused :
    SignedExtraction.check yy.source yy.code yy.timing yy.program.env withoutMeasurements
      yy.decoder (withoutMeasurements ++ [yy.decoder]) = false := by decide +kernel

def halfCircuit := five_negative.dataOps.take (five_negative.dataOps.length / 2)

theorem truncated_rounds_refused :
    SignedExtraction.check five_negative.source five_negative.code five_negative.timing
      five_negative.program.env halfCircuit five_negative.decoder
      (halfCircuit ++ [five_negative.decoder]) = false := by decide +kernel

theorem complete_measurement_count :
    (five_negative.dataOps.filter ExtractionMeasurementCount.measured).length =
      five_negative.request.rounds.eval five_negative.program.env *
        five_negative.code.stabs.length := by
  obtain ⟨request, read, count⟩ :=
    ExtractionMeasurementCount.source_measurements five_negative.source_checked
  have expected : DirectExtraction.read five_negative.source = some five_negative.request := by
    decide +kernel
  have same := Option.some.inj (read.symm.trans expected)
  simpa only [same] using! count

theorem eight_measurements :
    (five_negative.dataOps.filter ExtractionMeasurementCount.measured).length = 8 :=
  complete_measurement_count

#verify_clean missing_sign_refused
#verify_clean wrong_controlled_axis_refused
#verify_clean missing_decoder_refused
#verify_clean early_decoder_refused
#verify_clean five_artifact_current
#verify_clean five_negative_artifact_current
#verify_clean missing_zero_preparation_refused
#verify_clean missing_plus_preparation_refused
#verify_clean missing_measurement_refused
#verify_clean truncated_rounds_refused
#verify_clean complete_measurement_count
#verify_clean eight_measurements
end FormalRV.Examples.SignedExtraction.Controls
