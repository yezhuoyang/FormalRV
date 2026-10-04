import FormalRV.Compile.Execution.RankedExecution
import FormalRV.Examples.CompilerExport.CodeRankControls
import FormalRV.Examples.CompilerExport.AllFixtures

/-! The mandatory public rank/sign boundary is exercised even for an empty source program. -/

namespace FormalRV.Examples.CompilerExport.RankedExecutionControls

set_option maxRecDepth 10000

open FormalRV.QParamQEC.Syntax
open FormalRV.Compile
open CodeRankControls

def emptySource : SourceFile :=
  { params := [], gadgets := [], progQubits := some (.lit 0), progBits := some (.lit 0)
    progBody := some .nop, codeDecl := none, witnessDecl := none, codes := [] }

def emptyTarget (code : CodeBlock) : File :=
  { params := [], witness := [], codes := [code], mergedDecls := [], gadgets := []
    progFormals := [.fam code.name (.lit 0) "LogicData", .fam code.name (.lit 0) "LogicalAncilla"]
    progQ := some (.lit 0), progC := some (.lit 0), progAnc := some (.lit 0), body := .skip
    ftotals := { tBits := .lit 0, tAnc := .lit 0, tQubits := .lit 0 } }

def place : AddressedPauliMatrix.Placement := fun _ _ ↦ 0

def emptyWitness (code : CodeBlock) : CodeRankCertificate.Witness code where
  rank := 0
  basisIndex := Fin.elim0
  dual := Fin.elim0
  coefficients _ := Fin.elim0

theorem empty_old_rank_gap :
    CheckedExecution.check emptySource (emptyTarget underdeclared) {} 0 place [] 4 4 4 = true := by
  decide

theorem empty_old_sign_gap :
    CheckedExecution.check emptySource (emptyTarget inconsistent) {} 0 place [] 4 4 4 = true := by
  decide

theorem empty_wrong_rank_refused :
    RankedExecution.check emptySource (emptyTarget underdeclared) {} 0 place []
      (RankedExecution.onlyWitness underdeclared (emptyWitness underdeclared)) 4 4 4 = false := by
  decide

theorem empty_wrong_sign_refused :
    RankedExecution.check emptySource (emptyTarget inconsistent) {} 0 place []
      (RankedExecution.onlyWitness inconsistent inconsistentWitness) 4 4 4 = false := by
  decide

theorem no_empty_underdeclared_certificate
    (c : RankedExecution.Certificate emptySource (emptyTarget underdeclared) {} 0 place [] 4 4 4) :
    False := by
  have hc : c.execution.code = underdeclared := by
    exact (List.singleton_injective c.execution.codeDeclared).symm
  exact underdeclared_no_certificate (hc ▸ c.rank)

theorem no_empty_inconsistent_certificate
    (c : RankedExecution.Certificate emptySource (emptyTarget inconsistent) {} 0 place [] 4 4 4) :
    False := by
  have hc : c.execution.code = inconsistent := by
    exact (List.singleton_injective c.execution.codeDeclared).symm
  exact inconsistent_no_certificate (hc ▸ c.rank)

theorem empty_steane_checked :
    RankedExecution.check emptySource (emptyTarget CodeInterpretation.steane) {} 0 place []
      (RankedExecution.onlyWitness CodeInterpretation.steane steaneWitness) 4 4 4 = true := by decide +kernel

theorem missing_witness_refused :
    RankedExecution.check emptySource (emptyTarget CodeInterpretation.steane) {} 0 place []
      (fun _ ↦ none) 4 4 4 = false := by decide +kernel

def checkFixture (source : SourceFile) (target : File)
    (producer : RankedExecution.WitnessProducer) (env : TranslationValidation.Environment := {}) :
    Bool :=
  match target.codes, target.progQ with
  | [code], some blocks =>
      let count := env.eval blocks
      let layout : AddressedPauliMatrix.Placement := fun address index ↦
        address.2 * code.n + index
      let inventory : List TranslationValidation.GroundFactor :=
        (List.range count).map fun block ↦ (env.dataFamily, block, 0, .z)
      RankedExecution.check source target env (code.n * count) layout inventory producer 1000 8 128
  | _, _ => false

theorem actual_steane_two_block_y_checked :
    checkFixture FormalRV.CompilerExportTests.SteaneTwoBlockY.source
      FormalRV.CompilerExportTests.SteaneTwoBlockY.target
      (RankedExecution.onlyWitness CodeInterpretation.steane steaneWitness) = true := by decide +kernel

theorem actual_lp2_three_logicals_checked :
    checkFixture FormalRV.CompilerExportTests.LP2ThreeLogicalProduct.source
      FormalRV.CompilerExportTests.LP2ThreeLogicalProduct.target
      (RankedExecution.onlyWitness CodeInterpretation.lp2 lp2Witness) = true := by decide +kernel

theorem actual_nested_surface_loop_call_checked :
    checkFixture FormalRV.CompilerExportTests.NestedLoopCall.source
      FormalRV.CompilerExportTests.NestedLoopCall.target
      (RankedExecution.onlyWitness surface3 surface3Witness)
      { vars := [("n", 2), ("m", 2)] } = true := by decide +kernel

#verify_clean empty_old_rank_gap
#verify_clean empty_old_sign_gap
#verify_clean empty_wrong_rank_refused
#verify_clean empty_wrong_sign_refused
#verify_clean no_empty_underdeclared_certificate
#verify_clean no_empty_inconsistent_certificate
#verify_clean empty_steane_checked
#verify_clean missing_witness_refused
#verify_clean actual_steane_two_block_y_checked
#verify_clean actual_lp2_three_logicals_checked
#verify_clean actual_nested_surface_loop_call_checked

end FormalRV.Examples.CompilerExport.RankedExecutionControls
