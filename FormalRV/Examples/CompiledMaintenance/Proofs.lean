import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.SourceAssembly.ComposedSourceResources
import FormalRV.QParamSpecSys.Materialize.ParameterScope
import FormalRV.Compile.System.Protocol.SystemExtraction
import FormalRV.Compile.Code.CodeInterpretation
import FormalRV.Examples.CompiledMaintenance.Source

namespace FormalRV.Examples.CompiledMaintenance
open QParamSpecSys FormalRV.System.SysProg FormalRV.QEC.Circuit
open FormalRV.Compile.SystemExtraction
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def code : FormalRV.QEC.CSSCode where
  n := sourceCode.n
  hx := (sourceCode.stabs.filter (fun row ↦ row.uniformKind == some .x)).map fun row ↦
    (List.range sourceCode.n).map row.support.contains
  hz := (sourceCode.stabs.filter (fun row ↦ row.uniformKind == some .z)).map fun row ↦
    (List.range sourceCode.n).map row.support.contains

theorem source_valid : FormalRV.Compile.CodeInterpretation.checkCode sourceCode = true := by
  decide +kernel

theorem source_stabilizers :
    (FormalRV.Compile.CodeInterpretation.interpretCode sourceCode).map (fun c ↦ c.checks) =
      some code.toStabilizers := by decide +kernel

namespace rounds_1
sys_certify_scheduled_resources from "FormalRV/Examples/CompiledMaintenance/rounds_1.sysprog"


def complete_certificate : ComposedSourceResources.Certificate machineFields specFields program :=
  ⟨certificate, source_completion, source_ownership, source_services⟩

#verify_clean complete_certificate

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 9 19400 := by
  decide +kernel

theorem lexical_scope : ParameterScope.checkFile ["rounds"] program.gadgets program.body
    (program.totals.getD {}) = true := by decide +kernel

theorem all_bodies_scoped : ParameterScope.Scoped program.gadgets ["rounds"] program.body ∧
    ∀ gadget ∈ program.gadgets,
      ParameterScope.Scoped program.gadgets (gadget.formals ++ ["rounds"]) gadget.body :=
  ParameterScope.every_declared_body lexical_scope

def requested (j : Nat) := (raw.drop (17*j)).take 17
def maintenance (j : Nat) := (raw.drop (17+17*j)).take 17

theorem every_round_checked : ∀ j ∈ List.range 1,
    checkRound code program.env ⟨0,2*j,2*j⟩ (requested j) = true ∧
    checkRound code program.env ⟨4,4+2*j,4+2*j⟩ (maintenance j) = true := by
  decide +kernel

/-- Both the requested circuit and added idle circuit measure the declared source stabilizers. -/
theorem every_round_measures_source : ∀ j ∈ List.range 1,
    Round.measuredDataObs 6 4
      ((decodeRound program.env 4 ⟨0,2*j,2*j⟩ (requested j)).getD []) =
        code.toStabilizers ∧
    Round.measuredDataObs 6 4
      ((decodeRound program.env 4 ⟨4,4+2*j,4+2*j⟩ (maintenance j)).getD []) =
        code.toStabilizers := by
  intro j member
  exact ⟨checked_round_measures_code (every_round_checked j member).1 (by decide +kernel),
    checked_round_measures_code (every_round_checked j member).2 (by decide +kernel)⟩

theorem no_opaque_idle : ops.all (fun op ↦ match op.kind with
    | .idleExtract _ _ => false | _ => true) = true := by decide +kernel

#verify_clean hand_observation
#verify_clean lexical_scope
#verify_clean all_bodies_scoped
#verify_clean every_round_checked
#verify_clean every_round_measures_source
#verify_clean no_opaque_idle
end rounds_1

namespace rounds_3
sys_certify_scheduled_resources from "FormalRV/Examples/CompiledMaintenance/rounds_3.sysprog"


def complete_certificate : ComposedSourceResources.Certificate machineFields specFields program :=
  ⟨certificate, source_completion, source_ownership, source_services⟩

#verify_clean complete_certificate

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 9 50200 := by
  decide +kernel

theorem lexical_scope : ParameterScope.checkFile ["rounds"] program.gadgets program.body
    (program.totals.getD {}) = true := by decide +kernel

theorem all_bodies_scoped : ParameterScope.Scoped program.gadgets ["rounds"] program.body ∧
    ∀ gadget ∈ program.gadgets,
      ParameterScope.Scoped program.gadgets (gadget.formals ++ ["rounds"]) gadget.body :=
  ParameterScope.every_declared_body lexical_scope

def requested (j : Nat) := (raw.drop (17*j)).take 17
def maintenance (j : Nat) := (raw.drop (51+17*j)).take 17

theorem every_round_checked : ∀ j ∈ List.range 3,
    checkRound code program.env ⟨0,2*j,2*j⟩ (requested j) = true ∧
    checkRound code program.env ⟨4,12+2*j,12+2*j⟩ (maintenance j) = true := by
  decide +kernel

/-- Both the requested circuit and added idle circuit measure the declared source stabilizers. -/
theorem every_round_measures_source : ∀ j ∈ List.range 3,
    Round.measuredDataObs 6 4
      ((decodeRound program.env 4 ⟨0,2*j,2*j⟩ (requested j)).getD []) =
        code.toStabilizers ∧
    Round.measuredDataObs 6 4
      ((decodeRound program.env 4 ⟨4,12+2*j,12+2*j⟩ (maintenance j)).getD []) =
        code.toStabilizers := by
  intro j member
  exact ⟨checked_round_measures_code (every_round_checked j member).1 (by decide +kernel),
    checked_round_measures_code (every_round_checked j member).2 (by decide +kernel)⟩

theorem no_opaque_idle : ops.all (fun op ↦ match op.kind with
    | .idleExtract _ _ => false | _ => true) = true := by decide +kernel

#verify_clean hand_observation
#verify_clean lexical_scope
#verify_clean all_bodies_scoped
#verify_clean every_round_checked
#verify_clean every_round_measures_source
#verify_clean no_opaque_idle
end rounds_3

namespace rounds_5
sys_certify_scheduled_resources from "FormalRV/Examples/CompiledMaintenance/rounds_5.sysprog"


def complete_certificate : ComposedSourceResources.Certificate machineFields specFields program :=
  ⟨certificate, source_completion, source_ownership, source_services⟩

#verify_clean complete_certificate

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 9 81000 := by
  decide +kernel

theorem lexical_scope : ParameterScope.checkFile ["rounds"] program.gadgets program.body
    (program.totals.getD {}) = true := by decide +kernel

theorem all_bodies_scoped : ParameterScope.Scoped program.gadgets ["rounds"] program.body ∧
    ∀ gadget ∈ program.gadgets,
      ParameterScope.Scoped program.gadgets (gadget.formals ++ ["rounds"]) gadget.body :=
  ParameterScope.every_declared_body lexical_scope

def requested (j : Nat) := (raw.drop (17*j)).take 17
def maintenance (j : Nat) := (raw.drop (85+17*j)).take 17

theorem every_round_checked : ∀ j ∈ List.range 5,
    checkRound code program.env ⟨0,2*j,2*j⟩ (requested j) = true ∧
    checkRound code program.env ⟨4,20+2*j,20+2*j⟩ (maintenance j) = true := by
  decide +kernel

/-- Both the requested circuit and added idle circuit measure the declared source stabilizers. -/
theorem every_round_measures_source : ∀ j ∈ List.range 5,
    Round.measuredDataObs 6 4
      ((decodeRound program.env 4 ⟨0,2*j,2*j⟩ (requested j)).getD []) =
        code.toStabilizers ∧
    Round.measuredDataObs 6 4
      ((decodeRound program.env 4 ⟨4,20+2*j,20+2*j⟩ (maintenance j)).getD []) =
        code.toStabilizers := by
  intro j member
  exact ⟨checked_round_measures_code (every_round_checked j member).1 (by decide +kernel),
    checked_round_measures_code (every_round_checked j member).2 (by decide +kernel)⟩

theorem no_opaque_idle : ops.all (fun op ↦ match op.kind with
    | .idleExtract _ _ => false | _ => true) = true := by decide +kernel

#verify_clean hand_observation
#verify_clean lexical_scope
#verify_clean all_bodies_scoped
#verify_clean every_round_checked
#verify_clean every_round_measures_source
#verify_clean no_opaque_idle
end rounds_5

namespace Controls

def wrongBasis (op : SysOp) : SysOp := match op.kind with
  | .measure basis => {op with kind := .measure (if basis = 0 then 1 else 0)}
  | _ => op

theorem wrong_measurement_refused : checkRound code rounds_1.program.env ⟨4,4,4⟩
    ((rounds_1.maintenance 0).map wrongBasis) = false := by decide +kernel

theorem missing_allocation_refused : checkRound code rounds_1.program.env ⟨4,4,4⟩
    ((rounds_1.maintenance 0).drop 1) = false := by decide +kernel

theorem wrong_maintained_block_refused : checkRound code rounds_1.program.env ⟨0,4,4⟩
    (rounds_1.maintenance 0) = false := by decide +kernel

theorem undeclared_parameter_refused : ParameterScope.checkFile [] rounds_1.program.gadgets
    rounds_1.program.body (rounds_1.program.totals.getD {}) = false := by decide +kernel

theorem zero_trip_still_checks_body : ParameterScope.check [] []
    (.forRange "i" (.lit 0) (.lit 0) ⟨.lit 0,.ns⟩
      (.call "missing" [] ⟨.lit 0,.ns⟩)) = false := by decide +kernel

theorem loop_cannot_capture_parameter : ParameterScope.check [] ["i"]
    (.forRange "i" (.lit 0) (.lit 0) ⟨.lit 0,.ns⟩ .skip) = false := by decide +kernel

#verify_clean wrong_measurement_refused
#verify_clean missing_allocation_refused
#verify_clean wrong_maintained_block_refused
#verify_clean undeclared_parameter_refused
#verify_clean zero_trip_still_checks_body
#verify_clean loop_cannot_capture_parameter
end Controls

#verify_clean source_valid
#verify_clean source_stabilizers
end FormalRV.Examples.CompiledMaintenance
