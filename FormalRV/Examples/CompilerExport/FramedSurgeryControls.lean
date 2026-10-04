import FormalRV.Compile.Lowering.Calls.FramedProtocolPrefix
import FormalRV.Examples.CompilerExport.CallReturnFixture
import FormalRV.Examples.CompilerExport.SharedParentCorrect

/-! Validate the actual final three-parent surgery in the emitted call-return example under
arbitrary virtual frames. The caller's earlier bands remain unshifted. Negative controls
exercise exact preparation, history overlap, and the merged-block namespace obligation. -/
namespace FormalRV.CompilerExportTests.FramedSurgeryControls

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open TranslationValidation ValidationTraversal
open CallReturnFixture (target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 800000

def candidate := ((List.range target.body.spine.length).filterMap fun i ↦
  (readPrefix (target.body.spine.drop i)).map Prod.fst).getLast?

theorem actual_protocol_found : candidate.isSome = true := by decide +kernel

def protocol := candidate.get actual_protocol_found

def code := target.codes[0]

def env : Environment := {}

theorem three_parents : (parents env protocol.target).length = 3 := by decide +kernel

theorem local_checked : protocol.check code target.mergedDecls env = true := by decide +kernel

theorem separate_name : protocol.merged.mname ≠ "LogicalAncilla" := by decide +kernel

def caller (frame : CallFrame) : Environment :=
  { usedAncilla := [(0, frame.physical)], usedRecord := [(0, frame.record)],
    usedSyndrome := [(0, frame.syndrome)] }

theorem caller_below (frame : CallFrame) : FramedProtocolPrefix.Below frame (caller frame) := by
  constructor <;> simp [caller]

theorem every_frame (frame : CallFrame) :
    (frame.protocol "LogicalAncilla" protocol).check code target.mergedDecls
      (FramedProtocolPrefix.environment frame "LogicalAncilla" env (caller frame)) = true :=
  FramedProtocolPrefix.checked env (caller frame) frame "LogicalAncilla" protocol code
    target.mergedDecls separate_name local_checked (caller_below frame)

theorem every_parent_count (frame : CallFrame) :
    (parents (ResourceFrame.environment frame "LogicalAncilla" env)
      (frame.target "LogicalAncilla" protocol.target)).length = 3 := by
  rw [ResourceFrame.parent_count, three_parents]

theorem outcome_pair (outer : CallFrame) :
    ExecutionMatch.finalPair
      (FramedProtocolPrefix.environment outer "LogicalAncilla" env (caller outer))
      (outer.protocol "LogicalAncilla" protocol) = (outer.record + 4, outer.record + 6) := by
  rw [FramedProtocolPrefix.final_pair env (caller outer) outer "LogicalAncilla" protocol code
    target.mergedDecls ((Protocol.check_iff _ _ _ _).mp local_checked)]
  rfl

def frame : CallFrame := ⟨5, 7, 11, 13⟩

def overlapping : Environment :=
  { caller frame with usedAncilla :=
      [ResourceFrame.band frame.physical (protocol.allocatedData.at env)] }

theorem overlapping_caller_refused :
    (frame.protocol "LogicalAncilla" protocol).check code target.mergedDecls
      (FramedProtocolPrefix.environment frame "LogicalAncilla" env overlapping) = false := by
  decide +kernel

def withoutPlus := protocol.instructions.filter fun
  | .stmt (.prepPlus _) => false
  | _ => true

theorem missing_plus_refused : readPrefix withoutPlus = none := by decide +kernel

def aliased : Protocol :=
  { protocol with
    merged := { protocol.merged with mname := "LogicalAncilla" },
    extraction := { protocol.extraction with eblk := ⟨"LogicalAncilla", .lit 0, .lit 0⟩ },
    split := { protocol.split with sblk := "LogicalAncilla" } }

theorem alias_locally_passes : aliased.check code target.mergedDecls env = true := by
  decide +kernel

theorem alias_framed_refused :
    (frame.protocol "LogicalAncilla" aliased).check code target.mergedDecls
      (ResourceFrame.environment frame "LogicalAncilla" env) = false := by decide +kernel

namespace SharedParents

open SharedParentCorrect (environment)

abbrev sharedProtocol := SharedParentCorrect.protocol
abbrev sharedCode := SharedParentCorrect.code

theorem framed (i j : Nat) (outer : CallFrame) :
    (outer.protocol "LogicalAncilla" sharedProtocol).check sharedCode
      SharedParentFixture.target.mergedDecls
      (FramedProtocolPrefix.environment outer "LogicalAncilla" (environment i j) (caller outer)) =
        true :=
  FramedProtocolPrefix.checked _ _ _ _ _ _ _ (by decide +kernel)
    (SharedParentCorrect.actual_checked i j) (caller_below outer)

theorem extraction_end (i j : Nat) (outer : CallFrame) :
    (FramedProtocolPrefix.environment outer "LogicalAncilla" (environment i j) (caller outer)).eval
      (outer.protocol "LogicalAncilla" sharedProtocol).extraction.edst.hi =
        outer.syndrome + (if i = j then 4 else 8) := by
  change outer.syndrome + (environment i j).eval sharedProtocol.extraction.edst.hi = _
  rw [SharedParentCorrect.parent_width]

#verify_clean framed
#verify_clean extraction_end

end SharedParents

#verify_clean actual_protocol_found
#verify_clean three_parents
#verify_clean local_checked
#verify_clean separate_name
#verify_clean caller_below
#verify_clean every_frame
#verify_clean every_parent_count
#verify_clean outcome_pair
#verify_clean overlapping_caller_refused
#verify_clean missing_plus_refused
#verify_clean alias_locally_passes
#verify_clean alias_framed_refused

end FormalRV.CompilerExportTests.FramedSurgeryControls
