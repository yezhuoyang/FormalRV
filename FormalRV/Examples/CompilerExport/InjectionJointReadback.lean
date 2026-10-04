import FormalRV.Compile.System.Protocol.SystemBlockBinding
import FormalRV.Compile.System.Protocol.SystemKeyLayout
import FormalRV.Compile.System.Protocol.SystemSurgeryRun
import FormalRV.Examples.CompilerExport.InjectionBoundaryCertificate

/-!
The actual unguarded joint Z(data) Z(T) surgery, at system indices [3,357).
The existing reader retains every operation and recognizes all thirty-six parent checks in
their emitted block-major order. Source protocols and signed addressed words are checked
independently. Complete physical blocks come from canonical data and the actual T preparation.

This is a scoped readback boundary. It does not admit the original file, reorder timestamps,
remove the later IdleExtract, prove an encoded factory output, or establish a quantum run.
-/

namespace FormalRV.Examples.CompilerExport.InjectionJointReadback

open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.Compile.SystemSurgery FormalRV.Compile.SystemSurgeryRun
open FormalRV.Framework.PauliSem

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

abbrev code := InjectionSource.sourceCode
abbrev env := InjectionBoundaryCertificate.env

def ops : List SysOp := InjectionBoundaryCertificate.prefixOps.drop 3 |>.take 354

def sourceEnv : TranslationValidation.Environment :=
  { InjectionBoundaryCertificate.qecEnv with
    ancilla := fun i ↦ if i = 0 then some ("LogicalAncilla", 0, 0) else none }

def sourceProgram : FormalRV.QParamQEC.Syntax.Prog :=
  (InjectionSource.target.body.spine.drop 2 |>.take 8).foldr .seq .skip

def sourceProtocol : TranslationValidation.Protocol :=
  (TranslationValidation.read sourceProgram).get (by decide +kernel)

def sourceFactors : List FormalRV.QParamPPM.PFactorS :=
  match InjectionSource.source.progBody with
  | some (.app _ (.app (.measP factors _) _)) => factors
  | _ => []

def groundFactors := TranslationValidation.groundTarget sourceEnv sourceProtocol.target

abbrev BoundBlock := SystemBlockBinding.BoundBlock code InjectionBoundaryCertificate.qecEnv
  env InjectionBoundaryCertificate.source InjectionBoundaryCertificate.preparationOps

def dataBlock : BoundBlock :=
  ⟨("LogicData", 0), SystemBlockBinding.dataKeys code 0, .data 0⟩

def magicBlock : BoundBlock :=
  ⟨("LogicalAncilla", 0), InjectionBoundaryCertificate.witness.port, by
    have bandZero : InjectionBoundaryCertificate.qecEnv.eval
        InjectionBoundaryCertificate.witness.band.lo = 0 := by decide +kernel
    simpa only [bandZero] using SystemBlockBinding.Origin.magicT
      InjectionBoundaryCertificate.witness (by decide +kernel)⟩

def blocks : List BoundBlock := [dataBlock, magicBlock]

def keyLayout : SystemKeyLayout.Layout :=
  ⟨SystemBlockBinding.targets blocks, (.anc, 21), ancillaRange 22 42⟩

def checkedLayout : {layout : SystemKeyLayout.Layout // SystemKeyLayout.Valid layout} :=
  ⟨keyLayout, by decide +kernel⟩

def place : AddressedPauliMatrix.Placement := SystemBlockBinding.placement blocks

def interpretation : AddressedPauliMatrix.Interpretation :=
  (AddressedPauliMatrix.interpret code keyLayout.targets.length place groundFactors).get
    (by decide +kernel)

def logical : PauliString :=
  interpretation.factors.foldl (fun acc next ↦ next.mul acc) (PauliString.identity 14)

/-- Explicit success below excludes the default from any accepted readback. -/
def view : View := (decode env 3 12 ops).getD
  ⟨(.anc, 0), [], [], [], 0, [], 0, [], (.c, 0)⟩

private def emptyCheck : Check := ⟨false, .x, (.anc, 0), [], (.c, 0)⟩

/-- The exact Plan.read equation below binds this plan to the actual decoded check lists. -/
def plan : Plan := (Plan.read view).getD ⟨[], (emptyCheck, emptyCheck), []⟩

-- Reuse the existing normalizer equations before finite kernel checking.
macro "joint_decide" : tactic => `(tactic|
  (simp only [plan, view, ops]
   boundary_decide))

theorem actual_boundaries : InjectionSource.surgeryBoundaries.head? = some (5, 3, 357) ∧
    ops.length = 354 ∧ InjectionBoundaryCertificate.prefixOps =
      InjectionBoundaryCertificate.prefixOps.take 3 ++ ops ++
        InjectionBoundaryCertificate.prefixOps.drop 357 := by joint_decide

theorem actual_source_slice : InjectionSource.target.body.spine =
    InjectionSource.target.body.spine.take 2 ++ sourceProtocol.instructions ++
      InjectionSource.target.body.spine.drop 10 ∧
    sourceProgram.spine = sourceProtocol.instructions := by decide +kernel

theorem actual_source_read :
    TranslationValidation.read sourceProgram = some sourceProtocol := by decide +kernel

theorem actual_source_code : InjectionSource.target.codes = [code] ∧
    code.n = 7 ∧ code.k = 1 ∧ code.d = 3 ∧ CodeInterpretation.checkCode code = true := by
  decide +kernel

theorem actual_source_factors :
    sourceFactors = [⟨.lit 0, .z, .q⟩, ⟨.lit 0, .z, .anc⟩] ∧
    groundFactors = [("LogicData", 0, 0, .z), ("LogicalAncilla", 0, 0, .z)] := by
  decide +kernel

theorem actual_source_checked : TranslationValidation.checkMeasurement code
    InjectionSource.target.mergedDecls sourceEnv sourceFactors sourceProgram = true := by
  decide +kernel

theorem actual_source_layout : sourceProtocol.allocatedData.at sourceEnv = (0, 1) ∧
    sourceProtocol.allocatedChecks.at sourceEnv = (1, 7) ∧
    sourceProtocol.extraction.eanc.map (·.at sourceEnv) = some (7, 43) ∧
    sourceProtocol.merged.mout.at sourceEnv = (0, 6) ∧
    sourceProtocol.extraction.edst.at sourceEnv = (0, 36) ∧
    sourceProtocol.extraction.eblocks = 2 := by decide +kernel

theorem actual_blocks_checked : SystemBlockBinding.check groundFactors blocks = true := by
  decide +kernel

theorem actual_physical_layout : keyLayout.targets =
    (List.range 7).map (fun i ↦ (Reg.data, i)) ++ ancillaRange 0 7 ∧
    keyLayout.targets.length = 14 ∧ keyLayout.carrier = (.anc, 21) ∧
    keyLayout.checks = ancillaRange 22 42 := by decide +kernel

theorem actual_layout_valid : SystemKeyLayout.Valid keyLayout := checkedLayout.property

theorem actual_magic_binding : SystemBlockBinding.lookup blocks ("LogicalAncilla", 0) =
    some InjectionBoundaryCertificate.witness.port := by decide +kernel

theorem actual_placement (i : Nat) : place ("LogicData", 0) i = i ∧
    place ("LogicalAncilla", 0) i = 7 + i := by
  change 0 * 7 + i = i ∧ 1 * 7 + i = 7 + i
  omega

theorem actual_interpretation :
    AddressedPauliMatrix.interpret code keyLayout.targets.length place groundFactors =
      some interpretation ∧
    AddressedPauliMatrix.checkAddressed code keyLayout.targets.length place groundFactors =
      true := by decide +kernel

theorem selected_signed_word : logical.phase = .plus ∧
    logical.ops = [.Z, .Z, .Z, .I, .I, .I, .I, .Z, .Z, .Z, .I, .I, .I, .I] ∧
    interpretation.parents.length = 12 := by decide +kernel

theorem actual_view : decode env 3 12 ops = some view := by joint_decide

theorem exact_quantum_spine :
    ∃ tokens, List.Forall₂ (fun op token ↦ tokenOf env op = some token) ops tokens ∧
      tokens.filter (fun token ↦ !token.neutral) = view.tokens :=
  decode_exact_spine actual_view

theorem actual_plan : Plan.read view = some plan := by joint_decide

theorem exact_plan_checks : plan.mergeChecks = view.mergeChecks ∧
    plan.parents = view.parentChecks := Plan.read_sound actual_plan

theorem actual_view_shape : view.surgery = (.anc, 21) ∧
    view.allocatedChecks = ancillaRange 22 6 ∧ view.mergeChecks.length = 6 ∧
    view.parentChecks.length = 36 ∧ plan.preceding.length = 2 ∧
    view.parentDecodeRounds = 3 ∧ view.outcomeDecodeRounds = 3 ∧
    view.parentDecodeRecords = recordRange .syndrome 0 36 ∧
    view.outcomeDecodeRecords = recordRange .c 0 6 ∧ view.splitResult = (.c, 108) := by
  joint_decide

theorem actual_merge_metadata : ∀ pair ∈ view.mergeChecks.zipIdx,
    pair.1.reset = false ∧ pair.1.basis = .x ∧ pair.1.ancilla = (.anc, 22 + pair.2) ∧
    pair.1.result = (.c, pair.2) := by joint_decide

/-- All parents remain in the compiler's block, round, stabilizer order. -/
theorem actual_parent_order : ∀ pair ∈ view.parentChecks.zipIdx,
    pair.1.reset = true ∧ pair.1.ancilla = (.anc, 28 + pair.2) ∧
    pair.1.result = (.syndrome, pair.2) ∧
    ∃ row, code.stabs[pair.2 % 6]? = some row ∧
      ((row.opKind = .x ∧ pair.1.basis = .x) ∨
        (row.opKind = .z ∧ pair.1.basis = .z)) ∧
      pair.1.atoms = row.support.map (fun i ↦
        let key : Key := (if pair.2 < 18 then .data else .anc, i)
        if pair.1.basis = .x then .controlled 0 pair.1.ancilla key
        else .controlled 0 key pair.1.ancilla) := by joint_decide

theorem single_parent_read_refused : decode env 3 6 ops = none := by joint_decide

theorem actual_time_inversion :
    (ops[197]?.map fun op ↦ Time.toNs env op.startAt) = some 1410 ∧
    (ops[198]?.map fun op ↦ Time.toNs env op.startAt) = some 375 := by joint_decide

#verify_clean actual_boundaries
#verify_clean actual_source_slice
#verify_clean actual_source_read
#verify_clean actual_source_code
#verify_clean actual_source_factors
#verify_clean actual_source_checked
#verify_clean actual_source_layout
#verify_clean actual_blocks_checked
#verify_clean actual_physical_layout
#verify_clean actual_layout_valid
#verify_clean actual_magic_binding
#verify_clean actual_placement
#verify_clean actual_interpretation
#verify_clean selected_signed_word
#verify_clean actual_view
#verify_clean exact_quantum_spine
#verify_clean actual_plan
#verify_clean exact_plan_checks
#verify_clean actual_view_shape
#verify_clean actual_merge_metadata
#verify_clean actual_parent_order
#verify_clean single_parent_read_refused
#verify_clean actual_time_inversion

end FormalRV.Examples.CompilerExport.InjectionJointReadback
