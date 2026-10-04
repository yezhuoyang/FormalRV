import FormalRV.Examples.GE2021Readout.CallerSurgery
import FormalRV.Examples.GE2021Readout.ActivePrefixHistory
import FormalRV.QParamSpecSys.CallExecution.ReadyCallTransport

/-! Identify the whole preparation/surgery/extraction prefix with one relocated saved body.
Classical measurements and syndrome records have independent address spaces and offsets. -/
namespace FormalRV.Examples.GE2021Readout.CallerPrefixNormalization
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize GE2021Round Resource
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option Elab.async false

def classical (records syndromes : Nat) : CReg → Nat
  | .c => records
  | .syndrome => syndromes

def physical := PreparationSource.localOps ++
  ((SurgeryIterations.operations 27).map (ClockTranslation.operation program.env 3240) ++
    ExtractionFrame.operations 27 0 55 0 267840)

def quantum (values : String → Nat) :=
  LeafTemplate.qDelta (CallerSurgery.data values) (CallerPreparation.ancilla values)

def records (values : String → Nat) :=
  classical (CallerSurgery.record values) (ActiveExtractionSource.syndrome values)

def relocated (values : String → Nat) :=
  physical.map (RegisterOffset.operation program.env (quantum values) (records values))

def operations (globals locals : Bindings) (epoch : Nat) :=
  PreparationSource.operations globals locals epoch ++
    (SurgeryExpansion.operations globals locals epoch ++
      ActiveExtractionSource.operations globals locals epoch)

theorem saved_normalized : NormalizedExecution.operations program.env
    ActivePrefixCertificate.operations = physical := by
  rw [ActivePrefixCertificate.normalized]
  have zero : PreparationSource.localOps.map (ClockTranslation.operation program.env 0) =
      PreparationSource.localOps := by decide +kernel
  simp only [ActiveExtractionResources.operations, PreparationSurgeryResources.physical,
    show SurgerySource.env = program.env from rfl,
    Nat.zero_add, zero, List.append_assoc, physical]

theorem classical_congr (op : SysOp) (q : Reg → Nat) (a b : CReg → Nat)
    (agree : ∀ band ∈ op.reads ++ op.writes, a band.reg = b band.reg) :
    RegisterOffset.operation program.env q a op = RegisterOffset.operation program.env q b op := by
  have reads : op.reads.map (RegisterOffset.band program.env a) =
      op.reads.map (RegisterOffset.band program.env b) := by
    apply List.map_congr_left
    intro band member
    simp only [RegisterOffset.band, agree band (List.mem_append_left _ member)]
  have writes : op.writes.map (RegisterOffset.band program.env a) =
      op.writes.map (RegisterOffset.band program.env b) := by
    apply List.map_congr_left
    intro band member
    simp only [RegisterOffset.band, agree band (List.mem_append_right _ member)]
  simp only [RegisterOffset.operation, reads, writes]

theorem leaf_bands : ∀ op ∈ LeafInput.leafOps, ∀ band ∈ op.reads ++ op.writes,
    band.reg = .syndrome := by
  have checked : LeafInput.leafOps.all (fun op ↦ (op.reads ++ op.writes).all
      (fun band ↦ band.reg == .syndrome)) = true := by decide +kernel
  simpa only [List.all_eq_true, beq_iff_eq] using checked

theorem repeated_bands (n : Nat) : ∀ op ∈ Repetition.operations n,
    ∀ band ∈ op.reads ++ op.writes, band.reg = .syndrome := by
  intro op member band used
  obtain ⟨i, _, bodyMember⟩ := List.mem_flatMap.mp member
  obtain ⟨moved, movedMember, rfl⟩ := List.mem_map.mp bodyMember
  obtain ⟨original, leafMember, rfl⟩ := List.mem_map.mp movedMember
  change band ∈ (original.reads.map _) ++ (original.writes.map _) at used
  rw [← List.map_append] at used
  obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp used
  exact leaf_bands original leafMember old oldMember

theorem preparation (values : String → Nat) (epoch : Nat) :
    CallerPreparation.physical (CallerPreparation.ancilla values) epoch =
      (PreparationSource.localOps.map
        (RegisterOffset.operation program.env (quantum values) (records values))).map
          (ClockTranslation.operation program.env epoch) := by
  simp [CallerPreparation.physical, PreparationSource.localOps, SurgeryLeaf.op, SurgeryLeaf.anc,
    RegisterOffset.operation, RegisterOffset.site, quantum, LeafTemplate.qDelta,
    List.range_succ]

theorem surgery (values : String → Nat) (epoch : Nat) :
    CallerSurgery.physical (CallerSurgery.data values) (CallerPreparation.ancilla values)
        (CallerSurgery.record values) epoch =
      (((SurgeryIterations.operations 27).map (ClockTranslation.operation program.env 3240)).map
        (RegisterOffset.operation program.env (quantum values) (records values))).map
          (ClockTranslation.operation program.env epoch) := by
  simp only [CallerSurgery.physical, SurgeryIterations.operations, List.map_flatMap]
  apply List.flatMap_congr
  intro round _
  simp only [List.map_map, Function.comp_def, FrameArithmetic.register_clock,
    FrameArithmetic.clock_add]
  have each (op : SysOp) (member : op ∈ SurgeryLeaf.operations round) :
      RegisterOffset.operation program.env (quantum values)
          (fun _ ↦ CallerSurgery.record values) op =
        RegisterOffset.operation program.env (quantum values) (records values) op := by
    apply classical_congr
    intro band present
    have bandKind : band.reg = .c := by
      have checked : (SurgeryLeaf.operations round).all (fun item ↦
          (item.reads ++ item.writes).all (fun b ↦ b.reg == .c)) = true := by
        simp [SurgeryLeaf.operations, SurgeryLeaf.op, SurgeryLeaf.measure]
      exact beq_iff_eq.mp
        (List.all_eq_true.mp (List.all_eq_true.mp checked op member) band present)
    simp only [records, classical, bandKind]
  apply List.map_congr_left
  intro op member
  rw [show SurgerySource.env = program.env from rfl]
  simp only [FrameArithmetic.register_clock, FrameArithmetic.clock_add, quantum] at each ⊢
  rw [each op member]
  congr 1
  omega

theorem extraction (values : String → Nat) (epoch : Nat) :
    ExtractionFrame.operations 27 (ActiveExtractionSource.data values)
        (ActiveExtractionSource.ancilla values) (ActiveExtractionSource.syndrome values)
        (epoch+267840) =
      ((ExtractionFrame.operations 27 0 55 0 267840).map
        (RegisterOffset.operation program.env (quantum values) (records values))).map
          (ClockTranslation.operation program.env epoch) := by
  simp only [ExtractionFrame.operations, ExtractionFrame.relocated, List.map_map,
    Function.comp_def, FrameArithmetic.register_clock, FrameArithmetic.register_add,
    FrameArithmetic.clock_add]
  have q : (fun reg ↦ LeafTemplate.qDelta 0 55 reg + quantum values reg) =
      LeafTemplate.qDelta (ActiveExtractionSource.data values)
        (ActiveExtractionSource.ancilla values) := by
    funext reg
    cases reg <;> simp [LeafTemplate.qDelta, quantum, ActiveExtractionSource.data,
      ActiveExtractionSource.ancilla, CallerSurgery.data, CallerPreparation.ancilla, Nat.add_comm]
  rw [q]
  apply List.map_congr_left
  intro op member
  have c := classical_congr op
    (LeafTemplate.qDelta (ActiveExtractionSource.data values)
      (ActiveExtractionSource.ancilla values))
    (LeafTemplate.cDelta (ActiveExtractionSource.syndrome values))
    (fun reg ↦ LeafTemplate.cDelta 0 reg + records values reg) (by
      intro band used
      rw [repeated_bands 27 op member band used]
      simp only [LeafTemplate.cDelta, records, classical, Nat.zero_add])
  rw [c, Nat.add_comm epoch 267840]

theorem normalized (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) :
    NormalizedExecution.operations program.env (operations globals locals epoch) =
      (relocated (envOf (locals ++ globals))).map
        (ClockTranslation.operation program.env epoch) := by
  have prepare := CallerPreparation.normalized globals locals epoch
    (SourceLoopFamily.restrict supplied (by
      intro name member
      simp only [PreparationSource.scope, CallerSource.scope, List.mem_cons]
        at member ⊢
      tauto))
  have operate := CallerSurgery.normalized globals locals epoch supplied
  have extract := ActiveExtractionSource.normalized globals locals epoch
  have append (a b : List SysOp) : NormalizedExecution.operations program.env (a ++ b) =
      NormalizedExecution.operations program.env a ++
        NormalizedExecution.operations program.env b := by
    simp only [NormalizedExecution.operations, List.map_append]
  rw [operations, append, append, prepare, operate, extract, preparation, surgery, extraction]
  simp only [relocated, physical, List.map_append]

#verify_clean saved_normalized
#verify_clean classical_congr
#verify_clean leaf_bands
#verify_clean repeated_bands
#verify_clean preparation
#verify_clean surgery
#verify_clean extraction
#verify_clean normalized
end FormalRV.Examples.GE2021Readout.CallerPrefixNormalization
