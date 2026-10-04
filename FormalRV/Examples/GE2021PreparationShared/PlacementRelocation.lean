import FormalRV.Examples.GE2021PreparationShared.RetainedRelocation
import FormalRV.QParamSpecSys.Normalization.RegisterOffsetEquations

/-! Relocate the extraction's saved template as a whole. Its register support is
checked once; every pair of borrowed/private bases reuses the same equation. -/
namespace FormalRV.Examples.GE2021PreparationShared.PlacementRelocation
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys GE2021Round
open EncoderInput (env)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def supported (op : SysOp) : Bool :=
  (op.qubits ++ op.work ++ op.consumes).all (fun site ↦ site.reg == .data || site.reg == .anc) &&
    (op.writes ++ op.reads).all (fun band ↦ band.reg == .syndrome)

theorem seed_supported : LeafInput.leafOps.all supported = true := by
  decide +kernel

theorem addition (data ancilla syndrome abase sbase : Nat) (op : SysOp)
    (support : supported op = true) :
    BorrowedAncillaOperations.operation env (data+abase) (ancilla+abase) (syndrome+sbase) op =
      RegisterOffset.operation env (RetainedRelocation.quantum abase) (RetainedRelocation.classical sbase)
        (BorrowedAncillaOperations.operation env data ancilla syndrome op) := by
  simp only [supported, Bool.and_eq_true, List.all_append] at support
  have sites (values : List Site) (valid : values.all
      (fun site ↦ site.reg == .data || site.reg == .anc) = true) :
      (values.map (RegisterOffset.site env (BorrowedAncillaOperations.quantum (data+abase) (ancilla+abase)))).map
          (QuantumRegisterMap.site BorrowedAncillaOperations.register) =
        ((values.map (RegisterOffset.site env (BorrowedAncillaOperations.quantum data ancilla))).map
          (QuantumRegisterMap.site BorrowedAncillaOperations.register)).map
            (RegisterOffset.site env (RetainedRelocation.quantum abase)) := by
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro value member
    have allowed := List.all_eq_true.mp valid value member
    cases value with
    | mk reg idx hi pauli =>
      cases reg <;> simp at allowed
      all_goals cases hi <;> simp [RegisterOffset.site, QuantumRegisterMap.site,
        BorrowedAncillaOperations.register, BorrowedAncillaOperations.quantum,
        RetainedRelocation.quantum, nexpr_eval, Nat.add_assoc]
  have bands (values : List RecordBand) (valid : values.all (fun band ↦ band.reg == .syndrome) = true) :
      values.map (RegisterOffset.band env (BorrowedAncillaOperations.classical (syndrome+sbase))) =
        (values.map (RegisterOffset.band env (BorrowedAncillaOperations.classical syndrome))).map
          (RegisterOffset.band env (RetainedRelocation.classical sbase)) := by
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro value member
    have allowed := List.all_eq_true.mp valid value member
    have reg : value.reg = .syndrome := by simpa only [beq_iff_eq] using allowed
    simp [RegisterOffset.band, BorrowedAncillaOperations.classical, reg,
      RetainedRelocation.classical, nexpr_eval, Nat.add_assoc]
  have qubits := sites op.qubits support.1.1.1
  have work := sites op.work support.1.1.2
  have consumes := sites op.consumes support.1.2
  have writes := bands op.writes support.2.1
  have reads := bands op.reads support.2.2
  simp only [BorrowedAncillaOperations.operation, QuantumRegisterImages.operation,
    RegisterOffset.operation, QuantumRegisterMap.operation, qubits, work, consumes, writes, reads]

theorem normalized (data ancilla syndrome abase sbase epoch : Nat) :
    (PlacementTemplate.ops [] (data+abase) (ancilla+abase) (syndrome+sbase) epoch).map
      (OperandNormalization.operation env) =
    (PlacementTemplate.ops [] data ancilla syndrome epoch).map
      (RegisterOffset.operation env (RetainedRelocation.quantum abase) (RetainedRelocation.classical sbase)) := by
  have newer := PlacementTemplate.normalized [] (data+abase) (ancilla+abase) (syndrome+sbase) epoch
  have older := PlacementTemplate.normalized [] data ancilla syndrome epoch
  change List.map (OperandNormalization.operation env) _ = _ at newer older
  rw [newer]
  calc
    _ = (PlacementTemplate.reference data ancilla syndrome epoch).map
        (RegisterOffset.operation env (RetainedRelocation.quantum abase) (RetainedRelocation.classical sbase)) := by
      simp only [PlacementTemplate.reference, PlacementTemplate.relocated, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro op member
      change ClockTranslation.operation env epoch
          (BorrowedAncillaOperations.operation env (data+abase) (ancilla+abase) (syndrome+sbase) op) =
        RegisterOffset.operation env (RetainedRelocation.quantum abase) (RetainedRelocation.classical sbase)
          (ClockTranslation.operation env epoch (BorrowedAncillaOperations.operation env data ancilla syndrome op))
      rw [RegisterOffsetEquations.clock, addition data ancilla syndrome abase sbase op
        (List.all_eq_true.mp seed_supported op member)]
    _ = _ := by
      rw [← older]
      simp only [List.map_map, Function.comp_def, RegisterOffsetEquations.normalize]

#verify_clean seed_supported
#verify_clean addition
#verify_clean normalized
end FormalRV.Examples.GE2021PreparationShared.PlacementRelocation
