import FormalRV.Examples.GE2021PreparationShared.RelocationInput
import FormalRV.QParamSpecSys.Normalization.OperandSuffix

/-! Exact source expansion of the readable returning preparation at arbitrary
quantum and syndrome bases. Allocation and maintenance use quantified loop rules;
each extraction uses its saved source theorem. No loop is unrolled here. -/
namespace FormalRV.Examples.GE2021PreparationShared.RelocatedSource
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open EncoderInput (env)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

def quantum : Reg → Option String | .anc => some "prep_abase" | _ => none
def classical : CReg → Option String | .syndrome => some "prep_sbase" | _ => none
def bindings (abase sbase : Nat) : Bindings := [("prep_abase", abase), ("prep_sbase", sbase)]

theorem operation_eq (op : SysOp) : RelocationInput.operation op =
    OperandSuffix.operation quantum classical op := by
  have sites : RelocationInput.site = OperandSuffix.site quantum := by
    funext value
    cases value with | mk reg idx hi pauli => cases reg <;> cases hi <;> rfl
  have bands : RelocationInput.band = OperandSuffix.band classical := by
    funext value
    cases value with | mk base hi reg => cases reg <;> rfl
  simp only [RelocationInput.operation, OperandSuffix.operation, sites, bands]

def Clear (locals : Bindings) : Prop :=
  locals.find? (fun item ↦ item.1 == "prep_abase") = none ∧
    locals.find? (fun item ↦ item.1 == "prep_sbase") = none

theorem bases (locals : Bindings) (abase sbase : Nat) (clear : Clear locals) :
    (∀ reg, OperandSuffix.Bound (locals ++ bindings abase sbase) (quantum reg)) ∧
    (∀ reg, OperandSuffix.Bound (locals ++ bindings abase sbase) (classical reg)) := by
  constructor <;> intro reg value equal <;> cases reg <;>
    simp only [quantum, classical, Option.some.injEq, reduceCtorEq] at equal
  all_goals subst value
  · simp [bound, List.find?_append, clear.1, bindings]
  · simp [bound, List.find?_append, clear.2, bindings]

theorem deltas (locals : Bindings) (abase sbase : Nat) (clear : Clear locals) :
    (fun reg ↦ OperandSuffix.delta (locals ++ bindings abase sbase) (quantum reg)) =
      RetainedRelocation.quantum abase ∧
    (fun reg ↦ OperandSuffix.delta (locals ++ bindings abase sbase) (classical reg)) =
      RetainedRelocation.classical sbase := by
  constructor <;> funext reg <;> cases reg <;>
    simp [OperandSuffix.delta, quantum, classical, RetainedRelocation.quantum,
      RetainedRelocation.classical, envOf, List.find?_append, clear.1, clear.2, bindings]

theorem primitive_closed {locals : Bindings} (abase sbase : Nat) {op : SysOp}
    (clear : Clear locals) (closed : opClosed locals op = true) :
    opClosed (locals ++ bindings abase sbase) (RelocationInput.operation op) = true := by
  rw [operation_eq]
  exact OperandSuffix.operation_closed quantum classical (bases locals abase sbase clear).1
    (bases locals abase sbase clear).2
    (BindingExtension.operation_closed (BindingExtension.append locals _) closed)

theorem primitive_normalized {locals : Bindings} (abase sbase offset : Nat) {op : SysOp}
    (clear : Clear locals) (closed : opClosed locals op = true) :
    OperandNormalization.operation env
      (instantiateOp (locals ++ bindings abase sbase) offset (RelocationInput.operation op)) =
      RegisterOffset.operation env (RetainedRelocation.quantum abase) (RetainedRelocation.classical sbase)
        (instantiateOp locals offset op) := by
  rw [operation_eq]
  have saved := OperandSuffix.extended quantum classical (BindingExtension.append locals _)
    closed env offset (bases locals abase sbase clear).1 (bases locals abase sbase clear).2
  simpa only [(deltas locals abase sbase clear).1, (deltas locals abase sbase clear).2] using saved

def allocationOp (abase sbase i : Nat) :=
  instantiateOp ([("rv_prepare_batch", i)] ++ bindings abase sbase) (i*400)
    (RelocationInput.operation AllocationLoop.raw)
def allocationOps (abase sbase : Nat) := (List.range 92).flatMap (fun i ↦ [allocationOp abase sbase i])
def encoderOps (abase sbase : Nat) := EncoderInput.operations.map
  (fun op ↦ instantiateOp (bindings abase sbase) 0 (RelocationInput.operation op))
def roundOps (abase sbase batch round : Nat) := PlacementTemplate.ops [] abase
  ((batch*3+round)*728+729+abase) ((batch*3+round)*728+sbase) (PreparationLoop.epoch batch round)
def decoder (abase sbase batch : Nat) :=
  instantiateOp ([("rv_maint_decode", batch)] ++ bindings abase sbase) (1073400*batch)
    (RelocationInput.operation PreparationLoop.decoder)
def batchOps (abase sbase batch : Nat) :=
  (List.range 3).flatMap (roundOps abase sbase batch) ++ [decoder abase sbase batch]
def maintenanceOps (abase sbase : Nat) := (List.range 9).flatMap (batchOps abase sbase)
def operations (abase sbase : Nat) := allocationOps abase sbase ++ encoderOps abase sbase ++
  maintenanceOps abase sbase

theorem allocation_source (abase sbase : Nat) (active : List String) :
    Expands Input.program.gadgets [] (bindings abase sbase) active 0
      (RelocationInput.body EncoderInput.allocation) (allocationOps abase sbase) := by
  rw [AllocationLoop.structure_eq]
  apply SourceLoopFamily.source (fun i ↦ [allocationOp abase sbase i]) (by rfl)
  intro i _
  simpa only [nexpr_eval, Nat.zero_add, Time.toNs, List.append_nil] using
    (Expands.op (gadgets := Input.program.gadgets) (globals := [])
      (locals := [("rv_prepare_batch", i)] ++ bindings abase sbase) (active := active)
      (offset := i*400) (primitive_closed abase sbase (locals := [("rv_prepare_batch", i)])
        (op := AllocationLoop.raw) ⟨rfl, rfl⟩ (by rfl)))

theorem round_source (abase sbase batch round : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Expands Input.program.gadgets [] (PreparationLoop.locals batch round ++ bindings abase sbase)
      active (1073400*batch+353800*round) (RelocationInput.body PreparationLoop.callSite)
      (roundOps abase sbase batch round) := by
  rw [PreparationLoop.call_structure]
  apply Expands.call (gadget := Input.ancilla) fresh (by rfl) (by rfl)
  change Expands Input.program.gadgets []
    (GE2021Round.LeafTemplate.bindings (0+abase) ((batch*3+round)*728+729+abase)
      ((batch*3+round)*728+sbase)) ("surfaceRoundLogicalAncilla" :: active)
    (PreparationLoop.epoch batch round) Input.ancilla.body (roundOps abase sbase batch round)
  rw [Nat.zero_add]
  exact PlacementTemplate.source [] abase ((batch*3+round)*728+729+abase)
    ((batch*3+round)*728+sbase) (PreparationLoop.epoch batch round) ("surfaceRoundLogicalAncilla" :: active)

theorem rounds_source (abase sbase batch : Nat) (active : List String)
    (legal : batch < 9) (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Expands Input.program.gadgets [] ([("rv_maint_decode", batch)] ++ bindings abase sbase)
      active (1073400*batch)
      (.forRange "rv_maint_round" (.lit 0) PreparationLoop.rounds ⟨.lit 353800, .ns⟩
        (RelocationInput.body PreparationLoop.callSite))
      ((List.range 3).flatMap (roundOps abase sbase batch)) := by
  have count := PreparationLoop.trip_count
    (envOf ([("rv_maint_decode", batch)] ++ bindings abase sbase)) legal
  have saved := SourceLoopFamily.source (gadgets := Input.program.gadgets) (globals := [])
    (locals := [("rv_maint_decode", batch)] ++ bindings abase sbase) (active := active)
    (offset := 1073400*batch) (binder := "rv_maint_round") (lo := .lit 0)
    (hi := PreparationLoop.rounds) (period := ⟨.lit 353800, .ns⟩)
    (body := RelocationInput.body PreparationLoop.callSite) (roundOps abase sbase batch) (by rfl)
    (by intro i _; simpa only [nexpr_eval, Nat.zero_add, Time.toNs, List.append_nil,
      Nat.mul_comm i 353800] using round_source abase sbase batch i active fresh)
  simpa only [List.append_nil, count, nexpr_eval, Nat.sub_zero] using saved

theorem batch_source (abase sbase batch : Nat) (active : List String)
    (legal : batch < 9) (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Expands Input.program.gadgets [] ([("rv_maint_decode", batch)] ++ bindings abase sbase)
      active (1073400*batch) (RelocationInput.body PreparationLoop.batch)
      (batchOps abase sbase batch) :=
  .seq (rounds_source abase sbase batch active legal fresh)
    (.op (primitive_closed abase sbase (locals := [("rv_maint_decode", batch)])
      (op := PreparationLoop.decoder) ⟨rfl, rfl⟩ (by rfl)))

theorem maintenance_source (abase sbase : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Expands Input.program.gadgets [] (bindings abase sbase) active 0
      (RelocationInput.body PreparationLoop.loop) (maintenanceOps abase sbase) := by
  rw [PreparationLoop.source_structure]
  apply SourceLoopFamily.source (batchOps abase sbase) (by rfl)
  intro i legal
  change i < 9 at legal
  simpa only [nexpr_eval, Nat.zero_add, Time.toNs, Nat.mul_comm i 1073400]
    using batch_source abase sbase i active legal fresh

theorem body_attach (ops : List SysOp) (tail : SysProg) :
    RelocationInput.body (PrimitiveSourcePrefix.attach ops tail) =
      PrimitiveSourcePrefix.attach (ops.map RelocationInput.operation) (RelocationInput.body tail) := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simpa only [PrimitiveSourcePrefix.attach, List.foldr_cons, List.map_cons, RelocationInput.body]
      using congrArg (SysProg.seq (.op (RelocationInput.operation op))) ih

theorem lookups : GadgetTableExtension.Preserves Input.program.gadgets RelocationInput.program.gadgets := by
  intro name gadget found
  rw [RelocationInput.helpers_unchanged, List.find?_append, found]
  rfl

/-- The actual parsed gadget, for every two base arguments. Child library lookups,
all scalar scopes, all loop trips and every emitted instruction are accounted for. -/
theorem source (abase sbase : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Expands RelocationInput.program.gadgets [] (bindings abase sbase) active 0
      RelocationInput.gadget.body (operations abase sbase) := by
  rw [RelocationInput.exact_body, RetainedInput.exact_body]
  apply GadgetTableExtension.expands lookups
  change Expands _ _ _ _ _ (.seq _ (RelocationInput.body
    (PrimitiveSourcePrefix.attach EncoderInput.operations PreparationLoop.loop))) _
  rw [body_attach]
  have front := PrimitiveSourcePrefix.source (EncoderInput.operations.map RelocationInput.operation)
    (by
      intro op member
      obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
      exact primitive_closed abase sbase (locals := []) ⟨rfl, rfl⟩
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp EncoderInput.normalized original originalMember)).1)
    (maintenance_source abase sbase active fresh)
  simpa only [operations, encoderOps, List.map_map, Function.comp_def, List.append_assoc]
    using Expands.seq (allocation_source abase sbase active) front

#verify_clean operation_eq
#verify_clean bases
#verify_clean deltas
#verify_clean primitive_closed
#verify_clean primitive_normalized
#verify_clean allocation_source
#verify_clean round_source
#verify_clean rounds_source
#verify_clean batch_source
#verify_clean maintenance_source
#verify_clean body_attach
#verify_clean lookups
#verify_clean source
end FormalRV.Examples.GE2021PreparationShared.RelocatedSource
