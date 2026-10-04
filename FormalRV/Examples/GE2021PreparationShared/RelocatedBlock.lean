import FormalRV.Examples.GE2021PreparationShared.RelocatedResources
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveSourceAssembly

/-! Source assembly for the parametric preparation. Each maintenance occurrence retains one
saved opaque extraction contract. Neither source loop nor callee execution is replayed. -/
namespace FormalRV.Examples.GE2021PreparationShared.RelocatedBlock
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open RelocatedSource
open EncoderInput (env)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

abbrev Block (locals : Bindings) (active : List String) (offset : Nat) (body : SysProg) :=
  SourceServices.Block Input.timing Input.program.gadgets [] (PlacementContract.fields [])
    (VerifiedResources.factoryDemand []) locals active offset body

noncomputable def roundFamily (abase sbase batch : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    SourceLoopAssembly.BodyFamily (timing := Input.timing) (gadgets := Input.program.gadgets)
      (globals := []) (fields := PlacementContract.fields [])
      (extra := VerifiedResources.factoryDemand [])
      (locals := [("rv_maint_decode", batch)] ++ bindings abase sbase)
      (active := active) (offset := 1073400*batch) (binder := "rv_maint_round")
      (first := 0) (step := 353800) (body := RelocationInput.body PreparationLoop.callSite) := by
  intro i
  rw [PreparationLoop.call_structure]
  apply PlacementMemory.callBlock []
    (PreparationLoop.locals batch (0+i) ++ bindings abase sbase) active _
    (.add (.lit 0) (.var "prep_abase"))
    (.add PreparationLoop.privateBase (.var "prep_abase"))
    (.add PreparationLoop.recordBase (.var "prep_sbase")) ⟨.lit 1735720, .ns⟩ fresh
    (by rfl)
  change 0 + abase + 729 ≤ (batch*3+(0+i))*728+729+abase
  omega

noncomputable def batchBlock (abase sbase batch : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Block ([("rv_maint_decode", batch)] ++ bindings abase sbase) active (1073400*batch)
      (RelocationInput.body PreparationLoop.batch) :=
  SourceFamilyAssembly.sequence
    (SourceLoopAssembly.assemble (lo := .lit 0) (hi := PreparationLoop.rounds)
      (period := ⟨.lit 353800, .ns⟩) (by rfl) (roundFamily abase sbase batch active fresh))
    (PrimitiveSourceAssembly.block (.op (primitive_closed abase sbase
      (locals := [("rv_maint_decode", batch)]) (op := PreparationLoop.decoder)
      ⟨rfl, rfl⟩ (by rfl))) (by rfl))

noncomputable def outerFamily (abase sbase : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    SourceLoopAssembly.BodyFamily (timing := Input.timing) (gadgets := Input.program.gadgets)
      (globals := []) (fields := PlacementContract.fields [])
      (extra := VerifiedResources.factoryDemand []) (locals := bindings abase sbase)
      (active := active) (offset := 0) (binder := "rv_maint_decode")
      (first := 0) (step := 1073400) (body := RelocationInput.body PreparationLoop.batch) := by
  intro i
  let child := batchBlock abase sbase i active fresh
  exact ⟨child.groups, child.actions, by
    simpa only [Nat.zero_add, Nat.mul_comm i 1073400] using child.layout, child.registry⟩

noncomputable def maintenance (abase sbase : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Block (bindings abase sbase) active 0 (RelocationInput.body PreparationLoop.loop) := by
  rw [PreparationLoop.source_structure]
  exact SourceLoopAssembly.assemble (lo := .lit 0) (hi := .lit 9)
    (period := ⟨.lit 1073400, .ns⟩) (by rfl) (outerFamily abase sbase active fresh)

noncomputable def block (abase sbase : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Block (bindings abase sbase) active 0 RelocationInput.gadget.body := by
  let assembled := SourceFamilyAssembly.sequence
    (PrimitiveSourceAssembly.block (allocation_source abase sbase active) (by rfl))
    (PrimitivePrefixAssembly.block (EncoderInput.operations.map RelocationInput.operation)
      (by
        intro op member
        obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
        exact primitive_closed abase sbase (locals := []) ⟨rfl, rfl⟩
          (Bool.and_eq_true_iff.mp
            (List.all_eq_true.mp EncoderInput.normalized original present)).1)
      (maintenance abase sbase active fresh))
  exact ⟨assembled.groups, assembled.actions, by
    rw [RelocationInput.exact_body, RetainedInput.exact_body]
    change SourceServices.Layout _ _ _ _ _ _ _ _ (.seq _ (RelocationInput.body
      (PrimitiveSourcePrefix.attach EncoderInput.operations PreparationLoop.loop))) _ _
    rw [body_attach]
    exact assembled.layout, assembled.registry⟩

theorem exact_ops (abase sbase : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (block abase sbase active fresh).groups.flatMap GadgetServices.CertifiedGroup.ops =
      operations abase sbase :=
  (GadgetTableExtension.expands lookups (block abase sbase active fresh).layout.expands).unique
    (source abase sbase active fresh)

def summary (abase batch round : Nat) := PlacementMemory.summary abase
  ((batch*3+round)*728+729+abase) (PreparationLoop.epoch batch round)

def batchActions (abase sbase batch : Nat) :=
  (List.range 3).flatMap (fun i ↦ [CallMemory.Action.call (summary abase batch i)]) ++
    [.primitive (decoder abase sbase batch)]

def actions (abase sbase : Nat) :=
  (allocationOps abase sbase).map CallMemory.Action.primitive ++
    (encoderOps abase sbase).map CallMemory.Action.primitive ++
    (List.range 9).flatMap (batchActions abase sbase)

theorem round_actions (abase sbase batch i : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (roundFamily abase sbase batch active fresh i).actions =
      [.call (summary abase batch i)] := by
  change [CallMemory.Action.call (PlacementMemory.summary (0+abase)
    ((batch*3+(0+i))*728+729+abase) (1073400*batch+i*353800+1735720))] = _
  rw [Nat.zero_add, Nat.zero_add, Nat.mul_comm i 353800]
  rfl

theorem batch_actions (abase sbase batch : Nat) (active : List String) (legal : batch < 9)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (batchBlock abase sbase batch active fresh).actions = batchActions abase sbase batch := by
  have count := PreparationLoop.trip_count
    (envOf ([("rv_maint_decode", batch)] ++ bindings abase sbase)) legal
  change (SourceLoopAssembly.collect (roundFamily abase sbase batch active fresh)
    (List.range (PreparationLoop.rounds.eval
      (envOf ([("rv_maint_decode", batch)] ++ bindings abase sbase)) - 0))).actions ++
    [.primitive (decoder abase sbase batch)] = _
  rw [count, Nat.sub_zero, SourceLoopAssembly.collect_actions]
  apply congrArg (fun xs ↦ xs ++ [CallMemory.Action.primitive (decoder abase sbase batch)])
  apply List.flatMap_congr
  intro i _
  exact round_actions abase sbase batch i active fresh

theorem maintenance_actions (abase sbase : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (maintenance abase sbase active fresh).actions =
      (List.range 9).flatMap (batchActions abase sbase) := by
  change (SourceLoopAssembly.collect (outerFamily abase sbase active fresh)
    (List.range 9)).actions = _
  rw [SourceLoopAssembly.collect_actions]
  apply List.flatMap_congr
  intro i member
  exact batch_actions abase sbase i active (List.mem_range.mp member) fresh

theorem exact_actions (abase sbase : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (block abase sbase active fresh).actions = actions abase sbase := by
  change (allocationOps abase sbase).map CallMemory.Action.primitive ++
    (((EncoderInput.operations.map RelocationInput.operation).map
      (instantiateOp (bindings abase sbase) 0)).map CallMemory.Action.primitive ++
      (maintenance abase sbase active fresh).actions) = _
  rw [maintenance_actions]
  simp only [actions, encoderOps, List.map_map, Function.comp_def, List.append_assoc]

#verify_clean roundFamily
#verify_clean batchBlock
#verify_clean outerFamily
#verify_clean maintenance
#verify_clean block
#verify_clean exact_ops
#verify_clean round_actions
#verify_clean batch_actions
#verify_clean maintenance_actions
#verify_clean exact_actions
end FormalRV.Examples.GE2021PreparationShared.RelocatedBlock
