import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedCall
import FormalRV.QParamSpecSys.SourceBlockCoordinates

/-! Assemble the actual mixed call/decoder source loop from one universally indexed body.
Each extraction remains an opaque call with its saved contract; the following decoder is
an explicit primitive action. Source equality uses the canonical expansion uniqueness rule. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedBlocks
open FormalRV.System.SysProg FormalRV.QParamSpecSys Materialize
open Surface25Completion Surface25ServiceBounds
open Surface25RepeatedSource (file loopBody args callTime decoder decodeOp localOps bodyOps)
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

noncomputable def tailBlock (i : Nat) : SourceServices.Block timing file.gadgets file.witness
    Surface25ParsedSpec.fields (VerifiedResources.factoryDemand factories) [("i", i)] []
    (212175 * i) (.op decoder) :=
  PrimitiveSourceAssembly.block (.op (by rfl)) rfl

noncomputable def joined (i : Nat) : SourceServices.Block timing file.gadgets file.witness
    Surface25ParsedSpec.fields (VerifiedResources.factoryDemand factories) [("i", i)] []
    (212175 * i) (.seq (.call "surfaceRound" args callTime) (.op decoder)) :=
  ⟨(Surface25RepeatedCall.call i).groups ++ (tailBlock i).groups,
    (Surface25RepeatedCall.call i).actions ++ (tailBlock i).actions,
    .seq (Surface25RepeatedCall.call i).layout (tailBlock i).layout,
    (Surface25RepeatedCall.call i).registry.append (tailBlock i).registry⟩

noncomputable def body (i : Nat) : SourceServices.Block timing file.gadgets file.witness
    Surface25ParsedSpec.fields (VerifiedResources.factoryDemand factories) [("i", i)] []
    (212175 * i) loopBody :=
  SourceBlockCoordinates.reindex (joined i) [("i", i)] (212175 * i) loopBody
    rfl rfl Surface25RepeatedSource.body_shape

noncomputable def family : SourceLoopAssembly.BodyFamily (timing := timing)
    (gadgets := file.gadgets) (globals := file.witness) (locals := [])
    (fields := Surface25ParsedSpec.fields) (extra := VerifiedResources.factoryDemand factories)
    (active := []) (offset := 0) (binder := "i") (first := 0) (step := 212175)
    (body := loopBody) := fun i ↦
  SourceBlockCoordinates.reindex (body i) [("i", 0 + i)] (0 + i * 212175) loopBody
    (by rw [Nat.zero_add]) (by rw [Nat.zero_add, Nat.mul_comm]) rfl

noncomputable def caller (n : Nat) : SourceServices.Block timing file.gadgets file.witness
    Surface25ParsedSpec.fields (VerifiedResources.factoryDemand factories) [] [] 0
    (Surface25RepeatedSource.program n) :=
  SourceLoopAssembly.assemble (by rfl) family

theorem family_groups (i : Nat) : (family i).groups = (body i).groups :=
  SourceBlockCoordinates.groups (body i) [("i", 0 + i)] (0 + i * 212175) loopBody
    (by rw [Nat.zero_add]) (by rw [Nat.zero_add, Nat.mul_comm]) rfl

theorem family_actions (i : Nat) : (family i).actions = (body i).actions :=
  SourceBlockCoordinates.actions (body i) [("i", 0 + i)] (0 + i * 212175) loopBody
    (by rw [Nat.zero_add]) (by rw [Nat.zero_add, Nat.mul_comm]) rfl

theorem groups (n : Nat) : (caller n).groups = (List.range n).flatMap (fun i ↦ (body i).groups) := by
  have gathered : (caller n).groups = (List.range n).flatMap (fun i ↦ (family i).groups) :=
    SourceLoopAssembly.collect_groups family (List.range n)
  exact gathered.trans (congrArg (List.flatMap · (List.range n)) (funext family_groups))

theorem actions (n : Nat) : (caller n).actions = (List.range n).flatMap (fun i ↦ (body i).actions) := by
  have gathered : (caller n).actions = (List.range n).flatMap (fun i ↦ (family i).actions) :=
    SourceLoopAssembly.collect_actions family (List.range n)
  exact gathered.trans (congrArg (List.flatMap · (List.range n)) (funext family_actions))

theorem exact_ops (n : Nat) : (caller n).groups.flatMap GadgetServices.CertifiedGroup.ops =
    Surface25RepeatedSource.ops n :=
  (caller n).layout.expands.unique (Surface25RepeatedSource.source n)

noncomputable def parsed : SourceServices.Block timing file.gadgets file.witness
    Surface25ParsedSpec.fields (VerifiedResources.factoryDemand factories) [] [] 0 file.body :=
  SourceBlockCoordinates.reindex (caller 21) [] 0 file.body rfl rfl Surface25RepeatedSource.file_shape

theorem parsed_ops : parsed.groups.flatMap GadgetServices.CertifiedGroup.ops =
    Surface25RepeatedSource.ops 21 := exact_ops 21

theorem operation_count : (parsed.groups.flatMap GadgetServices.CertifiedGroup.ops).length =
    109389 := by rw [parsed_ops, Surface25RepeatedSource.operation_count]

#verify_clean tailBlock
#verify_clean joined
#verify_clean body
#verify_clean family
#verify_clean caller
#verify_clean family_groups
#verify_clean family_actions
#verify_clean groups
#verify_clean actions
#verify_clean exact_ops
#verify_clean parsed
#verify_clean parsed_ops
#verify_clean operation_count
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedBlocks
