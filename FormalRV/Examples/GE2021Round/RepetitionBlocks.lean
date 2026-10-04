import FormalRV.Examples.GE2021Round.RepetitionCall
import FormalRV.QParamSpecSys.SourceAssembly.SourceBlockCoordinates

/-! Source assembly retains one opaque contract per extraction and a separate sized
decoder after the loop. The body constructor is quantified, not unrolled. -/
namespace FormalRV.Examples.GE2021Round.RepetitionBlocks
open FormalRV.System.SysProg QParamSpecSys Materialize Resource
open RepetitionSource (file globals loopBody loop decoder decodeOp)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

noncomputable def family (n : Nat) : SourceLoopAssembly.BodyFamily (timing := timing)
    (gadgets := (file n).gadgets) (globals := globals n) (locals := [])
    (fields := RepetitionInput.fields n) (extra := VerifiedResources.factoryDemand [])
    (active := []) (offset := 0) (binder := "i") (first := 0) (step := 353800)
    (body := loopBody) := fun i ↦
  SourceBlockCoordinates.reindex (RepetitionCall.call n i) [("i", 0 + i)]
    (0 + i * 353800) loopBody (by rw [Nat.zero_add]) (by rw [Nat.zero_add, Nat.mul_comm]) rfl

noncomputable def calls (n : Nat) : SourceServices.Block timing (file n).gadgets (globals n)
    (RepetitionInput.fields n) (VerifiedResources.factoryDemand []) [] [] 0 loop :=
  SourceLoopAssembly.assemble (by rfl) (family n)

noncomputable def tailBlock (n : Nat) : SourceServices.Block timing (file n).gadgets (globals n)
    (RepetitionInput.fields n) (VerifiedResources.factoryDemand []) [] [] 0 (.op decoder) :=
  PrimitiveSourceAssembly.block (.op (by rfl)) rfl

noncomputable def caller (n : Nat) : SourceServices.Block timing (file n).gadgets (globals n)
    (RepetitionInput.fields n) (VerifiedResources.factoryDemand []) [] [] 0 (file n).body :=
  ⟨(calls n).groups ++ (tailBlock n).groups, (calls n).actions ++ (tailBlock n).actions,
    .seq (calls n).layout (tailBlock n).layout,
    (calls n).registry.append (tailBlock n).registry⟩

theorem call_groups (n : Nat) : (calls n).groups =
    (List.range n).flatMap (fun i ↦ (RepetitionCall.call n i).groups) :=
  SourceLoopAssembly.collect_groups (family n) (List.range n)

theorem call_actions (n : Nat) : (calls n).actions =
    (List.range n).flatMap (fun i ↦ (RepetitionCall.call n i).actions) :=
  SourceLoopAssembly.collect_actions (family n) (List.range n)

theorem exact_ops (n : Nat) : (caller n).groups.flatMap GadgetServices.CertifiedGroup.ops =
    RepetitionSource.ops n := (caller n).layout.expands.unique (RepetitionSource.source n)

#verify_clean family
#verify_clean calls
#verify_clean tailBlock
#verify_clean caller
#verify_clean call_groups
#verify_clean call_actions
#verify_clean exact_ops
end FormalRV.Examples.GE2021Round.RepetitionBlocks
