import FormalRV.Examples.GadgetServices.BatchExecutionFamily
import FormalRV.QParamSpecSys.SourceAssembly.SourceLoopAssembly

/-! Source-bound batch assembly from one proved allocation / opaque pulse / release trip.
Loop length and caller identities are parameters; no finite parent checker is invoked.
-/
namespace FormalRV.Examples.GadgetServices.BatchSourceFamily
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open Materialize SourceServices BatchMemoryFamily
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def context : SingleGateCall.Context := {QuantifiedNested.context with factories := []}

def kind (release : Bool) : SysOpKind :=
  if release then .releaseAncilla (.lit 1) else .requestAncilla (.lit 1)

def template (release : Bool) : SysOp :=
  {kind := kind release, qubits := [⟨.anc, .add (.var "abase") (.var "i"), none, none⟩],
   startAt := ⟨.lit (if release then 1000 else 0), .ns⟩}

def tripSource : SysProg := .seq (.op (template false))
  (.seq (.call "pulse" [.var "q"] ⟨.lit 0, .ns⟩) (.op (template true)))

def loopSource : SysProg :=
  .forRange "i" (.lit 0) (.var "count") ⟨.lit 1000, .ns⟩ tripSource

theorem batch_from_text : (QuantifiedNested.program.gadgets.find?
    (fun g ↦ g.name == "batch")).map SysGadget.body = some loopSource := by decide +kernel

def locals (count q abase : Nat) : Bindings := [("count", count), ("q", q), ("abase", abase)]

def primitive (release : Bool) (base index time : Nat) :
    GadgetServices.CertifiedGroup QuantifiedNested.timing
      (envOf QuantifiedNested.program.witness) (VerifiedResources.factoryDemand []) :=
  ⟨⟨time, time + (if release then 0 else 1000),
      ⟨0, 0, 0, 0, 0, if release then 0 else 1⟩⟩,
    [operation (kind release) base index time], by
    cases release <;>
      simp [kind, GadgetServices.check, operation, MachineContract.traceWindows,
        Laws.peakSpec, Laws.loadAt, Laws.covers, MachineContract.Axis.all,
        MachineContract.weight, MachineContract.ratePerUs, MachineContract.preparedQubits,
        VerifiedResources.factoryDemand, GadgetServices.Profile.capacity, wGate, wMagicAt,
        wMagic, wDecodeAt, bandBits, opHoldNsAt, opHoldNs, Time.toNs, nexpr_eval]⟩

def direct (release : Bool) (count q abase epoch i : Nat) :
    Block QuantifiedNested.timing QuantifiedNested.program.gadgets
      QuantifiedNested.program.witness QuantifiedNested.specFields
      (VerifiedResources.factoryDemand []) (("i", i) :: locals count q abase) ["batch"]
      (epoch + i * 1000) (.op (template release)) := by
  let time := epoch + i * 1000 + (if release then 1000 else 0)
  have actual : instantiateOp ((("i", i) :: locals count q abase) ++
      QuantifiedNested.program.witness) (epoch + i * 1000) (template release) =
      operation (kind release) abase i time := by
    cases release <;> simp [instantiateOp, literalBindings, substOp, substIdx, template,
      operation, kind, locals, List.find?, Time.toNs, nexpr_eval, time]
  refine ⟨[primitive release abase i time],
    [.primitive (operation (kind release) abase i time)], ?_,
    .cons (.primitive _ _ rfl) .nil⟩
  simpa only [actual] using Layout.op
    (gadgets := QuantifiedNested.program.gadgets) (fields := QuantifiedNested.specFields)
    (locals := (("i", i) :: locals count q abase)) (active := ["batch"])
    (offset := epoch + i * 1000) (op := template release)
    (group := primitive release abase i time) (by cases release <;> rfl)
    (by simp only [actual]; rfl)

def pulse (count q abase epoch i : Nat) :
    Block QuantifiedNested.timing QuantifiedNested.program.gadgets
      QuantifiedNested.program.witness QuantifiedNested.specFields
      (VerifiedResources.factoryDemand []) (("i", i) :: locals count q abase) ["batch"]
      (epoch + i * 1000) (.call "pulse" [.var "q"] ⟨.lit 0, .ns⟩) :=
  SingleGateCall.instantiate context q
    (("i", i) :: locals count q abase) ["batch"] (epoch + i * 1000)
    [.var "q"] ⟨.lit 0, .ns⟩ (by rfl) (by rfl) (by rfl)

def trip (count q abase epoch i : Nat) :
    Block QuantifiedNested.timing QuantifiedNested.program.gadgets
      QuantifiedNested.program.witness QuantifiedNested.specFields
      (VerifiedResources.factoryDemand []) (("i", i) :: locals count q abase) ["batch"]
      (epoch + i * 1000) tripSource :=
  let first := direct false count q abase epoch i
  let middle := pulse count q abase epoch i
  let last := direct true count q abase epoch i
  ⟨first.groups ++ (middle.groups ++ last.groups),
    first.actions ++ (middle.actions ++ last.actions),
    .seq first.layout (.seq middle.layout last.layout),
    first.registry.append (middle.registry.append last.registry)⟩

theorem trip_actions (count q abase epoch i : Nat) :
    (trip count q abase epoch i).actions = BatchMemoryFamily.body q abase epoch i := by
  simp [trip, direct, pulse, SingleGateCall.instantiate, memorySummary,
    SingleGateCall.storage, SingleGateCall.memory, SingleGateCall.output,
    localInputs, SingleGateCall.inputs, CallLifetimeContract.retained,
    CallLifetimeContract.ordered, StableSort.byTime_eq, CallLifetimeContract.borrowed,
    SingleGateCall.operation, LifetimeFrame.opened, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.usedKeys, Lifetimes.releasedKeys,
    Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, context, QuantifiedNested.context, summary,
    BatchMemoryFamily.body, kind, SourceCompletion.start, Time.toNs, nexpr_eval,
    Nat.add_mul, Nat.add_assoc, List.filter, List.eraseDups, List.eraseDupsBy,
    List.eraseDupsBy.loop]

def family (count q abase epoch : Nat) :
    SourceLoopAssembly.BodyFamily (timing := QuantifiedNested.timing)
      (gadgets := QuantifiedNested.program.gadgets) (globals := QuantifiedNested.program.witness)
      (fields := QuantifiedNested.specFields) (extra := VerifiedResources.factoryDemand [])
      (locals := locals count q abase) (active := ["batch"]) (offset := epoch)
      (binder := "i") (first := 0) (step := 1000) (body := tripSource) := fun i ↦
  ⟨(trip count q abase epoch i).groups, (trip count q abase epoch i).actions,
    by simpa only [Nat.zero_add] using (trip count q abase epoch i).layout,
    (trip count q abase epoch i).registry⟩

def block (count q abase epoch : Nat) :
    Block QuantifiedNested.timing QuantifiedNested.program.gadgets
      QuantifiedNested.program.witness QuantifiedNested.specFields
      (VerifiedResources.factoryDemand []) (locals count q abase) ["batch"] epoch loopSource :=
  SourceLoopAssembly.assemble (by rfl) (family count q abase epoch)

theorem block_actions (count q abase epoch : Nat) :
    (block count q abase epoch).actions =
      CallMemoryIterations.actions (BatchMemoryFamily.body q abase epoch) count := by
  change (SourceLoopAssembly.collect (family count q abase epoch)
    (List.range count)).actions = _
  rw [SourceLoopAssembly.collect_actions]
  simp only [family, trip_actions, CallMemoryIterations.actions]

def memory (count q abase epoch : Nat) :
    CallMemory.Certificate QuantifiedNested.timing (envOf QuantifiedNested.program.witness)
      (block count q abase epoch).actions [(.data, q)] := by
  rw [block_actions]
  exact BatchMemoryFamily.certificate _ q abase epoch count

theorem trip_ops (count abase epoch i : Nat) :
    (trip count 0 abase epoch i).groups.flatMap GadgetServices.CertifiedGroup.ops =
      BatchExecutionFamily.body abase epoch i := by
  simp [trip, direct, pulse, SingleGateCall.instantiate, ReservationAdmission.composed,
    GadgetServices.composeWithin, GadgetServices.compose,
    primitive, SingleGateCall.primitive, BatchExecutionFamily.body, kind,
    SourceCompletion.start, Time.toNs, nexpr_eval, Nat.add_mul, Nat.add_assoc,
    List.flatMap_cons, List.flatMap_nil]
  rfl

theorem block_ops (count abase epoch : Nat) :
    (block count 0 abase epoch).groups.flatMap GadgetServices.CertifiedGroup.ops =
      BatchExecutionFamily.trace abase epoch count := by
  change (SourceLoopAssembly.collect (family count 0 abase epoch)
    (List.range count)).groups.flatMap _ = _
  rw [SourceLoopAssembly.collect_groups, List.flatMap_assoc]
  simp only [family, trip_ops, BatchExecutionFamily.trace]

theorem physical (count abase epoch : Nat) :
    ∃ result : VerifiedResources.Certificate QuantifiedNested.timing
      (envOf QuantifiedNested.program.witness) QuantifiedNested.supply [] 1
      (Materialize.asProgram ((block count 0 abase epoch).groups.flatMap
        GadgetServices.CertifiedGroup.ops)), result.ledger.peak ≤ 2 := by
  rw [block_ops]
  obtain ⟨result, _, peak⟩ := BatchExecutionFamily.resources _ abase epoch count
  exact ⟨result, peak⟩

theorem every_memory_prefix (count q abase epoch : Nat)
    {front rest : List CallMemory.Event}
    (partition : CallMemory.events (envOf QuantifiedNested.program.witness)
      (block count q abase epoch).actions = front ++ rest) :
    ∃ middle, CallMemory.run QuantifiedNested.timing (envOf QuantifiedNested.program.witness)
      front (CallMemory.initial [(.data, q)]) = some middle ∧ CallMemory.demand middle ≤ 2 := by
  rw [block_actions] at partition
  obtain ⟨middle, ran, bound⟩ := (BatchMemoryFamily.certificate
    (envOf QuantifiedNested.program.witness) q abase epoch count).prefix_exists partition
  rw [BatchMemoryFamily.final_peak] at bound
  exact ⟨middle, ran, bound.trans (by split <;> omega)⟩

theorem million_trip_memory (abase epoch : Nat) :
    ∃ cert : CallMemory.Certificate QuantifiedNested.timing
      (envOf QuantifiedNested.program.witness) (block 1000000 0 abase epoch).actions [(.data, 0)],
      cert.final.peak = 2 := by
  rw [block_actions]
  exact ⟨BatchMemoryFamily.certificate _ 0 abase epoch 1000000,
    BatchMemoryFamily.final_peak _ 0 abase epoch 1000000⟩

#verify_clean batch_from_text
#verify_clean block
#verify_clean block_actions
#verify_clean memory
#verify_clean block_ops
#verify_clean physical
#verify_clean every_memory_prefix
#verify_clean million_trip_memory
end FormalRV.Examples.GadgetServices.BatchSourceFamily
