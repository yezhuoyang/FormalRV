import FormalRV.Examples.LoopFrames.Certificate
import FormalRV.QParamSpecSys.Instrument.SystemEventSSA

/-! Universal historical SSA for the actual OCaml-emitted nested loop, with its optional
allocation and retirement wrappers. The local contract is on actual scoped runtime events,
not an equality checked at the authored n=3 witness. Physical resource admission still uses
the separately proved machine certificates; arbitrary n need not fit that finite machine. -/
namespace FormalRV.Examples.LoopFrames.ParametricSSA

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open FormalRV.Compile WholeTraceSSA SystemInstrument SystemInstrumentTrace SystemEventSSA
open FormalRV.QParamPPM.Instrument Certificate
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def iteration : SysProg := match Slow.program.body with
  | .forRange _ _ _ _ body => body
  | _ => .skip

def iterationEvents (n i offset : Nat) : List Event :=
  SystemPotentialSSA.inventory (fun _ _ _ ↦ []) (bind (env n 0) "i" i) offset iteration

theorem iteration_births (n i offset : Nat) :
    births (iterationEvents n i offset) = (List.range (i + 1)).map
      (fun j ↦ (⟨2, i * (n - 1 + 1) + j⟩ : Identity)) := by
  have empty : (List.range (i + 1)).flatMap (fun _ ↦ ([] : List Identity)) = [] :=
    List.flatMap_eq_nil_iff.mpr (fun _ _ ↦ rfl)
  simp [iterationEvents, iteration, Slow.program, SystemPotentialSSA.inventory, births,
    identities, allocations, ProtocolSSA.writes, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
    Protocol.recordKeys, nexpr_eval, SystemInstrument.bind, env, quantum,
    List.flatMap_append, List.flatMap_assoc, Function.comp_def, empty, Nat.add_assoc]

theorem iteration_contract (n i offset : Nat) (inside : i < n) :
    Contract (fun space ↦ if space = 2 then i * n else 0)
      (fun space ↦ if space = 2 then n else 0) (iterationEvents n i offset) := by
  have positive : n - 1 + 1 = n := by omega
  constructor
  · rw [iteration_births, positive]
    exact List.nodup_range.map (fun a b same ↦ by
      have equal := congrArg Identity.index same
      simp only [Identity.index] at equal
      omega)
  · intro key member
    rw [iteration_births, positive] at member
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp member
    have bounded := List.mem_range.mp hj
    simp only [Inside, ite_true]
    omega

theorem actual_inventory (n offset : Nat) :
    SystemPotentialSSA.inventory (fun _ _ _ ↦ []) (env n 0) offset Slow.program.body =
      (List.range n).flatMap (fun i ↦ iterationEvents n i
        (offset + i * period.toNs (env n 0))) := by
  change (List.range ((IdxExpr.var "n").eval (env n 0) - 0)).flatMap _ = _
  simp only [nexpr_eval, env, if_pos rfl, Nat.sub_zero, Nat.zero_add]
  rfl

/-- All parameter values, including zero trips, are proved by the same local contract. -/
theorem all_parameters (n offset : Nat) :
    (births (SystemPotentialSSA.inventory (fun _ _ _ ↦ [])
      (env n 0) offset Slow.program.body)).Nodup := by
  rw [actual_inventory]
  apply (SystemEventSSA.loop n 0 (fun space ↦ if space = 2 then n else 0) _ ?_).unique
  intro i hi
  simpa only [Pi.zero_apply, Nat.zero_add, mul_ite, Nat.mul_zero] using
    iteration_contract n i (offset + i * period.toNs (env n 0)) hi

/-- This statement uses actual execution, arbitrary quantum leaves and every successful outcome.
The existing concrete physical-success proof establishes non-vacuity for the n=3 machine. -/
theorem actual_execution {α : Type*} (original : Leaf α) (n offset fuel : Nat)
    (state : State (α × List Event)) (outputs : List (State (α × List Event)))
    (success : execute (leaf original) [] [] fuel (env n 0) offset Slow.program.body state =
      .ok outputs) (next : State (α × List Event)) (member : next ∈ outputs) :
    ∃ events, next.quantum.2 = state.quantum.2 ++ events ∧ (births events).Nodup := by
  apply SystemEventSSA.execution original [] [] fuel (env n 0) offset Slow.program.body
    ?_ state outputs success next member
  cases fuel <;> simpa only [SystemPotentialSSA.executionInventory, List.find?_nil] using
    all_parameters n offset

/-- A projection control, not an admitted magic protocol: workspace and both record namespaces
must be present even when their numeric indices agree. -/
def annotatedFactory : SysOp :=
  {kind := .requestMagic 0, qubits := [], startAt := ⟨.lit 0, .ns⟩,
    work := [⟨.anc, .lit 7, none, none⟩],
    writes := [⟨.lit 7, .lit 7, .c⟩, ⟨.lit 7, .lit 7, .syndrome⟩]}

theorem workspace_and_records :
    births [⟨env 0 0, 0, annotatedFactory⟩] = [⟨2, 7⟩, ⟨4, 7⟩, ⟨5, 7⟩] := by decide +kernel

theorem scoped_identity_control :
    births [⟨env 0 1, 0, SystemPresence.acquire (.var "i") (.lit 1) (.lit 0)⟩,
      ⟨env 0 2, 0, SystemPresence.acquire (.var "i") (.lit 1) (.lit 0)⟩] =
      [⟨2, 1⟩, ⟨2, 2⟩] := by decide +kernel

theorem retirement_does_not_reset_ssa :
    ¬ (births [⟨env 0 0, 0, SystemPresence.acquire (.lit 0) (.lit 1) (.lit 0)⟩,
      ⟨env 0 0, 1700, SystemPresence.retire (.lit 0) (.lit 1) (.lit 0)⟩,
      ⟨env 0 0, 2000, SystemPresence.acquire (.lit 0) (.lit 1) (.lit 0)⟩]).Nodup := by
  decide +kernel

#verify_clean iteration_births
#verify_clean iteration_contract
#verify_clean actual_inventory
#verify_clean all_parameters
#verify_clean actual_execution
#verify_clean workspace_and_records
#verify_clean scoped_identity_control
#verify_clean retirement_does_not_reset_ssa

end FormalRV.Examples.LoopFrames.ParametricSSA
