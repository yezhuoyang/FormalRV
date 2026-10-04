import FormalRV.Examples.GE2021Readout.MaintenanceSource
import FormalRV.Examples.GE2021Readout.ExtractionContract
import FormalRV.QParamSpecSys.Materialize.ScopeBindings
import FormalRV.QParamSpecSys.CallContracts.SourceEnvironmentLayout

/-! Exact expansion of the maintenance loop in the compiled paper readout. Scalar addresses
and the enclosing clock are arbitrary. Each extraction uses the already checked leaf template;
neither its instructions nor the nine nested loop bodies are rechecked by reduction. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceExpansion
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open GE2021Round MaintenanceSource
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 16000000
set_option Elab.async false

def scope : List String :=
  ["rv_pabase", "i", "dataBlocks", "rv_maint_patch", "rv_synbase", "bits", "gSep", "pieceLen"]

def arguments := match callSite with | .call _ args _ => args | _ => []
def dataExpr := match arguments with | a :: _ => a | _ => .lit 0
def ancillaExpr := match arguments with | _ :: a :: _ => a | _ => .lit 0
def syndromeExpr := match arguments with | _ :: _ :: a :: _ => a | _ => .lit 0
def batchLocals (locals : Bindings) (j : Nat) := ("rv_maint_decode", j) :: locals
def roundLocals (locals : Bindings) (j k : Nat) :=
  ("rv_maint_round", k) :: batchLocals locals j

def roundOps (globals locals : Bindings) (offset j k : Nat) :=
  let env := envOf (roundLocals locals j k ++ globals)
  LeafTemplate.ops globals (dataExpr.eval env) (ancillaExpr.eval env)
    (syndromeExpr.eval env) (offset + j * 1073400 + k * 353800 + 9820440)

def batchOps (globals locals : Bindings) (offset j : Nat) :=
  (List.range 3).flatMap (roundOps globals locals offset j) ++
    [instantiateOp (batchLocals locals j ++ globals) (offset + j * 1073400) decoder]

def operations (globals locals : Bindings) (offset : Nat) :=
  (List.range 9).flatMap (batchOps globals locals offset)

theorem found : Input.program.gadgets.find? (fun g ↦ g.name == "surfaceRound") =
    some LeafInput.gadget := by
  rw [← ExtractionContract.same_implementation]
  rfl

theorem call_shape : callSite = .call "surfaceRound"
    [dataExpr, ancillaExpr, syndromeExpr] ⟨.lit 9820440, .ns⟩ := by rfl

theorem seed_args : [dataExpr, ancillaExpr, syndromeExpr].all
    (exprClosed (ParameterScope.names ("rv_maint_round" :: "rv_maint_decode" :: scope))) =
      true := by decide +kernel

theorem seed_decoder : opClosed
    (ParameterScope.names ("rv_maint_decode" :: scope)) decoder = true := by decide +kernel

theorem seed_rounds : exprClosed
    (ParameterScope.names ("rv_maint_decode" :: scope)) rounds = true := by decide +kernel

theorem round_source (globals locals : Bindings) (offset j k : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    Expands Input.program.gadgets globals (roundLocals locals j k) active
      (offset + j * 1073400 + k * 353800) callSite (roundOps globals locals offset j k) := by
  rw [call_shape]
  apply Expands.call (gadget := LeafInput.gadget) fresh found
  · have supply := ScopeBindings.push (ScopeBindings.push supplied "rv_maint_decode" j)
      "rv_maint_round" k
    have closed : [dataExpr, ancillaExpr, syndromeExpr].all
        (exprClosed (roundLocals locals j k ++ globals)) = true := by
      apply List.all_eq_true.mpr
      intro expr member
      exact ParameterScope.closure_transfer supply (List.all_eq_true.mp seed_args expr member)
    simpa only [exprClosed, Bool.and_true, Bool.true_and] using closed
  · exact LeafTemplate.source Input.program.gadgets globals _ _ _ _ ("surfaceRound" :: active)

theorem batch_count (globals locals : Bindings) (j : Nat) (legal : j < 9) :
    rounds.eval (envOf (batchLocals locals j ++ globals)) = 3 := by
  apply MaintenanceSource.count
  simpa only [batchLocals, List.cons_append, ScopeBindings.value_here] using legal

theorem round_trips (globals locals : Bindings) (offset j : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) (indices : List Nat) :
    Trips Input.program.gadgets globals (batchLocals locals j) active
      (offset + j * 1073400) "rv_maint_round" 0 353800 callSite indices
      (indices.flatMap (roundOps globals locals offset j)) := by
  induction indices with
  | nil => exact .nil
  | cons k rest ih =>
      apply Trips.cons _ ih
      simpa only [Nat.zero_add] using
        (round_source globals locals offset j k active fresh supplied)

theorem batch_source (globals locals : Bindings) (offset j : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) (legal : j < 9) :
    Expands Input.program.gadgets globals (batchLocals locals j) active
      (offset + j * 1073400) batch (batchOps globals locals offset j) := by
  have shape : batch = .seq
      (.forRange "rv_maint_round" (.lit 0) rounds ⟨.lit 353800, .ns⟩ callSite)
      (.op decoder) := rfl
  rw [shape]
  apply Expands.seq
  · apply Expands.loop
    · have closed := ParameterScope.closure_transfer
        (ScopeBindings.push supplied "rv_maint_decode" j) seed_rounds
      simpa only [exprClosed, Bool.true_and, Bool.and_true] using closed
    · simpa only [nexpr_eval, Time.toNs, batch_count globals locals j legal,
        Nat.sub_zero] using round_trips globals locals offset j active fresh supplied (List.range 3)
  · exact Expands.op (ParameterScope.every_operation_payload seed_decoder
      (ScopeBindings.push supplied "rv_maint_decode" j))

theorem batch_trips (globals locals : Bindings) (offset : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies scope (locals ++ globals))
    (indices : List Nat) (legal : ∀ j ∈ indices, j < 9) :
    Trips Input.program.gadgets globals locals active offset "rv_maint_decode" 0 1073400
      batch indices (indices.flatMap (batchOps globals locals offset)) := by
  induction indices with
  | nil => exact .nil
  | cons j rest ih =>
      apply Trips.cons _ (ih (fun k member ↦ legal k (List.mem_cons_of_mem j member)))
      simpa only [Nat.zero_add] using
        (batch_source globals locals offset j active fresh supplied (legal j List.mem_cons_self))

/-- The actual parsed nested loop, at every supplied caller scope and clock. -/
theorem source (globals locals : Bindings) (offset : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    Expands Input.program.gadgets globals locals active offset loop
      (operations globals locals offset) := by
  rw [loop_structure]
  apply Expands.loop (by rfl)
  exact batch_trips globals locals offset active fresh supplied (List.range 9)
    (fun _ member ↦ List.mem_range.mp member)

theorem closed (globals locals : Bindings) (offset : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    (operations globals locals offset).all (opClosed []) = true :=
  SourceEnvironmentLayout.expanded_closed (source globals locals offset active fresh supplied)

#verify_clean found
#verify_clean call_shape
#verify_clean seed_args
#verify_clean seed_decoder
#verify_clean seed_rounds
#verify_clean round_source
#verify_clean batch_count
#verify_clean round_trips
#verify_clean batch_source
#verify_clean batch_trips
#verify_clean source
#verify_clean closed
end FormalRV.Examples.GE2021Readout.MaintenanceExpansion
