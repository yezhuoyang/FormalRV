import FormalRV.Examples.GE2021Readout.ActiveExtractionExecution
import FormalRV.Examples.GE2021Readout.MaintenanceExpansion
import FormalRV.Examples.GE2021Round.RepetitionSource
import FormalRV.QParamSpecSys.Materialize.MaterializeLoopComposition
import FormalRV.QParamSpecSys.Normalization.FrameArithmetic

/-! Bind the actual active extraction loop to the saved all-count implementation. Source
assembly uses the existing collection rule; only address and clock arithmetic is caller work. -/
namespace FormalRV.Examples.GE2021Readout.ActiveExtractionSource
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize GE2021Round
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
set_option Elab.async false

def loop := (MaintenanceSource.findLoop "rv_r" Input.readout.body).get (by rfl)
def callSite := match loop with | .forRange _ _ _ _ body => body | _ => .skip
def arguments := match callSite with | .call _ args _ => args | _ => []
def dataExpr := arguments[0]!
def ancillaExpr := arguments[1]!
def syndromeExpr := arguments[2]!
def scope := ["rv_database", "pBase", "numMults", "wBase", "i", "rv_pabase",
  "dataBlocks", "rv_synbase"]

theorem shape : loop = .forRange "rv_r" (.lit 0) (.lit 27) ⟨.lit 353800, .ns⟩
    (.call "surfaceRound" [dataExpr, ancillaExpr, syndromeExpr] ⟨.lit 267840, .ns⟩) := rfl

theorem args_closed : [dataExpr, ancillaExpr, syndromeExpr].all
    (exprClosed (ParameterScope.names ("rv_r" :: scope))) = true := by decide +kernel

def data (values : String → Nat) :=
  (values "rv_database" + values "pBase" + values "numMults" % 2 *
    (values "wBase" - values "pBase") + values "i") * 729
def ancilla (values : String → Nat) :=
  values "rv_pabase" + values "i" * (values "dataBlocks" * 19656 + 19711) + 55
def syndrome (values : String → Nat) := values "rv_synbase" + values "i" * 19656

def roundOps (globals locals : Bindings) (offset i : Nat) :=
  let values := envOf ((("rv_r", i) :: locals) ++ globals)
  LeafTemplate.ops globals (dataExpr.eval values) (ancillaExpr.eval values)
    (syndromeExpr.eval values) (offset + i * 353800 + 267840)
def operations (globals locals : Bindings) (offset : Nat) :=
  (List.range 27).flatMap (roundOps globals locals offset)

theorem round_source (globals locals : Bindings) (offset i : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    Expands Input.program.gadgets globals (("rv_r", i) :: locals) active
      (offset + i*353800) callSite (roundOps globals locals offset i) := by
  change Expands _ _ _ _ _ (.call "surfaceRound" [dataExpr, ancillaExpr, syndromeExpr]
    ⟨.lit 267840, .ns⟩) _
  apply Expands.call (gadget := LeafInput.gadget) fresh MaintenanceExpansion.found
  · have closed : [dataExpr, ancillaExpr, syndromeExpr].all
        (exprClosed ((("rv_r", i) :: locals) ++ globals)) = true := by
      apply List.all_eq_true.mpr
      intro expr member
      exact ParameterScope.closure_transfer (ScopeBindings.push supplied "rv_r" i)
        (List.all_eq_true.mp args_closed expr member)
    simpa only [exprClosed, Bool.and_true, Bool.true_and] using closed
  · exact LeafTemplate.source Input.program.gadgets globals _ _ _ _ ("surfaceRound" :: active)

theorem source (globals locals : Bindings) (offset : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    Expands Input.program.gadgets globals locals active offset loop
      (operations globals locals offset) := by
  change Expands _ _ _ _ _ (.forRange "rv_r" (.lit 0) (.lit 27)
    ⟨.lit 353800, .ns⟩ callSite) _
  apply Expands.loop (by rfl)
  apply Materialize.collect_trips (f := fun i ↦ some (roundOps globals locals offset i))
  · intro i ops equal
    cases Option.some.inj equal
    simpa only [nexpr_eval, Time.toNs, Nat.zero_add] using
      round_source globals locals offset i active fresh supplied
  · exact Materialize.collect_of_trips _ _ _ (by intros; rfl)

theorem addresses (globals locals : Bindings) (i : Nat) :
    let values := envOf (locals ++ globals)
    let inner := envOf ((("rv_r", i) :: locals) ++ globals)
    dataExpr.eval inner = data values ∧ ancillaExpr.eval inner = ancilla values + 728*i ∧
      syndromeExpr.eval inner = syndrome values + 728*i := by
  have dataValue (values : String → Nat) : dataExpr.eval values = data values := rfl
  have ancillaValue (values : String → Nat) : ancillaExpr.eval values =
      values "rv_pabase" + values "i" * (values "dataBlocks"*19656+19711) +
        values "rv_r"*728+55 := rfl
  have syndromeValue (values : String → Nat) : syndromeExpr.eval values =
      values "rv_synbase"+values "i"*19656+values "rv_r"*728 := rfl
  simp [dataValue, ancillaValue, syndromeValue, data, ancilla, syndrome,
    List.cons_append, envOf, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem round_normalized (globals locals : Bindings) (offset i : Nat) :
    let values := envOf (locals ++ globals)
    NormalizedExecution.operations Resource.program.env (roundOps globals locals offset i) =
      (((Repetition.body i).map (ClockTranslation.operation Resource.program.env (353800*i))).map
        (RegisterOffset.operation Resource.program.env
          (LeafTemplate.qDelta (data values) (ancilla values))
          (LeafTemplate.cDelta (syndrome values)))).map
        (ClockTranslation.operation Resource.program.env (offset+267840)) := by
  dsimp only
  have values := addresses globals locals i
  simp only [NormalizedExecution.operations, roundOps, values.1, values.2.1, values.2.2,
    LeafTemplate.normalized, Repetition.body, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro op member
  have payload := of_decide_eq_true (List.all_eq_true.mp RepetitionSource.leaf_payloads op member)
  have fixed : PayloadNormalization.operation Resource.program.env op = op := by
    simp only [PayloadNormalization.operation, payload]
  rw [FrameArithmetic.payload_clock, FrameArithmetic.payload_register, fixed,
    FrameArithmetic.register_clock, FrameArithmetic.register_add, FrameArithmetic.clock_add]
  have quantum : (fun reg ↦ Repetition.quantum i reg +
      LeafTemplate.qDelta (data (envOf (locals ++ globals)))
        (ancilla (envOf (locals ++ globals))) reg) =
      LeafTemplate.qDelta (data (envOf (locals ++ globals)))
        (ancilla (envOf (locals ++ globals))+728*i) := by
    funext reg
    cases reg <;> simp [Repetition.quantum, LeafTemplate.qDelta, Nat.add_comm]
  have classical : (fun reg ↦ Repetition.classical i reg +
      LeafTemplate.cDelta (syndrome (envOf (locals ++ globals))) reg) =
      LeafTemplate.cDelta (syndrome (envOf (locals ++ globals))+728*i) := by
    funext reg
    simp [Repetition.classical, LeafTemplate.cDelta, Nat.add_comm]
  rw [quantum, classical]
  have time : offset+i*353800+267840 = 353800*i+(offset+267840) := by omega
  rw [time]

theorem normalized (globals locals : Bindings) (offset : Nat) :
    let values := envOf (locals ++ globals)
    NormalizedExecution.operations Resource.program.env (operations globals locals offset) =
      ExtractionFrame.operations 27 (data values) (ancilla values) (syndrome values)
        (offset+267840) := by
  dsimp only
  simp only [operations, NormalizedExecution.operations, List.map_flatMap,
    ExtractionFrame.operations, ExtractionFrame.relocated, Repetition.operations]
  exact List.flatMap_congr (fun i _ ↦ round_normalized globals locals offset i)

#verify_clean shape
#verify_clean args_closed
#verify_clean round_source
#verify_clean source
#verify_clean addresses
#verify_clean round_normalized
#verify_clean normalized
end FormalRV.Examples.GE2021Readout.ActiveExtractionSource
