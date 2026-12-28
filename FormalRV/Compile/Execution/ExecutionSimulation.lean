import FormalRV.Compile.Execution.SourceExecution
import FormalRV.Compile.Execution.TargetExecution

/-!
# Relational execution over source and target trees

This module defines relational execution over independently expanded source and target trees
(`Simulates`). Source records and decoded target-pair parities are separate stores (`Records`); a
record map observes the newest writer (`observe`), and fresh target pairs preserve every other
source record, including across a retained call. Composition concerns all branches and their
invariant, not just a selected measurement trace (`simulates_seq`, `Derivation.correct`,
`compiled_execution_correct`).
-/

namespace FormalRV.Compile.ExecutionSimulation

open FormalRV.QParamPPM

structure Records where
  lookup : CReg → Nat → Option TargetExecution.Pair := fun _ _ ↦ none
  used : List TargetExecution.Pair := []
  bounded : ∀ reg index pair, lookup reg index = some pair → pair ∈ used := by
    intros; contradiction

def Records.bind (records : Records) (reg : CReg) (index : Nat) (pair : TargetExecution.Pair) :
    Records where
  lookup := fun r i ↦ if r = reg ∧ i = index then some pair else records.lookup r i
  used := pair :: records.used
  bounded := by
    intro r i value h
    split at h
    · cases Option.some.inj h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (records.bounded r i value h)

def observe (records : Records) (initial : CReg → Nat → Bool) (state : TargetExecution.State α) :
    Instrument.State α :=
  { quantum := state.quantum
    records := fun reg index ↦ match records.lookup reg index with
      | some pair => state.outcomes pair
      | none => initial reg index }

theorem observe_bind_write (records : Records) (initial : CReg → Nat → Bool)
    (state : TargetExecution.State α) (reg : CReg) (index : Nat) (pair : TargetExecution.Pair)
    (outcome : Bool) (hfresh : pair ∉ records.used) :
    observe (records.bind reg index pair) initial (state.write pair outcome) =
      (observe records initial state).write reg index outcome := by
  unfold observe Instrument.State.write TargetExecution.State.write Records.bind
  congr 1
  funext r i
  by_cases hkey : r = reg ∧ i = index
  · simp [hkey]
  · simp only [hkey, ite_false]
    cases hlookup : records.lookup r i with
    | none => rfl
    | some old =>
        have hne : old ≠ pair := by
          intro heq
          subst old
          exact hfresh (records.bounded r i pair hlookup)
        simp [hne]

theorem observe_quantum (records : Records) (initial : CReg → Nat → Bool)
    (state : TargetExecution.State α) (quantum : α) :
    observe records initial { state with quantum := quantum } =
      { observe records initial state with quantum := quantum } := rfl

theorem observe_selector (records : Records) (initial : CReg → Nat → Bool)
    (state : TargetExecution.State α) (reg : CReg) (index : Nat) (pair : TargetExecution.Pair)
    (h : records.lookup reg index = some pair) :
    (observe records initial state).records reg index = state.outcomes pair := by
  simp [observe, h]

def Valid (inv : α → Prop) (states : List (TargetExecution.State α)) : Prop :=
  ∀ state ∈ states, inv state.quantum

/-- A local execution relation includes branch equality and preservation of the invariant. -/
def Simulates (source : Instrument.LeafAlgebra α)
    (target : TargetExecution.Action → TargetExecution.Step α)
    (inv : α → Prop) (initial : CReg → Nat → Bool) (before after : Records)
    (program : SourceExecution.Action) (instructions : List TargetExecution.Action) : Prop :=
  ∀ state, inv state.quantum →
    SourceExecution.run source program (observe before initial state) =
      .ok ((TargetExecution.run target instructions state).map (observe after initial)) ∧
    Valid inv (TargetExecution.run target instructions state)

theorem simulates_skip (source : Instrument.LeafAlgebra α)
    (target : TargetExecution.Action → TargetExecution.Step α)
    (inv : α → Prop) (initial : CReg → Nat → Bool) (records : Records) :
    Simulates source target inv initial records records .skip [] := by
  intro state hs
  exact ⟨rfl, by simpa [Valid, TargetExecution.run] using hs⟩

private theorem collect_map (f : Instrument.Step α) (g : TargetExecution.Step α)
    (before after : TargetExecution.State α → Instrument.State α)
    (states : List (TargetExecution.State α))
    (h : ∀ state ∈ states, f (before state) = .ok ((g state).map after)) :
    Instrument.collect f (states.map before) = .ok ((states.flatMap g).map after) := by
  induction states with
  | nil => rfl
  | cons state rest ih =>
      have hhead := h state List.mem_cons_self
      have htail := ih (fun next hn ↦ h next (List.mem_cons_of_mem state hn))
      simp only [List.map_cons, Instrument.collect, hhead, htail, List.flatMap_cons,
        List.map_append]

theorem simulates_seq (source : Instrument.LeafAlgebra α)
    (target : TargetExecution.Action → TargetExecution.Step α)
    (inv : α → Prop) (initial : CReg → Nat → Bool) (before middle after : Records)
    (first second : SourceExecution.Action) (left right : List TargetExecution.Action)
    (ha : Simulates source target inv initial before middle first left)
    (hb : Simulates source target inv initial middle after second right) :
    Simulates source target inv initial before after (.seq first second) (left ++ right) := by
  intro state hs
  obtain ⟨hleft, hv⟩ := ha state hs
  constructor
  · simp only [SourceExecution.run, hleft, Instrument.follow, TargetExecution.run_append]
    exact collect_map _ _ _ _ _ (fun next hn ↦ (hb next (hv next hn)).1)
  · intro out hout
    rw [TargetExecution.run_append] at hout
    obtain ⟨middleState, hm, ho⟩ := List.mem_flatMap.mp hout
    exact (hb middleState (hv middleState hm)).2 out ho

/-- A finite syntactic derivation records exact source action and target instruction coverage.
Local contracts are supplied only for individual nonstructural nodes; sequencing is proved. -/
inductive Derivation (atom : Records → SourceExecution.Action → TargetExecution.Action →
    Records → Prop) :
    Records → SourceExecution.Action → List TargetExecution.Action → Records → Prop where
  | skip (records) : Derivation atom records .skip [] records
  | leaf {before after program instruction} (checked : atom before program instruction after) :
      Derivation atom before program [instruction] after
  | seq {before middle after first second left right}
      (a : Derivation atom before first left middle)
      (b : Derivation atom middle second right after) :
      Derivation atom before (.seq first second) (left ++ right) after

theorem Derivation.correct
    (atom : Records → SourceExecution.Action → TargetExecution.Action → Records → Prop)
    (source : Instrument.LeafAlgebra α) (target : TargetExecution.Action → TargetExecution.Step α)
    (inv : α → Prop) (initial : CReg → Nat → Bool)
    (hlocals : ∀ before program instruction after, atom before program instruction after →
      Simulates source target inv initial before after program [instruction])
    {before after : Records} {program : SourceExecution.Action}
    {instructions : List TargetExecution.Action}
    (checked : Derivation atom before program instructions after) :
    Simulates source target inv initial before after program instructions := by
  induction checked with
  | skip records => exact simulates_skip source target inv initial records
  | leaf checked => exact hlocals _ _ _ _ checked
  | seq a b iha ihb => exact simulates_seq source target inv initial _ _ _ _ _ _ _ iha ihb

/-- The endpoint uses the original source AST and actual target AST/table. The source expansion
is proved faithful; the target expansion is the independent canonical QEC execution view.
All loop trips and resolved call bodies must be covered by the finite derivation. -/
theorem compiled_execution_correct
    (atom : Records → SourceExecution.Action → TargetExecution.Action → Records → Prop)
    (source : Instrument.LeafAlgebra α) (target : TargetExecution.Action → TargetExecution.Step α)
    (inv : α → Prop) (initial : CReg → Nat → Bool)
    (hlocals : ∀ before program instruction after, atom before program instruction after →
      Simulates source target inv initial before after program [instruction])
    (sourceGadgets : FormalRV.QParamPPM.PPMGadgetEnv)
    (targetGadgets : List FormalRV.QParamQEC.Syntax.Gadget)
    (sourceContext : Instrument.Context) (targetContext : TargetExecution.Context)
    (sourceProgram : FormalRV.QParamPPM.QParamPPMAST)
    (targetProgram : FormalRV.QParamQEC.Syntax.Prog)
    (sourceFuel targetFuel budget : Nat) (instructions : List TargetExecution.Action)
    (expanded : TargetExecution.expand targetGadgets budget targetFuel targetContext
    targetProgram.spine =
      .ok instructions)
    (before after : Records)
    (checked : Derivation atom before
    (SourceExecution.expand sourceGadgets sourceFuel sourceContext sourceProgram)
      instructions after)
    (state : TargetExecution.State α) (hs : inv state.quantum) :
    ∃ outputs,
      TargetExecution.denote target targetGadgets budget targetFuel targetContext
      targetProgram state =
        .ok outputs ∧
      Instrument.eval source sourceGadgets sourceFuel sourceContext sourceProgram
          (observe before initial state) = .ok (outputs.map (observe after initial)) ∧
      Valid inv outputs := by
  have result := checked.correct atom source target inv initial hlocals state hs
  rw [SourceExecution.run_expand] at result
  exact ⟨TargetExecution.run target instructions state, by
    simp only [TargetExecution.denote, expanded, Except.map], result⟩

#verify_clean observe_bind_write
#verify_clean observe_selector
#verify_clean simulates_seq
#verify_clean Derivation.correct
#verify_clean compiled_execution_correct

end FormalRV.Compile.ExecutionSimulation
