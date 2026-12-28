import FormalRV.Compile.Execution.ObservedPreparationExecution

/-!
# Simulation under a changing active-register observation

This module proves simulation of the whole execution under a changing active-register observation.
The logical source interpreter is independent of physical allocation. Every preparation can leave
entangled discarded blocks behind, while record lookup still follows the latest writer. `Compatible`
and `Simulates` state the local certificates, which contain finite operator diagrams;
`atom_correct`, `derivation_correct` and `execution_correct`, the last over the actual parametric
AST semantics, never assume source/target channel equality. Producing those diagrams and proving
that the initial observation represents the intended logical input are separate certificate
obligations, not implicit consequences of the syntactic compiler matcher.
-/

namespace FormalRV.Compile.PreparationObservedSimulation

open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation
open FormalRV.Compile.PreparationExecution
open FormalRV.Compile.PreparationMatch (Cursor)
open FormalRV.Compile.ObservedPreparationExecution
open FormalRV.QParamQEC.Syntax (CodeBlock)

variable {L P : Type*} [Fintype L] [Fintype P] [DecidableEq L] [DecidableEq P]

theorem atom_natural (logical : LogicalModel L) (physical : OperatorModel P)
    (code : CodeBlock) (decls : List (String × String × Nat)) (services : DeliveryModel P)
    (observations : Ports → Kraus P L) {before after : Cursor}
    {source : SourceExecution.Action} {target : TargetExecution.Action}
    (matched : PreparationMatch.Atom code decls before source target after)
    (h : AtomCompatible logical physical code services observations before.ports source)
    (state : Instrument.State (Matrix P P ℂ)) :
    SourceExecution.run (sourceLeaf logical) source (liftState (observations before.ports) state) =
      (SourceExecution.run (PreparationMatch.sourceLeaf physical code services) source
        (PreparationMatch.lift before.ports state)).map
        (List.map (observeMemory observations)) := by
  cases matched with
  | ordinary atom =>
      exact ordinaryAtom_natural logical physical code decls services observations before.ports
        atom h state
  | preparation hk =>
      exact preparation_natural logical services observations before.ports _ _ _ h state

inductive Compatible (logical : LogicalModel L) (physical : OperatorModel P)
    (code : CodeBlock) (decls : List (String × String × Nat)) (services : DeliveryModel P)
    (observations : Ports → Kraus P L) :
    {before after : Cursor} → {source : SourceExecution.Action} →
    {target : List TargetExecution.Action} →
    PreparationMatch.Derivation code decls before source target after → Prop where
  | skip (cursor) : Compatible logical physical code decls services observations (.skip cursor)
  | leaf {before after source target}
    (atom : PreparationMatch.Atom code decls before source target after)
      (compatible : AtomCompatible logical physical code services observations before.ports
      source) : Compatible logical physical code decls services observations (.leaf atom)
  | seq {before middle after first second left right}
      {a : PreparationMatch.Derivation code decls before first left middle}
      {b : PreparationMatch.Derivation code decls middle second right after}
      (ca : Compatible logical physical code decls services observations a)
      (cb : Compatible logical physical code decls services observations b) :
      Compatible logical physical code decls services observations (.seq a b)

def Simulates (logical : LogicalModel L) (code : CodeBlock) (width : Nat)
    (place : AddressedPauliMatrix.Placement) (inventory : List GroundFactor)
    (services : DeliveryModel (Fin (2 ^ width))) (observations : Ports → Kraus (Fin (2 ^ width)) L)
    (initial : CReg → Nat → Bool) (before after : Cursor)
    (source : SourceExecution.Action) (target : List TargetExecution.Action) : Prop :=
  ∀ state, AddressedExecution.GlobalSpace code width place inventory state.quantum →
    SourceExecution.run (sourceLeaf logical) source
      (observeState (observations before.ports) before.records initial state) =
      .ok ((TargetExecution.run (TargetExecution.densityLeaf (AddressedExecution.model width place)
        code (delivery services)) target state).map
          (observeState (observations after.ports) after.records initial)) ∧
    ExecutionSimulation.Valid (AddressedExecution.GlobalSpace code width place inventory)
      (TargetExecution.run (TargetExecution.densityLeaf (AddressedExecution.model width place)
        code (delivery services)) target state)

theorem atom_correct (logical : LogicalModel L) (code : CodeBlock)
    (decls : List (String × String × Nat)) (width : Nat) (place : AddressedPauliMatrix.Placement)
    (inventory : List GroundFactor) (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) L) (initial : CReg → Nat → Bool)
    {before after : Cursor} {source : SourceExecution.Action} {target : TargetExecution.Action}
    (matched : PreparationMatch.Atom code decls before source target after)
    (hc : AtomCompatible logical (AddressedExecution.model width place) code services observations
      before.ports source)
    (hq : PreparationMatch.quantumCheck code width place inventory target = true)
    (hlaws : PreparationMatch.DeliveryLaws code width place inventory services target) :
    Simulates logical code width place inventory services observations initial before after
      source [target] := by
  intro state hs
  have physical := matched.correct code decls width place inventory services initial hq hlaws
    state hs
  have natural := atom_natural logical (AddressedExecution.model width place) code decls services
    observations matched hc (ExecutionSimulation.observe before.records initial state)
  change _ = (SourceExecution.run _ source (before.observe initial state)).map _ at natural
  rw [physical.1] at natural
  refine ⟨?_, physical.2⟩
  simpa only [Except.map, List.map_map, Function.comp_def, observeMemory,
    PreparationMatch.Cursor.observe, PreparationMatch.lift, observeState, liftState] using! natural

omit [Fintype L] [Fintype P] [DecidableEq L] [DecidableEq P] in
private theorem collect_map (f : Instrument.Step (Matrix L L ℂ))
    (g : TargetExecution.Step (Matrix P P ℂ))
    (before after : TargetExecution.State (Matrix P P ℂ) → Instrument.State (Matrix L L ℂ))
    (states : List (TargetExecution.State (Matrix P P ℂ)))
    (h : ∀ state ∈ states, f (before state) = .ok ((g state).map after)) :
    Instrument.collect f (states.map before) = .ok ((states.flatMap g).map after) := by
  induction states with
  | nil => rfl
  | cons state rest ih =>
      have hhead := h state List.mem_cons_self
      have htail := ih (fun next hn ↦ h next (List.mem_cons_of_mem state hn))
      simp only [List.map_cons, Instrument.collect, hhead, htail,
        List.flatMap_cons, List.map_append]

theorem derivation_correct (logical : LogicalModel L) (code : CodeBlock)
    (decls : List (String × String × Nat)) (width : Nat) (place : AddressedPauliMatrix.Placement)
    (inventory : List GroundFactor) (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) L) (initial : CReg → Nat → Bool)
    {before after : Cursor} {source : SourceExecution.Action} {target : List TargetExecution.Action}
    (matched : PreparationMatch.Derivation code decls before source target after)
    (hc : Compatible logical (AddressedExecution.model width place) code decls services observations
    matched)
    (hq : ∀ action ∈ target, PreparationMatch.quantumCheck code width place inventory action = true)
    (hlaws : ∀ action ∈ target, PreparationMatch.DeliveryLaws code width place inventory services
    action) :
    Simulates logical code width place inventory services observations initial before after source
    target := by
  induction hc with
  | skip cursor =>
      intro state hs
      exact ⟨rfl, by simpa [ExecutionSimulation.Valid, TargetExecution.run] using hs⟩
  | leaf atom compatible =>
      exact atom_correct logical code decls width place inventory services observations initial
        atom compatible (hq _ List.mem_cons_self) (hlaws _ List.mem_cons_self)
  | @seq before middle after first second left right a b ca cb ihLeft ihRight =>
      have ha := ihLeft
        (fun action hm ↦ hq action (List.mem_append_left right hm))
        (fun action hm ↦ hlaws action (List.mem_append_left right hm))
      have hb := ihRight
        (fun action hm ↦ hq action (List.mem_append_right left hm))
        (fun action hm ↦ hlaws action (List.mem_append_right left hm))
      intro state hs
      obtain ⟨hleft, hvalid⟩ := ha state hs
      constructor
      · simp only [SourceExecution.run, hleft, Instrument.follow, TargetExecution.run_append]
        exact collect_map _ _ _ _ _ (fun next hn ↦ (hb next (hvalid next hn)).1)
      · intro out hout
        rw [TargetExecution.run_append] at hout
        obtain ⟨middleState, hm, ho⟩ := List.mem_flatMap.mp hout
        exact (hb middleState (hvalid middleState hm)).2 out ho

/-- Actual parametric AST semantics, including all expanded loops/calls and runtime frame
guards, with a fixed logical source density and a dynamically changing physical observation. -/
theorem execution_correct (logical : LogicalModel L) (code : CodeBlock)
    (decls : List (String × String × Nat)) (width : Nat) (place : AddressedPauliMatrix.Placement)
    (inventory : List GroundFactor) (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) L) (initial : CReg → Nat → Bool)
    (sourceGadgets : PPMGadgetEnv) (targetGadgets : List FormalRV.QParamQEC.Syntax.Gadget)
    (sourceContext : Instrument.Context) (targetContext : TargetExecution.Context)
    (sourceProgram : QParamPPMAST) (targetProgram : FormalRV.QParamQEC.Syntax.Prog)
    (sourceFuel targetFuel budget : Nat) (instructions : List TargetExecution.Action)
    (expanded : TargetExecution.expand targetGadgets budget targetFuel targetContext
      targetProgram.spine = .ok instructions)
    (before after : Cursor)
    (matched : PreparationMatch.Derivation code decls before
      (SourceExecution.expand sourceGadgets sourceFuel sourceContext sourceProgram) instructions after)
    (hc : Compatible logical (AddressedExecution.model width place) code decls services observations matched)
    (hq : instructions.all (PreparationMatch.quantumCheck code width place inventory) = true)
    (hlaws : ∀ action ∈ instructions, PreparationMatch.DeliveryLaws code width place inventory services action)
    (state : TargetExecution.State (AddressedPauliMatrix.Density width))
    (hs : AddressedExecution.GlobalSpace code width place inventory state.quantum) :
    ∃ outputs,
      TargetExecution.denote
        (TargetExecution.densityLeaf (AddressedExecution.model width place) code (delivery services))
        targetGadgets budget targetFuel targetContext targetProgram state = .ok outputs ∧
      Instrument.eval (sourceLeaf logical) sourceGadgets sourceFuel sourceContext sourceProgram
        (observeState (observations before.ports) before.records initial state) =
          .ok (outputs.map (observeState (observations after.ports) after.records initial)) ∧
      ExecutionSimulation.Valid (AddressedExecution.GlobalSpace code width place inventory) outputs := by
  have result := derivation_correct logical code decls width place inventory services observations
    initial matched hc (List.all_eq_true.mp hq) hlaws state hs
  rw [SourceExecution.run_expand] at result
  refine ⟨_, ?_, result⟩
  simp only [TargetExecution.denote, expanded, Except.map]

#verify_clean atom_natural
#verify_clean atom_correct
#verify_clean derivation_correct
#verify_clean execution_correct

end FormalRV.Compile.PreparationObservedSimulation
