import FormalRV.Compile.Execution.Preparation.PreparationExecution

/-!
# Execution matching with evolving preparation ports

This module is a proof-producing execution matcher with evolving preparation ports (`check`,
`certify`, `certifyAll`, `check_sound`). The matcher threads both the newest record writer and the
source allocation `Cursor` through sequences, expanded loops and independently expanded calls.
Preparation must name the correct species and exact fresh band. Measurement/frame matching reuses
the existing independent source-address checks with the port environment at that program point,
rather than a fixed initial ancilla map. Under `DeliveryLaws`, `Derivation.correct` and
`checked_execution_correct` give the quantum conclusion.
-/

namespace FormalRV.Compile.PreparationMatch

open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation
open FormalRV.Compile.PreparationExecution
open FormalRV.Compile.ExecutionSimulation (Records)
open FormalRV.QParamQEC.Syntax (CodeBlock)
open FormalRV.Compile.ExecutionLaws (run_one)

structure Cursor where
  ports : Ports := {}
  records : Records := {}

inductive Atom (code : CodeBlock) (decls : List (String × String × Nat)) :
    Cursor → SourceExecution.Action → TargetExecution.Action → Cursor → Prop where
  | ordinary {before : Cursor} {source : SourceExecution.Action} {target : TargetExecution.Action}
      {records : Records}
      (matched : ExecutionMatch.Atom code decls before.ports.addressing before.records
        source target records) :
      Atom code decls before source target { before with records := records }
  | preparation {before : Cursor} {ctx : Instrument.Context} {species : MagicSpecies}
      {destination : FormalRV.Shor.Program.GateLang.GExpr}
      (hlogical : 0 < code.k) :
      Atom code decls before (.leaf ctx (.prepMagic species destination))
        (.preparation species before.ports.family (before.ports.band species))
        { before with ports := before.ports.bind species (ctx.index destination) }

def checkAtom (code : CodeBlock) (decls : List (String × String × Nat))
    (before : Cursor) (source : SourceExecution.Action) (target : TargetExecution.Action) :
    Option { after : Cursor // Atom code decls before source target after } :=
  match source, target with
  | .leaf ctx (.prepMagic species _), .preparation actual family band =>
      if hs : actual = species then
        if hf : family = before.ports.family then
          if hb : band = before.ports.band species then
            if hk : 0 < code.k then
              some ⟨_, by subst actual family band; exact .preparation hk⟩
            else none
          else none
        else none
      else none
  | source, target => do
      let matched ← ExecutionMatch.checkAtom code decls before.ports.addressing before.records
        source target
      return ⟨_, .ordinary matched.property⟩

inductive Derivation (code : CodeBlock) (decls : List (String × String × Nat)) :
    Cursor → SourceExecution.Action → List TargetExecution.Action → Cursor → Prop where
  | skip (before) : Derivation code decls before .skip [] before
  | leaf {before after source target} (matched : Atom code decls before source target after) :
      Derivation code decls before source [target] after
  | seq {before middle after first second left right}
      (a : Derivation code decls before first left middle)
      (b : Derivation code decls middle second right after) :
      Derivation code decls before (.seq first second) (left ++ right) after

structure Prefix (code : CodeBlock) (decls : List (String × String × Nat))
    (before : Cursor) (source : SourceExecution.Action) (input : List TargetExecution.Action) where
  after : Cursor
  consumed : List TargetExecution.Action
  rest : List TargetExecution.Action
  coverage : input = consumed ++ rest
  derivation : Derivation code decls before source consumed after

def certify (code : CodeBlock) (decls : List (String × String × Nat))
    (before : Cursor) (source : SourceExecution.Action) (input : List TargetExecution.Action) :
    Option (Prefix code decls before source input) :=
  match source with
  | .skip => some ⟨before, [], input, rfl, .skip before⟩
  | .seq first second => do
      let left ← certify code decls before first input
      let right ← certify code decls left.after second left.rest
      return {
        after := right.after
        consumed := left.consumed ++ right.consumed
        rest := right.rest
        coverage := left.coverage.trans
          ((congrArg (List.append left.consumed) right.coverage).trans
            (List.append_assoc left.consumed right.consumed right.rest).symm)
        derivation := .seq left.derivation right.derivation }
  | source => match input with
      | [] => none
      | target :: rest => do
          let checked ← checkAtom code decls before source target
          return ⟨checked.val, [target], rest, rfl, .leaf checked.property⟩

def certifyAll (code : CodeBlock) (decls : List (String × String × Nat))
    (before : Cursor) (source : SourceExecution.Action) (input : List TargetExecution.Action) :
    Option { after : Cursor // Derivation code decls before source input after } := do
  let covered ← certify code decls before source input
  if hempty : covered.rest = [] then
    let hcoverage : input = covered.consumed :=
      covered.coverage.trans (by simp only [hempty, List.append_nil])
    return ⟨covered.after, Eq.mpr
      (congrArg (fun instructions ↦ Derivation code decls before source instructions covered.after)
        hcoverage) covered.derivation⟩
  else none

def check (code : CodeBlock) (decls : List (String × String × Nat))
    (before : Cursor) (source : SourceExecution.Action) (input : List TargetExecution.Action) :
    Bool :=
  (certifyAll code decls before source input).isSome

theorem check_sound (code : CodeBlock) (decls : List (String × String × Nat))
    (before : Cursor) (source : SourceExecution.Action) (input : List TargetExecution.Action)
    (h : check code decls before source input = true) :
    ∃ after, Derivation code decls before source input after := by
  unfold check at h
  cases hc : certifyAll code decls before source input with
  | none => simp [hc] at h
  | some result => exact ⟨result.val, result.property⟩

def lift (ports : Ports) (state : Instrument.State (Matrix d d ℂ)) :
    Instrument.State (Memory d) :=
  { quantum := ⟨state.quantum, ports⟩, records := state.records }

def lower (state : Instrument.State (Memory d)) : Instrument.State (Matrix d d ℂ) :=
  { quantum := state.quantum.density, records := state.records }

def Cursor.observe (cursor : Cursor) (initial : CReg → Nat → Bool)
    (state : TargetExecution.State (Matrix d d ℂ)) : Instrument.State (Memory d) :=
  lift cursor.ports (ExecutionSimulation.observe cursor.records initial state)

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Source leaf interpretation reads the current source memory's ports. No target action or
target scalar environment supplies the source preparation destination or future observable. -/
noncomputable def sourceLeaf (model : OperatorModel d) (code : CodeBlock)
    (services : DeliveryModel d) : Instrument.LeafAlgebra (Memory d) := fun ctx program state ↦
  match program with
  | .prepMagic species destination => sourcePreparation services ctx species destination state
  | program =>
      (ExecutionLaws.sourceLeaf model code state.quantum.ports.addressing ctx program
        (lower state)).map (List.map (lift state.quantum.ports))

set_option backward.isDefEq.respectTransparency false in
private theorem ordinary_lift (model : OperatorModel d) (code : CodeBlock)
    (decls : List (String × String × Nat)) (services : DeliveryModel d) (ports : Ports)
    {before after : Records} {source : SourceExecution.Action} {target : TargetExecution.Action}
    (matched : ExecutionMatch.Atom code decls ports.addressing before source target after)
    (state : Instrument.State (Matrix d d ℂ)) :
    SourceExecution.run (sourceLeaf model code services) source (lift ports state) =
      (SourceExecution.run (ExecutionLaws.sourceLeaf model code ports.addressing) source state).map
        (List.map (lift ports)) := by
  cases matched with
  | meas hp hf hr => rfl
  | measP hp hf hr => rfl
  | rotation hf hm => rfl
  | frame hf => rfl
  | conditional hs hf =>
      simp only [SourceExecution.run, lift]
      split <;> rfl

/-- Quantum conditions are checked for ordinary actions. Preparation is interpreted by its
explicit encoder/carrier and has separate, algebraic code-preservation obligations below. -/
def quantumCheck (code : CodeBlock) (width : Nat) (place : AddressedPauliMatrix.Placement)
    (inventory : List GroundFactor) : TargetExecution.Action → Bool
  | .preparation _ _ _ => true
  | action => AddressedExecution.checkExecutionAction code width place inventory action

def DeliveryLaws (code : CodeBlock) (width : Nat) (place : AddressedPauliMatrix.Placement)
    (inventory : List GroundFactor) (services : DeliveryModel (Fin (2 ^ width)))
    (action : TargetExecution.Action) : Prop :=
  match action with
  | .preparation species family band =>
      ∀ S ∈ AddressedExecution.checks code width place inventory, ∀ old,
        Respects S ((services species family band).kraus old)
  | _ => True

def Simulates (code : CodeBlock) (width : Nat) (place : AddressedPauliMatrix.Placement)
    (inventory : List GroundFactor) (services : DeliveryModel (Fin (2 ^ width)))
    (initial : CReg → Nat → Bool) (before after : Cursor)
    (source : SourceExecution.Action) (target : List TargetExecution.Action) : Prop :=
  ∀ state, AddressedExecution.GlobalSpace code width place inventory state.quantum →
    SourceExecution.run (sourceLeaf (AddressedExecution.model width place) code services)
      source (before.observe initial state) =
      .ok ((TargetExecution.run (TargetExecution.densityLeaf (AddressedExecution.model width place)
        code (delivery services)) target state).map (after.observe initial)) ∧
    ExecutionSimulation.Valid (AddressedExecution.GlobalSpace code width place inventory)
      (TargetExecution.run (TargetExecution.densityLeaf (AddressedExecution.model width place)
        code (delivery services)) target state)

theorem Atom.correct (code : CodeBlock) (decls : List (String × String × Nat))
    (width : Nat) (place : AddressedPauliMatrix.Placement) (inventory : List GroundFactor)
    (services : DeliveryModel (Fin (2 ^ width))) (initial : CReg → Nat → Bool)
    {before after : Cursor} {source : SourceExecution.Action} {target : TargetExecution.Action}
    (matched : Atom code decls before source target after)
    (hq : quantumCheck code width place inventory target = true)
    (hlaws : DeliveryLaws code width place inventory services target) :
    Simulates code width place inventory services initial before after source [target] := by
  intro state hs
  cases matched with
  | @ordinary source target records atom =>
      have hcheck : AddressedExecution.checkExecutionAction code width place inventory target = true := by
        cases atom <;> exact hq
      have result := ExecutionLaws.Atom.correct code decls before.ports.addressing width place inventory
        initial (delivery services) atom hcheck state hs
      refine ⟨?_, result.2⟩
      rw [Cursor.observe, ordinary_lift _ _ decls _ _ atom, result.1]
      simp only [Except.map, List.map_map]
      rfl
  | @preparation ctx species destination hlogical =>
      constructor
      · rw [run_one]
        exact preparation_correct services ctx species destination before.ports before.records initial state
      · intro next hn
        rw [run_one] at hn
        simp only [TargetExecution.densityLeaf, delivery, List.mem_singleton] at hn
        subst next
        exact (services species before.ports.family (before.ports.band species)).preserves
          (AddressedExecution.checks code width place inventory) hlaws state.quantum hs

#verify_clean check_sound
#verify_clean ordinary_lift
#verify_clean Atom.correct

omit [Fintype d] [DecidableEq d] in
private theorem collect_map
    (f : Instrument.Step (Memory d)) (g : TargetExecution.Step (Matrix d d ℂ))
    (before after : TargetExecution.State (Matrix d d ℂ) → Instrument.State (Memory d))
    (states : List (TargetExecution.State (Matrix d d ℂ)))
    (h : ∀ state ∈ states, f (before state) = .ok ((g state).map after)) :
    Instrument.collect f (states.map before) = .ok ((states.flatMap g).map after) := by
  induction states with
  | nil => rfl
  | cons state rest ih =>
      have hhead := h state List.mem_cons_self
      have htail := ih (fun next hn ↦ h next (List.mem_cons_of_mem state hn))
      simp only [List.map_cons, Instrument.collect, hhead, htail,
        List.flatMap_cons, List.map_append]

theorem Derivation.correct (code : CodeBlock) (decls : List (String × String × Nat))
    (width : Nat) (place : AddressedPauliMatrix.Placement) (inventory : List GroundFactor)
    (services : DeliveryModel (Fin (2 ^ width))) (initial : CReg → Nat → Bool)
    {before after : Cursor} {source : SourceExecution.Action}
    {target : List TargetExecution.Action}
    (matched : Derivation code decls before source target after)
    (hq : ∀ action ∈ target, quantumCheck code width place inventory action = true)
    (hlaws : ∀ action ∈ target, DeliveryLaws code width place inventory services action) :
    Simulates code width place inventory services initial before after source target := by
  induction matched with
  | skip cursor =>
      intro state hs
      exact ⟨rfl, by simpa [ExecutionSimulation.Valid, TargetExecution.run] using hs⟩
  | leaf atom =>
      exact Atom.correct code decls width place inventory services initial atom
        (hq _ List.mem_cons_self) (hlaws _ List.mem_cons_self)
  | @seq before middle after first second left right a b ihLeft ihRight =>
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

/-- Whole actual-AST quantum and record simulation including allocation and T/Y/CCZ delivery.
All equality is derived. Preparation's remaining encoder boundary consists of local Kraus
range/commutation laws, while ordinary actions supply the existing signed-Pauli checks. -/
theorem checked_execution_correct (code : CodeBlock) (decls : List (String × String × Nat))
    (width : Nat) (place : AddressedPauliMatrix.Placement) (inventory : List GroundFactor)
    (services : DeliveryModel (Fin (2 ^ width))) (initial : CReg → Nat → Bool)
    (sourceGadgets : PPMGadgetEnv) (targetGadgets : List FormalRV.QParamQEC.Syntax.Gadget)
    (sourceContext : Instrument.Context) (targetContext : TargetExecution.Context)
    (sourceProgram : QParamPPMAST) (targetProgram : FormalRV.QParamQEC.Syntax.Prog)
    (sourceFuel targetFuel budget : Nat) (instructions : List TargetExecution.Action)
    (expanded : TargetExecution.expand targetGadgets budget targetFuel targetContext
      targetProgram.spine = .ok instructions)
    (before : Cursor)
    (hmatched : check code decls before
      (SourceExecution.expand sourceGadgets sourceFuel sourceContext sourceProgram) instructions = true)
    (hq : instructions.all (quantumCheck code width place inventory) = true)
    (hlaws : ∀ action ∈ instructions, DeliveryLaws code width place inventory services action)
    (state : TargetExecution.State (AddressedPauliMatrix.Density width))
    (hs : AddressedExecution.GlobalSpace code width place inventory state.quantum) :
    ∃ after : Cursor, ∃ outputs,
      TargetExecution.denote
        (TargetExecution.densityLeaf (AddressedExecution.model width place) code (delivery services))
        targetGadgets budget targetFuel targetContext targetProgram state = .ok outputs ∧
      Instrument.eval (sourceLeaf (AddressedExecution.model width place) code services)
          sourceGadgets sourceFuel sourceContext sourceProgram (before.observe initial state) =
        .ok (outputs.map (after.observe initial)) ∧
      ExecutionSimulation.Valid (AddressedExecution.GlobalSpace code width place inventory) outputs := by
  obtain ⟨after, matched⟩ := check_sound code decls before _ _ hmatched
  have result := matched.correct code decls width place inventory services initial
    (List.all_eq_true.mp hq) hlaws state hs
  rw [SourceExecution.run_expand] at result
  refine ⟨after, _, ?_, result⟩
  simp only [TargetExecution.denote, expanded, Except.map]

#verify_clean Derivation.correct
#verify_clean checked_execution_correct

end FormalRV.Compile.PreparationMatch
