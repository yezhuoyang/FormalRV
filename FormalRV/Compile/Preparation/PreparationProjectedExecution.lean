import FormalRV.Compile.Preparation.PreparationObservedSimulation
import FormalRV.Compile.Preparation.KrausDiagram

/-!
# Preparation simulation on the parent codespaces

This module proves preparation simulation on the actual parent codespaces. Finite projected
matrix-unit certificates allow physical and logical resets to have different numbers of Kraus
operators (`PreparationCompatible`, `AtomCompatible`, `preparation_natural`, `atom_natural`). The
whole execution still carries the existing two-sided parent-code invariant (`Compatible`,
`compatible_of_original`), and `atom_correct`, `derivation_correct` and `execution_correct` give the
simulation over the actual parametric AST semantics.
-/

namespace FormalRV.Compile.PreparationProjectedExecution

open FormalRV.QParamPPM
open TranslationValidation
open PreparationExecution
open PreparationMatch (Cursor)
open ObservedPreparationExecution
open FormalRV.QParamQEC.Syntax (CodeBlock)

variable {L P : Type*} [Fintype L] [Fintype P] [DecidableEq L] [DecidableEq P]

theorem checks_hermitian (code : CodeBlock) (width : Nat)
    (place : AddressedPauliMatrix.Placement) (inventory : List GroundFactor)
    (S : AddressedPauliMatrix.Density width)
    (hS : S ∈ AddressedExecution.checks code width place inventory) :
    S.conjTranspose = S := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hS
  obtain ⟨address, _, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨generator, _, rfl⟩ := List.mem_map.mp hp
  exact SignedPauliMatrix.signedMatrix_hermitian width _
    (CodeInterpretation.denseOper_real code.n generator)

theorem projector_support (checks : List (Matrix P P ℂ))
    (hermitian : ∀ S ∈ checks, S.conjTranspose = S) (ρ : Matrix P P ℂ)
    (hρ : ∀ S ∈ checks, S * ρ = ρ ∧ ρ * S = ρ) :
    PreparationTrace.projector checks * ρ * (PreparationTrace.projector checks).conjTranspose =
    ρ := by
  have hleft := PreparationTrace.projector_fixed checks ρ (fun S hS ↦ (hρ S hS).1)
  have hadjoint : ∀ S ∈ checks, S * ρ.conjTranspose = ρ.conjTranspose := by
    intro S hS
    have h := congrArg Matrix.conjTranspose (hρ S hS).2
    simpa only [Matrix.conjTranspose_mul, hermitian S hS] using h
  have hright := congrArg Matrix.conjTranspose
    (PreparationTrace.projector_fixed checks ρ.conjTranspose hadjoint)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hright
  rw [hleft, hright]

def PreparationCompatible (checks : List (Matrix P P ℂ))
    (logical : LogicalModel L) (services : DeliveryModel P)
    (observations : Ports → Kraus P L) (ports : Ports) (ctx : Instrument.Context)
    (species : MagicSpecies) (destination : FormalRV.Shor.Program.GateLang.GExpr) : Prop :=
  ∃ carrier : LogicalCarrier L species,
    logical.preparation species (ctx.index destination) = some carrier ∧
    Nonempty (KrausDiagram.Certificate
      ((observations (ports.bind species (ctx.index destination))).compose
        (carrierKraus (services species ports.family (ports.band species))))
      ((carrierKraus carrier.carrier).compose (observations ports))
      (PreparationTrace.projector checks))

def AtomCompatible (checks : List (Matrix P P ℂ))
    (logical : LogicalModel L) (physical : OperatorModel P) (code : CodeBlock)
    (services : DeliveryModel P) (observations : Ports → Kraus P L) (ports : Ports) :
    SourceExecution.Action → Prop
  | .leaf ctx (.prepMagic species destination) =>
      PreparationCompatible checks logical services observations ports ctx species destination
  | .leaf ctx program => ProductCompatible logical physical code ports (observations ports)
    ctx program
  | .guard _ _ (.leaf ctx (.frameP factors)) =>
      ProductCompatible logical physical code ports (observations ports) ctx (.frameP factors)
  | _ => False

theorem preparation_natural (checks : List (Matrix P P ℂ))
    (hermitian : ∀ S ∈ checks, S.conjTranspose = S)
    (logical : LogicalModel L) (services : DeliveryModel P)
    (observations : Ports → Kraus P L) (ports : Ports) (ctx : Instrument.Context)
    (species : MagicSpecies) (destination : FormalRV.Shor.Program.GateLang.GExpr)
    (h : PreparationCompatible checks logical services observations ports ctx species destination)
    (state : Instrument.State (Matrix P P ℂ))
    (hs : ∀ S ∈ checks, S * state.quantum = state.quantum ∧ state.quantum * S = state.quantum) :
    sourceLeaf logical ctx (.prepMagic species destination) (liftState (observations ports) state) =
      (sourcePreparation services ctx species destination (PreparationMatch.lift ports state)).map
        (List.map (observeMemory observations)) := by
  obtain ⟨carrier, hc, ⟨diagram⟩⟩ := h
  have he := diagram.correct state.quantum (projector_support checks hermitian state.quantum hs)
  simp only [Kraus.run_compose, carrierKraus_run, Carrier.channel_correct] at he
  simp only [sourceLeaf, hc, sourcePreparation, PreparationMatch.lift, Except.map,
    List.map_cons, List.map_nil, observeMemory, liftState, Carrier.channel_correct]
  congr 3
  exact he.symm

theorem atom_natural (checks : List (Matrix P P ℂ))
    (hermitian : ∀ S ∈ checks, S.conjTranspose = S)
    (logical : LogicalModel L) (physical : OperatorModel P)
    (code : CodeBlock) (decls : List (String × String × Nat)) (services : DeliveryModel P)
    (observations : Ports → Kraus P L) {before after : Cursor}
    {source : SourceExecution.Action} {target : TargetExecution.Action}
    (matched : PreparationMatch.Atom code decls before source target after)
    (h : AtomCompatible checks logical physical code services observations before.ports source)
    (state : Instrument.State (Matrix P P ℂ))
    (hs : ∀ S ∈ checks, S * state.quantum = state.quantum ∧ state.quantum * S = state.quantum) :
    SourceExecution.run (sourceLeaf logical) source (liftState (observations before.ports) state) =
      (SourceExecution.run (PreparationMatch.sourceLeaf physical code services) source
        (PreparationMatch.lift before.ports state)).map
        (List.map (observeMemory observations)) := by
  cases matched with
  | ordinary atom =>
      apply ordinaryAtom_natural logical physical code decls services observations before.ports atom
      cases atom <;> exact h
  | preparation hk =>
      exact preparation_natural checks hermitian logical services observations before.ports _ _ _ h
        state hs

inductive Compatible (checks : List (Matrix P P ℂ))
    (logical : LogicalModel L) (physical : OperatorModel P)
    (code : CodeBlock) (decls : List (String × String × Nat)) (services : DeliveryModel P)
    (observations : Ports → Kraus P L) :
    {before after : Cursor} → {source : SourceExecution.Action} →
    {target : List TargetExecution.Action} →
    PreparationMatch.Derivation code decls before source target after → Prop where
  | skip (cursor) : Compatible checks logical physical code decls services observations
    (.skip cursor)
  | leaf {before after source target}
    (atom : PreparationMatch.Atom code decls before source target after)
      (compatible : AtomCompatible checks logical physical code services observations before.ports
      source) : Compatible checks logical physical code decls services observations (.leaf atom)
  | seq {before middle after first second left right}
      {a : PreparationMatch.Derivation code decls before first left middle}
      {b : PreparationMatch.Derivation code decls middle second right after}
      (ca : Compatible checks logical physical code decls services observations a)
      (cb : Compatible checks logical physical code decls services observations b) :
      Compatible checks logical physical code decls services observations (.seq a b)

omit [DecidableEq L] in
theorem compatible_of_original (checks : List (Matrix P P ℂ))
    (logical : LogicalModel L) (physical : OperatorModel P) (code : CodeBlock)
    (decls : List (String × String × Nat)) (services : DeliveryModel P)
    (observations : Ports → Kraus P L)
    {before after source target}
    {matched : PreparationMatch.Derivation code decls before source target after}
    (h : PreparationObservedSimulation.Compatible logical physical code decls services observations
    matched) : Compatible checks logical physical code decls services observations matched := by
  induction h with
  | skip cursor => exact .skip cursor
  | leaf atom h =>
      apply Compatible.leaf atom
      cases atom with
      | ordinary matched => cases matched <;> exact h
      | preparation hk =>
          obtain ⟨carrier, hc, ⟨diagram⟩⟩ := h
          exact ⟨carrier, hc, ⟨KrausDiagram.of_equivalent diagram _⟩⟩
  | seq ca cb ha hb => exact .seq ha hb

theorem atom_correct (logical : LogicalModel L) (code : CodeBlock)
    (decls : List (String × String × Nat)) (width : Nat) (place : AddressedPauliMatrix.Placement)
    (inventory : List GroundFactor) (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) L) (initial : CReg → Nat → Bool)
    {before after : Cursor} {source : SourceExecution.Action} {target : TargetExecution.Action}
    (matched : PreparationMatch.Atom code decls before source target after)
    (hc : AtomCompatible (AddressedExecution.checks code width place inventory) logical
    (AddressedExecution.model width place) code services observations
      before.ports source)
    (hq : PreparationMatch.quantumCheck code width place inventory target = true)
    (hlaws : PreparationMatch.DeliveryLaws code width place inventory services target) :
    PreparationObservedSimulation.Simulates logical code width place inventory services observations
    initial before after source [target] := by
  intro state hs
  have physical := matched.correct code decls width place inventory services initial hq hlaws
    state hs
  have natural := atom_natural (AddressedExecution.checks code width place inventory)
    (checks_hermitian code width place inventory) logical (AddressedExecution.model width place)
    code decls services
    observations matched hc (ExecutionSimulation.observe before.records initial state) hs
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
    (hc : Compatible (AddressedExecution.checks code width place inventory) logical
    (AddressedExecution.model width place) code decls services observations matched)
    (hq : ∀ action ∈ target, PreparationMatch.quantumCheck code width place inventory action = true)
    (hlaws : ∀ action ∈ target, PreparationMatch.DeliveryLaws code width place inventory services
    action) :
    PreparationObservedSimulation.Simulates logical code width place inventory services observations
    initial before after source target := by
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
    (hc : Compatible (AddressedExecution.checks code width place inventory) logical (AddressedExecution.model width place) code decls services observations matched)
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

#verify_clean checks_hermitian
#verify_clean projector_support
#verify_clean preparation_natural
#verify_clean atom_natural
#verify_clean compatible_of_original
#verify_clean atom_correct
#verify_clean derivation_correct
#verify_clean execution_correct

end FormalRV.Compile.PreparationProjectedExecution

