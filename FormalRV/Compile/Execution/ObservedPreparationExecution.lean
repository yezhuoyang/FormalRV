import FormalRV.Compile.Execution.Preparation.PreparationMatch
import FormalRV.Compile.Execution.Preparation.PreparationObservation
import FormalRV.Compile.Code.EncodingIsometry

/-!
# Observing active logical registers across physical allocation

This module observes active logical registers while physical allocation leaves old blocks behind. An
observation is a finite family of rectangular Kraus matrices (`Kraus`, `Kraus.run`,
`Kraus.compose`); partial trace and decoding are instances. Local obligations are equations between
Kraus operators (`Kraus.Equivalent`, `Kraus.sandwich`, `Kraus.conjugation`, `Kraus.measurement`),
not assumed channel equalities. The logical source algebra (`LogicalModel`, `sourceLeaf`) never
reads a physical port map or QEC action; `preparation_natural` and `ordinaryAtom_natural` transport
preparation and ordinary atoms.
-/

namespace FormalRV.Compile.ObservedPreparationExecution

open FormalRV.QParamPPM
open FormalRV.Compile.PreparationExecution
open FormalRV.Compile.TranslationValidation
open Matrix Complex
open scoped BigOperators

structure Kraus (P L : Type*) where
  count : Nat
  operator : Fin count → Matrix L P ℂ

variable {L P Q : Type*} [Fintype L] [Fintype P] [Fintype Q]

noncomputable def Kraus.run (a : Kraus P L) (ρ : Matrix P P ℂ) : Matrix L L ℂ :=
  ∑ i, a.operator i * ρ * (a.operator i).conjTranspose

noncomputable def Kraus.compose (a : Kraus P L) (b : Kraus Q P) : Kraus Q L :=
  ⟨a.count * b.count, fun i ↦
    a.operator (finProdFinEquiv.symm i).1 * b.operator (finProdFinEquiv.symm i).2⟩

omit [Fintype L] in
/-- Composition is proved at matrix level and includes every discarded outcome. -/
theorem Kraus.run_compose (a : Kraus P L) (b : Kraus Q P) (ρ : Matrix Q Q ℂ) :
    (a.compose b).run ρ = a.run (b.run ρ) := by
  have hsum : (a.compose b).run ρ =
      ∑ i : Fin a.count × Fin b.count,
        (a.operator i.1 * b.operator i.2) * ρ *
          (a.operator i.1 * b.operator i.2).conjTranspose := by
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ ↦ rfl)
  rw [hsum, Fintype.sum_prod_type]
  simp only [Kraus.run, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- This finite witness identifies Kraus operators up to a change of discarded-outcome index. -/
structure Kraus.Equivalent (a b : Kraus P L) where
  index : Fin a.count ≃ Fin b.count
  exact : ∀ i, a.operator i = b.operator (index i)

omit [Fintype L] in
theorem Kraus.Equivalent.correct {a b : Kraus P L} (h : a.Equivalent b)
    (ρ : Matrix P P ℂ) : a.run ρ = b.run ρ :=
  Fintype.sum_equiv h.index _ _ (fun i ↦ by rw [h.exact i])

/-- Both operator sides are retained, so this law does not assume an observable is Hermitian. -/
theorem Kraus.sandwich (a : Kraus P L) (A B : Matrix P P ℂ) (C D : Matrix L L ℂ)
    (left : ∀ i, a.operator i * A = C * a.operator i)
    (right : ∀ i, B * (a.operator i).conjTranspose = (a.operator i).conjTranspose * D)
    (ρ : Matrix P P ℂ) : a.run (A * ρ * B) = C * a.run ρ * D := by
  simp only [Kraus.run, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  calc
    a.operator i * (A * ρ * B) * (a.operator i).conjTranspose =
      (a.operator i * A) * ρ * (B * (a.operator i).conjTranspose) := by
        simp only [Matrix.mul_assoc]
    _ = (C * a.operator i) * ρ * ((a.operator i).conjTranspose * D) := by rw [left, right]
    _ = C * (a.operator i * ρ * (a.operator i).conjTranspose) * D := by
        simp only [Matrix.mul_assoc]

theorem Kraus.conjugation (a : Kraus P L) (A : Matrix P P ℂ) (C : Matrix L L ℂ)
    (left : ∀ i, a.operator i * A = C * a.operator i) (ρ : Matrix P P ℂ) :
    a.run (A * ρ * A.conjTranspose) = C * a.run ρ * C.conjTranspose := by
  apply a.sandwich A A.conjTranspose C C.conjTranspose left
  intro i
  simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose (left i)

variable [DecidableEq L] [DecidableEq P]

theorem Kraus.measurement (a : Kraus P L) (A : Matrix P P ℂ) (C : Matrix L L ℂ)
    (left : ∀ i, a.operator i * A = C * a.operator i)
    (right : ∀ i, A * (a.operator i).conjTranspose = (a.operator i).conjTranspose * C)
    (ρ : Matrix P P ℂ) (outcome : Bool) :
    a.run (FormalRV.PauliRotation.projHalf A outcome * ρ *
      FormalRV.PauliRotation.projHalf A outcome) =
    FormalRV.PauliRotation.projHalf C outcome * a.run ρ *
      FormalRV.PauliRotation.projHalf C outcome := by
  apply a.sandwich _ _ _ _
  · intro i
    exact (EncodingIsometry.projector_intertwines (a.operator i) C A (left i).symm outcome).symm
  · intro i
    exact EncodingIsometry.projector_intertwines (a.operator i).conjTranspose A C (right i) outcome

noncomputable def carrierKraus (carrier : Carrier P species) : Kraus P P :=
  ⟨carrier.physical, carrier.kraus⟩

omit [DecidableEq P] in
theorem carrierKraus_run (carrier : Carrier P species) (ρ : Matrix P P ℂ) :
    (carrierKraus carrier).run ρ = carrier.targetChannel ρ :=
  (carrier.target_eq_kraus ρ).symm

/-- A logical source carrier has no encoder: its subsystem is exactly the named resource's
one or three logical qubits. The virtual layout is independent of physical allocation. -/
structure LogicalCarrier (L : Type*) (species : MagicSpecies) where
  spectators : Nat
  partition : L ≃ Fin spectators × Fin (2 ^ arity species)

noncomputable def LogicalCarrier.carrier (c : LogicalCarrier L species) : Carrier L species :=
  ⟨c.spectators, 2 ^ arity species, c.partition, 1⟩

omit [Fintype L] [DecidableEq L] in
theorem LogicalCarrier.prepared (c : LogicalCarrier L species) :
    c.carrier.prepared = ket species := by
  simp only [LogicalCarrier.carrier, Carrier.prepared, Matrix.one_mulVec]

structure LogicalModel (L : Type*) where
  product : Instrument.Context → List PFactorS → Matrix L L ℂ
  preparation : (species : MagicSpecies) → Nat → Option (LogicalCarrier L species)

/-- Fixed logical source semantics. The preparation destination comes only from the source
context, and unavailable source carriers fail explicitly. Physical Ports never enter this API. -/
noncomputable def sourceLeaf (logical : LogicalModel L) : Instrument.LeafAlgebra (Matrix L L ℂ) :=
  fun ctx program state ↦ match program with
  | .meas qubit destination =>
      Instrument.sourceMeasurement (Instrument.sourcePlan
        (logical.product ctx (ExecutionMatch.ordinaryFactors qubit))) .c
        (ctx.index destination) state
  | .measP factors destination =>
      Instrument.sourceMeasurement (Instrument.sourcePlan (logical.product ctx factors))
        destination.reg (ctx.index destination.idx) state
  | .ppmRot negative factors exponent _ _ _ _ _ =>
      let U := FormalRV.PauliRotation.rotOf (RotationPrimitive.angle negative (ctx.index exponent))
        (logical.product ctx factors)
      .ok [{ state with quantum := U * state.quantum * U.conjTranspose }]
  | .frameP factors =>
      let F := logical.product ctx factors
      .ok [{ state with quantum := F * state.quantum * F.conjTranspose }]
  | .prepMagic species destination =>
      match logical.preparation species (ctx.index destination) with
      | none => .error .unsupportedLeaf
      | some carrier => .ok [{ state with quantum := carrier.carrier.targetChannel state.quantum }]
  | _ => .error .unsupportedLeaf

noncomputable def liftState (observation : Kraus P L) (state : Instrument.State (Matrix P P ℂ)) :
    Instrument.State (Matrix L L ℂ) := ⟨observation.run state.quantum, state.records⟩

noncomputable def observeState (observation : Kraus P L) (records : ExecutionSimulation.Records)
    (initial : CReg → Nat → Bool) (state : TargetExecution.State (Matrix P P ℂ)) :
    Instrument.State (Matrix L L ℂ) :=
  liftState observation (ExecutionSimulation.observe records initial state)

noncomputable def observeMemory (observations : Ports → Kraus P L)
    (state : Instrument.State (Memory P)) : Instrument.State (Matrix L L ℂ) :=
  ⟨(observations state.quantum.ports).run state.quantum.density, state.records⟩

/-- The source product is fixed by source syntax. A layout certificate relates it to the
physical product at the current port map, on both sides of every Kraus operator. -/
def ProductCompatible (logical : LogicalModel L) (physical : OperatorModel P)
    (code : FormalRV.QParamQEC.Syntax.CodeBlock) (ports : Ports) (observation : Kraus P L)
    (ctx : Instrument.Context) (program : QParamPPMAST) : Prop :=
  let source := match program with
    | .meas qubit _ => some (ExecutionMatch.ordinaryFactors qubit)
    | .measP factors _ | .frameP factors | .ppmRot _ factors _ _ _ _ _ _ => some factors
    | _ => none
  ∃ factors target, source = some factors ∧
    ExecutionMatch.groundSource code ports.addressing ctx factors = some target ∧
    (∀ i, observation.operator i * physical.product code target =
      logical.product ctx factors * observation.operator i) ∧
    (∀ i, physical.product code target * (observation.operator i).conjTranspose =
      (observation.operator i).conjTranspose * logical.product ctx factors)

omit [Fintype L] [DecidableEq L] [DecidableEq P] in
private theorem measured_lift (observation : Kraus P L) (state : Instrument.State (Matrix P P ℂ))
    (reg : CReg) (index : Nat) (outcome : Bool) (ρ : Matrix P P ℂ) :
    liftState observation (Instrument.measuredState state reg index outcome ρ) =
      Instrument.measuredState (liftState observation state) reg index outcome
      (observation.run ρ) := rfl

theorem ordinaryLeaf_natural (logical : LogicalModel L) (physical : OperatorModel P)
    (code : FormalRV.QParamQEC.Syntax.CodeBlock) (ports : Ports) (observation : Kraus P L)
    (ctx : Instrument.Context) (program : QParamPPMAST)
    (h : ProductCompatible logical physical code ports observation ctx program)
    (state : Instrument.State (Matrix P P ℂ)) :
    sourceLeaf logical ctx program (liftState observation state) =
      (ExecutionLaws.sourceLeaf physical code ports.addressing ctx program state).map
        (List.map (liftState observation)) := by
  cases program <;> try { obtain ⟨_, _, hf, _⟩ := h; contradiction }
  case meas qubit destination =>
    obtain ⟨factors, target, hf, hg, hl, hr⟩ := h
    cases Option.some.inj hf
    simp only [sourceLeaf, ExecutionLaws.sourceLeaf, hg, Instrument.sourceMeasurement,
      Instrument.sourcePlan, Except.map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro outcome _
    simp only [Function.comp_apply, measured_lift]
    congr 1
    exact (observation.measurement _ _ hl hr state.quantum outcome).symm
  case measP factors destination =>
    obtain ⟨factors', target, hf, hg, hl, hr⟩ := h
    cases Option.some.inj hf
    simp only [sourceLeaf, ExecutionLaws.sourceLeaf, hg, Instrument.sourceMeasurement,
      Instrument.sourcePlan, Except.map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro outcome _
    simp only [Function.comp_apply, measured_lift]
    congr 1
    exact (observation.measurement _ _ hl hr state.quantum outcome).symm
  case frameP factors =>
    obtain ⟨factors', target, hf, hg, hl, hr⟩ := h
    cases Option.some.inj hf
    simp only [sourceLeaf, ExecutionLaws.sourceLeaf, hg, Except.map, List.map_cons, List.map_nil,
      liftState]
    congr 3
    exact (observation.conjugation _ _ hl state.quantum).symm

  case ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi =>
    obtain ⟨factors', target, hf, hg, hl, hr⟩ := h
    cases Option.some.inj hf
    have hu (i) := (RotationPrimitive.intertwines (observation.operator i) _ _ (hl i).symm
      (RotationPrimitive.angle negative (ctx.index exponent))).symm
    simp only [sourceLeaf, ExecutionLaws.sourceLeaf, hg, Except.map, List.map_cons, List.map_nil,
      liftState]
    congr 3
    exact (observation.conjugation _ _ hu state.quantum).symm

/-- Preparation compares finite composed Kraus families. Their index bijection explicitly
accounts for discarded old registers; there is no assumed channel-equality field. -/
def PreparationCompatible (logical : LogicalModel L) (services : DeliveryModel P)
    (observations : Ports → Kraus P L) (ports : Ports) (ctx : Instrument.Context)
    (species : MagicSpecies) (destination : FormalRV.Shor.Program.GateLang.GExpr) : Prop :=
  ∃ carrier : LogicalCarrier L species,
    logical.preparation species (ctx.index destination) = some carrier ∧
    Nonempty (((observations (ports.bind species (ctx.index destination))).compose
      (carrierKraus (services species ports.family (ports.band species)))).Equivalent
      ((carrierKraus carrier.carrier).compose (observations ports)))

def AtomCompatible (logical : LogicalModel L) (physical : OperatorModel P)
    (code : FormalRV.QParamQEC.Syntax.CodeBlock) (services : DeliveryModel P)
    (observations : Ports → Kraus P L) (ports : Ports) : SourceExecution.Action → Prop
  | .leaf ctx (.prepMagic species destination) =>
      PreparationCompatible logical services observations ports ctx species destination
  | .leaf ctx program => ProductCompatible logical physical code ports (observations ports)
    ctx program
  | .guard _ _ (.leaf ctx (.frameP factors)) =>
      ProductCompatible logical physical code ports (observations ports) ctx (.frameP factors)
  | _ => False

omit [DecidableEq P] in
theorem preparation_natural (logical : LogicalModel L) (services : DeliveryModel P)
    (observations : Ports → Kraus P L) (ports : Ports) (ctx : Instrument.Context)
    (species : MagicSpecies) (destination : FormalRV.Shor.Program.GateLang.GExpr)
    (h : PreparationCompatible logical services observations ports ctx species destination)
    (state : Instrument.State (Matrix P P ℂ)) :
    sourceLeaf logical ctx (.prepMagic species destination) (liftState (observations ports) state) =
      (sourcePreparation services ctx species destination (PreparationMatch.lift ports state)).map
        (List.map (observeMemory observations)) := by
  obtain ⟨carrier, hc, ⟨hi⟩⟩ := h
  have he := hi.correct state.quantum
  simp only [Kraus.run_compose, carrierKraus_run, Carrier.channel_correct] at he
  simp only [sourceLeaf, hc, sourcePreparation, PreparationMatch.lift, Except.map,
    List.map_cons, List.map_nil, observeMemory, liftState, Carrier.channel_correct]
  congr 3
  exact he.symm

set_option backward.isDefEq.respectTransparency false in
theorem ordinaryAtom_natural (logical : LogicalModel L) (physical : OperatorModel P)
    (code : FormalRV.QParamQEC.Syntax.CodeBlock) (decls : List (String × String × Nat))
    (services : DeliveryModel P) (observations : Ports → Kraus P L) (ports : Ports)
    {before after : ExecutionSimulation.Records} {source : SourceExecution.Action}
    {target : TargetExecution.Action}
    (matched : ExecutionMatch.Atom code decls ports.addressing before source target after)
    (h : AtomCompatible logical physical code services observations ports source)
    (state : Instrument.State (Matrix P P ℂ)) :
    SourceExecution.run (sourceLeaf logical) source (liftState (observations ports) state) =
      (SourceExecution.run (PreparationMatch.sourceLeaf physical code services) source
        (PreparationMatch.lift ports state)).map (List.map (observeMemory observations)) := by
  cases matched with
  | @meas ctx qubit destination environment protocol hp hf hr =>
      simpa only [SourceExecution.run, PreparationMatch.sourceLeaf, PreparationMatch.lower,
        PreparationMatch.lift, Except.map, List.map_map, Function.comp_def, observeMemory,
        liftState, ExecutionLaws.sourceLeaf, hf] using!
          ordinaryLeaf_natural logical physical code ports (observations ports) ctx (.meas qubit destination) h state
  | @measP ctx factors destination environment protocol hp hf hr =>
      simpa only [SourceExecution.run, PreparationMatch.sourceLeaf, PreparationMatch.lower,
        PreparationMatch.lift, Except.map, List.map_map, Function.comp_def, observeMemory,
        liftState, ExecutionLaws.sourceLeaf, hf] using!
          ordinaryLeaf_natural logical physical code ports (observations ports) ctx (.measP factors destination) h state
  | @rotation ctx negative factors exponent magic ancLo ancHi bitLo bitHi request hf hm =>
      simpa only [SourceExecution.run, PreparationMatch.sourceLeaf, PreparationMatch.lower,
        PreparationMatch.lift, Except.map, List.map_map, Function.comp_def, observeMemory,
        liftState, ExecutionLaws.sourceLeaf, hf] using!
          ordinaryLeaf_natural logical physical code ports (observations ports) ctx
            (.ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi) h state
  | @frame ctx factors target hf =>
      simpa only [SourceExecution.run, PreparationMatch.sourceLeaf, PreparationMatch.lower,
        PreparationMatch.lift, Except.map, List.map_map, Function.comp_def, observeMemory,
        liftState, ExecutionLaws.sourceLeaf, hf] using!
          ordinaryLeaf_natural logical physical code ports (observations ports) ctx (.frameP factors) h state
  | @conditional guardContext site frameContext factors pair target hs hf =>
      simp only [SourceExecution.run, liftState, PreparationMatch.lift]
      split
      · simpa only [PreparationMatch.sourceLeaf, PreparationMatch.lower,
          PreparationMatch.lift, Except.map, List.map_map, Function.comp_def, observeMemory,
          liftState, ExecutionLaws.sourceLeaf, hf] using!
            ordinaryLeaf_natural logical physical code ports (observations ports) frameContext (.frameP factors) h state
      · rfl

#verify_clean ordinaryLeaf_natural
#verify_clean preparation_natural
#verify_clean ordinaryAtom_natural

#verify_clean Kraus.run_compose
#verify_clean Kraus.Equivalent.correct
#verify_clean Kraus.sandwich
#verify_clean Kraus.conjugation
#verify_clean Kraus.measurement
#verify_clean carrierKraus_run
#verify_clean LogicalCarrier.prepared

end FormalRV.Compile.ObservedPreparationExecution
