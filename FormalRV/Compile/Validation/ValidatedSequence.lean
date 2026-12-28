import FormalRV.Compile.Validation.ValidatedAdaptive

/-!
# Composition of checked adaptive units into sequences

This module composes finite sequences of actual checked adaptive units. A certificate supplies only
`Segment` boundaries. The checker `check` (sound by `check_sound`) compares both flattened
instruction streams with the original programs, validates every complete unit, and checks disjoint
physical, syndrome, and record bands across the entire sequence (`Fresh`). Dropped, duplicated, or
unaccounted instructions cannot pass. `checked_sequence_correct`, `checked_sequence_records` and
`checked_sequence_correct_of_codespace` state the result.

## Semantics and scope

Source execution (`runSource`) interprets only source segments. Target execution (`runTarget`)
interprets target segments, using source destinations solely to observe the outcome-record renaming.
Both retain complete classical stores, so later writes really overwrite earlier source records. The
theorem is branchwise for every outcome trace; matrices remain unnormalized and may include
spectators. An invariant theorem (`ready_of_codespace`, from `OperatorLaws`) derives validity on all
reachable intermediate states from initial code-space membership and static operator laws. Arbitrary
control flow and text parsing remain outside this sequence theorem.
-/

namespace FormalRV.Compile.ValidatedSequence

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM (QParamPPMAST)
open FormalRV.QParamPPM.Instrument (State)
open FormalRV.QParamPPM.Instrument (CodeSpace measuredState)
open FormalRV.Compile.TranslationValidation
open FormalRV.Compile.ValidatedAdaptive (sourceSpine)

abbrev Adaptive := ValidatedAdaptive.TargetUnit

/-- Each side is a slice of its actual exported instruction stream. -/
structure Segment where
  source : QParamPPMAST
  target : Prog
  deriving DecidableEq, Repr

def sourceInstructions (segments : List Segment) : List QParamPPMAST :=
  segments.flatMap fun part => sourceSpine part.source

def targetInstructions (segments : List Segment) : List Prog :=
  segments.flatMap fun part => part.target.spine

def physicalBands (e : Environment) (part : Segment) : List (Nat × Nat) :=
  match ValidatedAdaptive.readTarget part.target with
  | none => []
  | some tgt => [tgt.protocol.allocatedData.at e, tgt.protocol.allocatedChecks.at e] ++
      tgt.protocol.extraction.eanc.toList.map (fun band => band.at e)

def recordBands (e : Environment) (part : Segment) : List (Nat × Nat) :=
  match ValidatedAdaptive.readTarget part.target with
  | none => []
  | some tgt => [tgt.protocol.merged.mout.at e]

def syndromeBands (e : Environment) (part : Segment) : List (Nat × Nat) :=
  match ValidatedAdaptive.readTarget part.target with
  | none => []
  | some tgt => [tgt.protocol.extraction.edst.at e]

/-- Check all address spaces independently; physical addresses never alias classical bits. -/
def Fresh (e : Environment) (segments : List Segment) : Prop :=
  (segments.flatMap (physicalBands e)).Pairwise disjoint ∧
  (segments.flatMap (recordBands e)).Pairwise disjoint ∧
  (segments.flatMap (syndromeBands e)).Pairwise disjoint

instance (e : Environment) (segments : List Segment) : Decidable (Fresh e segments) := by
  unfold Fresh
  infer_instance

def checkSegments (code : CodeBlock) (decls : List (String × String × Nat))
    (e : Environment) (segments : List Segment) : Bool :=
  segments.all fun part =>
    ValidatedAdaptive.checkAdaptive code decls e part.source part.target

/-- Parentheses and explicit no-ops may differ; every executable instruction must match. -/
def check (code : CodeBlock) (decls : List (String × String × Nat)) (e : Environment)
    (source : QParamPPMAST) (target : Prog) (segments : List Segment) : Bool :=
  decide (sourceSpine source = sourceInstructions segments) &&
  decide (target.spine = targetInstructions segments) &&
  checkSegments code decls e segments && decide (Fresh e segments)

theorem check_sound (code : CodeBlock) (decls : List (String × String × Nat))
    (e : Environment) (source : QParamPPMAST) (target : Prog) (segments : List Segment)
    (h : check code decls e source target segments = true) :
    sourceSpine source = sourceInstructions segments ∧
      target.spine = targetInstructions segments ∧
      checkSegments code decls e segments = true ∧ Fresh e segments := by
  simpa only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

theorem checkSegments_cons (code : CodeBlock) (decls : List (String × String × Nat))
    (e : Environment) (part : Segment) (rest : List Segment) :
    checkSegments code decls e (part :: rest) = true ↔
      ValidatedAdaptive.checkAdaptive code decls e part.source part.target = true ∧
      checkSegments code decls e rest = true := by
  simp [checkSegments]

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A source-only interpreter for the supplied source slices and a complete outcome trace. -/
noncomputable def runSource (model : OperatorModel d) (code : CodeBlock) (e : Environment) :
    List QParamPPMAST → State (Matrix d d ℂ) → List Bool → Option (State (Matrix d d ℂ))
  | [], s, [] => some s
  | part :: rest, s, b :: bs => do
      let next ← ValidatedAdaptive.denoteSource model code e part s b
      runSource model code e rest next bs
  | _, _, _ => none

/-- Source slices provide only the observation names of the raw target outcome records. -/
noncomputable def runTarget (model : OperatorModel d) (code : CodeBlock) (e : Environment) :
    List Segment → State (Matrix d d ℂ) → List Bool → Option (State (Matrix d d ℂ))
  | [], s, [] => some s
  | part :: rest, s, b :: bs => do
      let next ← ValidatedAdaptive.denoteTarget model code e part.source part.target s b
      runTarget model code e rest next bs
  | _, _, _ => none

/-- Local quantum validity at every reachable input. No source/target equality is a premise. -/
noncomputable def Ready (model : OperatorModel d) (code : CodeBlock) (e : Environment) :
    List Segment → State (Matrix d d ℂ) → Prop
  | [], _ => True
  | part :: rest, s =>
      (∀ tgt, ValidatedAdaptive.readTarget part.target = some tgt →
        (tgt.protocol.plan model code e).ValidFor s.quantum) ∧
      ∀ b next, ValidatedAdaptive.denoteTarget model code e part.source part.target s b =
        some next → Ready model code e rest next

/-- Sequential composition preserves every branch and the entire source-named record store. -/
theorem run_checked (model : OperatorModel d) (code : CodeBlock)
    (decls : List (String × String × Nat)) (e : Environment) (segments : List Segment)
    (s : State (Matrix d d ℂ)) (outcomes : List Bool)
    (hcheck : checkSegments code decls e segments = true)
    (hready : Ready model code e segments s) :
    runTarget model code e segments s outcomes =
      runSource model code e (segments.map Segment.source) s outcomes := by
  induction segments generalizing s outcomes with
  | nil => cases outcomes <;> rfl
  | cons part rest ih =>
      obtain ⟨hc, hr⟩ := (checkSegments_cons code decls e part rest).mp hcheck
      cases outcomes with
      | nil => rfl
      | cons b bs =>
          have heq := ValidatedAdaptive.checked_adaptive_correct model code decls e
            part.source part.target s b hc hready.1
          simp only [runTarget, List.map_cons, runSource]
          rw [← heq]
          cases hn : ValidatedAdaptive.denoteTarget model code e part.source part.target s b with
          | none => rfl
          | some next => exact ih next bs hr (hready.2 b next hn)

omit [DecidableEq d] in
/-- A frame centralizing the code checks preserves their +1 space on both sides. -/
theorem frame_preserves_codespace (checks : List (Matrix d d ℂ)) (F : Matrix d d ℂ)
    (s : State (Matrix d d ℂ)) (b : Bool) (hs : CodeSpace checks s)
    (hframe : ∀ S ∈ checks, S.conjTranspose = S ∧ S * F = F * S) :
    CodeSpace checks { s with quantum := ValidatedAdaptive.frameIf F b s.quantum } := by
  cases b with
  | false => exact hs
  | true =>
      intro S hS
      obtain ⟨hherm, hcomm⟩ := hframe S hS
      obtain ⟨hleft, hright⟩ := hs S hS
      have hadj : F.conjTranspose * S = S * F.conjTranspose := by
        simpa only [Matrix.conjTranspose_mul, hherm] using
          congrArg Matrix.conjTranspose hcomm
      change S * (F * s.quantum * F.conjTranspose) = F * s.quantum * F.conjTranspose ∧
        F * s.quantum * F.conjTranspose * S = F * s.quantum * F.conjTranspose
      constructor
      · calc
          S * (F * s.quantum * F.conjTranspose) = (S * F) * s.quantum * F.conjTranspose :=
            by simp only [Matrix.mul_assoc]
          _ = (F * S) * s.quantum * F.conjTranspose := by rw [hcomm]
          _ = F * (S * s.quantum) * F.conjTranspose := by simp only [Matrix.mul_assoc]
          _ = F * s.quantum * F.conjTranspose := by rw [hleft]
      · calc
          F * s.quantum * F.conjTranspose * S = F * s.quantum * (F.conjTranspose * S) :=
            by simp only [Matrix.mul_assoc]
          _ = F * s.quantum * (S * F.conjTranspose) := by rw [hadj]
          _ = F * (s.quantum * S) * F.conjTranspose := by simp only [Matrix.mul_assoc]
          _ = F * s.quantum * F.conjTranspose := by rw [hright]

/-- Static matrix laws for the actual target observables and frames. A single global check set
contains every parent extracted by any segment. No intermediate-state assertion occurs here. -/
noncomputable def OperatorLaws (model : OperatorModel d) (code : CodeBlock) (e : Environment)
    (checks : List (Matrix d d ℂ)) (part : Segment) : Prop :=
  ∀ tgt, ValidatedAdaptive.readTarget part.target = some tgt →
    let plan := tgt.protocol.plan model code e
    let frame := model.product code (groundTarget e tgt.frame)
    plan.observable.conjTranspose = plan.observable ∧ plan.observable * plan.observable = 1 ∧
      (∀ S ∈ plan.parents, S ∈ checks) ∧
      ∀ S ∈ checks, S.conjTranspose = S ∧ S * plan.observable = plan.observable * S ∧
        S * frame = frame * S

theorem OperatorLaws.valid (model : OperatorModel d) (code : CodeBlock) (e : Environment)
    (checks : List (Matrix d d ℂ)) (part : Segment) (s : State (Matrix d d ℂ))
    (hlaws : OperatorLaws model code e checks part) (hs : CodeSpace checks s)
    (tgt : Adaptive) (ht : ValidatedAdaptive.readTarget part.target = some tgt) :
    (tgt.protocol.plan model code e).ValidFor s.quantum := by
  obtain ⟨hherm, hinv, hparents, hcomm⟩ := hlaws tgt ht
  refine ⟨hherm, hinv, ?_⟩
  intro S hS
  have hmem := hparents S hS
  exact ⟨(hcomm S hmem).1, (hs S hmem).1, (hs S hmem).2, (hcomm S hmem).2.1⟩

/-- Recognized target instructions have a compact projected-state output once their local
operator and code-state laws hold. Keeping this equality separate prevents a codespace proof
from repeatedly reducing the complete surgery interpreter. -/
theorem target_output (model : OperatorModel d) (code : CodeBlock) (e : Environment)
    (source : QParamPPMAST) (target : Prog) (s : State (Matrix d d ℂ)) (b : Bool)
    (src : ValidatedAdaptive.SourceUnit) (tgt : Adaptive)
    (hsrc : ValidatedAdaptive.readSource source = some src)
    (htgt : ValidatedAdaptive.readTarget target = some tgt)
    (hselector : tgt.protocol.checkSelector e tgt.selector = true)
    (hv : (tgt.protocol.plan model code e).ValidFor s.quantum) :
    ValidatedAdaptive.denoteTarget model code e source target s b =
      some (measuredState s src.destination.reg
        (ValidatedAdaptive.recordIndex e src.destination) b
        (ValidatedAdaptive.frameIf (model.product code (groundTarget e tgt.frame)) b
          (FormalRV.PauliRotation.projHalf (tgt.protocol.plan model code e).observable b *
            s.quantum *
            FormalRV.PauliRotation.projHalf (tgt.protocol.plan model code e).observable b))) := by
  simp only [ValidatedAdaptive.denoteTarget, hsrc, htgt, ValidatedAdaptive.selectedOutcome,
    hselector, ite_true]
  rw [FormalRV.QEC.Semantics.CanonicalSurgery.runRepeatedThenParentRounds_eq_source
    _ _ _ _ s.quantum hv.1 hv.2.1 b hv.2.2]

/-- A centralizing measurement followed by a centralizing conditional frame preserves the
global code space. Outcome recording changes no quantum-state obligation. -/
theorem measured_frame_preserves (checks : List (Matrix d d ℂ)) (P F : Matrix d d ℂ)
    (s : State (Matrix d d ℂ)) (reg : FormalRV.QParamPPM.CReg) (i : Nat) (b : Bool)
    (hs : CodeSpace checks s) (hmeasure : ∀ S ∈ checks, S * P = P * S)
    (hframe : ∀ S ∈ checks, S.conjTranspose = S ∧ S * F = F * S) :
    CodeSpace checks (measuredState s reg i b
      (ValidatedAdaptive.frameIf F b
        (FormalRV.PauliRotation.projHalf P b * s.quantum * FormalRV.PauliRotation.projHalf P
        b))) := by
  have hm := FormalRV.QParamPPM.Instrument.measuredState_preserves_codespace
    checks P s reg i b hs hmeasure
  cases b with
  | false => exact hm
  | true =>
      intro S hS
      obtain ⟨hherm, hcomm⟩ := hframe S hS
      obtain ⟨hleft, hright⟩ := hm S hS
      let ρ := FormalRV.PauliRotation.projHalf P true * s.quantum *
        FormalRV.PauliRotation.projHalf P true
      change S * ρ = ρ at hleft
      change ρ * S = ρ at hright
      change S * (F * ρ * F.conjTranspose) = F * ρ * F.conjTranspose ∧
        F * ρ * F.conjTranspose * S = F * ρ * F.conjTranspose
      have hadj : F.conjTranspose * S = S * F.conjTranspose := by
        simpa only [Matrix.conjTranspose_mul, hherm] using
          congrArg Matrix.conjTranspose hcomm
      constructor
      · calc
          S * (F * ρ * F.conjTranspose) = (S * F) * ρ * F.conjTranspose :=
            by simp only [Matrix.mul_assoc]
          _ = (F * S) * ρ * F.conjTranspose := by rw [hcomm]
          _ = F * (S * ρ) * F.conjTranspose := by simp only [Matrix.mul_assoc]
          _ = F * ρ * F.conjTranspose := by rw [hleft]
      · calc
          F * ρ * F.conjTranspose * S = F * ρ * (F.conjTranspose * S) :=
            by simp only [Matrix.mul_assoc]
          _ = F * ρ * (S * F.conjTranspose) := by rw [hadj]
          _ = F * (ρ * S) * F.conjTranspose := by simp only [Matrix.mul_assoc]
          _ = F * ρ * F.conjTranspose := by rw [hright]

theorem checked_segment_preserves (model : OperatorModel d) (code : CodeBlock)
    (decls : List (String × String × Nat)) (e : Environment)
    (checks : List (Matrix d d ℂ)) (part : Segment) (s next : State (Matrix d d ℂ)) (b : Bool)
    (hcheck : ValidatedAdaptive.checkAdaptive code decls e part.source part.target = true)
    (hlaws : OperatorLaws model code e checks part) (hs : CodeSpace checks s)
    (hout : ValidatedAdaptive.denoteTarget model code e part.source part.target s b = some next) :
    CodeSpace checks next := by
  obtain ⟨src, tgt, hsrc, htgt, _, _, _, hselector, _⟩ :=
    ValidatedAdaptive.checkAdaptive_sound code decls e part.source part.target hcheck
  have hv := OperatorLaws.valid model code e checks part s hlaws hs tgt htgt
  have houtput := target_output model code e part.source part.target s b src tgt
    hsrc htgt hselector hv
  have hnext := Option.some.inj (hout.symm.trans houtput)
  rw [hnext]
  exact measured_frame_preserves checks (tgt.protocol.plan model code e).observable
    (model.product code (groundTarget e tgt.frame)) s src.destination.reg
    (ValidatedAdaptive.recordIndex e src.destination) b hs
    (fun S hS => ((hlaws tgt htgt).2.2.2 S hS).2.1)
    (fun S hS => ⟨((hlaws tgt htgt).2.2.2 S hS).1,
      ((hlaws tgt htgt).2.2.2 S hS).2.2⟩)

/-- Initial code-space membership and static operator laws suffice for every later input.
This discharges the intermediate-state obligations rather than assuming them for each step. -/
theorem ready_of_codespace (model : OperatorModel d) (code : CodeBlock)
    (decls : List (String × String × Nat)) (e : Environment)
    (checks : List (Matrix d d ℂ)) (segments : List Segment) (s : State (Matrix d d ℂ))
    (hcheck : checkSegments code decls e segments = true)
    (hlaws : ∀ part ∈ segments, OperatorLaws model code e checks part)
    (hs : CodeSpace checks s) : Ready model code e segments s := by
  induction segments generalizing s with
  | nil => trivial
  | cons part rest ih =>
      obtain ⟨hc, hr⟩ := (checkSegments_cons code decls e part rest).mp hcheck
      have hp := hlaws part (by simp)
      refine ⟨OperatorLaws.valid model code e checks part s hp hs, ?_⟩
      intro b next hn
      exact ih next hr (fun p h => hlaws p (by simp [h]))
        (checked_segment_preserves model code decls e checks part s next b hc hp hs hn)

/-- Interpretation refuses a supplied source segmentation that omits or changes instructions. -/
noncomputable def denoteSource (model : OperatorModel d) (code : CodeBlock) (e : Environment)
    (source : QParamPPMAST) (sources : List QParamPPMAST)
    (s : State (Matrix d d ℂ)) (outcomes : List Bool) : Option (State (Matrix d d ℂ)) :=
  if sourceSpine source = sources.flatMap sourceSpine then
    runSource model code e sources s outcomes else none

/-- Interpretation also checks the target's exact instruction coverage. -/
noncomputable def denoteTarget (model : OperatorModel d) (code : CodeBlock) (e : Environment)
    (target : Prog) (segments : List Segment) (s : State (Matrix d d ℂ)) (outcomes : List Bool) :
    Option (State (Matrix d d ℂ)) :=
  if target.spine = targetInstructions segments then
    runTarget model code e segments s outcomes else none

/-- An accepted segmentation of the actual programs gives equality for every complete trace.
Freshness and exact instruction coverage are checked, not assumed by a caller. -/
theorem checked_sequence_correct (model : OperatorModel d) (code : CodeBlock)
    (decls : List (String × String × Nat)) (e : Environment)
    (source : QParamPPMAST) (target : Prog) (segments : List Segment)
    (s : State (Matrix d d ℂ)) (outcomes : List Bool)
    (hcheck : check code decls e source target segments = true)
    (hready : Ready model code e segments s) :
    denoteTarget model code e target segments s outcomes =
      denoteSource model code e source (segments.map Segment.source) s outcomes := by
  obtain ⟨hs, ht, hc, _⟩ := check_sound code decls e source target segments hcheck
  have hs' : sourceSpine source = (segments.map Segment.source).flatMap sourceSpine := by
    simpa [sourceInstructions, List.flatMap_map] using hs
  simp only [denoteTarget, denoteSource, hs', ht, ite_true]
  exact run_checked model code decls e segments s outcomes hc hready

/-- The equality includes each individual public classical bit, including overwritten slots. -/
theorem checked_sequence_records (model : OperatorModel d) (code : CodeBlock)
    (decls : List (String × String × Nat)) (e : Environment)
    (source : QParamPPMAST) (target : Prog) (segments : List Segment)
    (s out : State (Matrix d d ℂ)) (outcomes : List Bool)
    (hcheck : check code decls e source target segments = true)
    (hready : Ready model code e segments s)
    (hout : denoteTarget model code e target segments s outcomes = some out) :
    denoteSource model code e source (segments.map Segment.source) s outcomes = some out := by
  rw [← checked_sequence_correct model code decls e source target segments s outcomes hcheck hready]
  exact hout

/-- Whole accepted adaptive sequences need only an initial code state and static laws for their
actual interpreted observables. All intermediate code-state obligations are proved above. -/
theorem checked_sequence_correct_of_codespace (model : OperatorModel d) (code : CodeBlock)
    (decls : List (String × String × Nat)) (e : Environment)
    (source : QParamPPMAST) (target : Prog) (segments : List Segment)
    (checks : List (Matrix d d ℂ)) (s : State (Matrix d d ℂ)) (outcomes : List Bool)
    (hcheck : check code decls e source target segments = true)
    (hlaws : ∀ part ∈ segments, OperatorLaws model code e checks part)
    (hs : CodeSpace checks s) :
    denoteTarget model code e target segments s outcomes =
      denoteSource model code e source (segments.map Segment.source) s outcomes := by
  exact checked_sequence_correct model code decls e source target segments s outcomes hcheck
    (ready_of_codespace model code decls e checks segments s
      (check_sound code decls e source target segments hcheck).2.2.1 hlaws hs)

#verify_clean check_sound
#verify_clean checkSegments_cons
#verify_clean run_checked
#verify_clean frame_preserves_codespace
#verify_clean OperatorLaws.valid
#verify_clean target_output
#verify_clean measured_frame_preserves
#verify_clean checked_segment_preserves
#verify_clean ready_of_codespace
#verify_clean checked_sequence_correct
#verify_clean checked_sequence_records
#verify_clean checked_sequence_correct_of_codespace

end FormalRV.Compile.ValidatedSequence
