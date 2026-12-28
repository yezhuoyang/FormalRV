import FormalRV.Compile.Validation.ValidatedSurgery

/-!
# Translation validation of a complete adaptive unit

This module gives translation validation and branch semantics for a complete adaptive unit: one
source measurement followed by a frame conditioned on its outcome (`SourceUnit`, `readSource`),
compiled into the eight canonical surgery instructions followed by an actual conditional frame
instruction (`TargetUnit`, `readTarget`). Only sequencing parentheses and explicit no-ops are
flattened, and extra instructions are refused. `checkAdaptive` (sound by `checkAdaptive_sound`)
accepts a unit, and `checked_adaptive_correct` and `checked_adaptive_record` show that an accepted
unit preserves every public outcome branch (`denoteSource`, `denoteTarget`), its source record, and
entangled spectators.

## Record observation and frames

The target's final syndrome pair is observed as the named source `c` or `m` record (`sameRecord`,
`selectedOutcome`). This is an explicit record-renaming observation, not an assertion that the raw
QEC record address equals the source address. Source and target frame operators are independently
interpreted from their actual factor lists. Frames act by `F ρ Fᴴ` (`frameIf`); no whole-program
equality is assumed.
-/

namespace FormalRV.Compile.ValidatedAdaptive

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM (QParamPPMAST PFactorS)
open FormalRV.QParamPPM.Instrument
open FormalRV.Compile.TranslationValidation
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.PauliRotation (projHalf)

def sourceSpine : QParamPPMAST → List QParamPPMAST
  | .nop => []
  | .app a b => sourceSpine a ++ sourceSpine b
  | p => [p]

structure SourceUnit where
  measurement : List PFactorS
  destination : FormalRV.QParamPPM.CSite
  guard : FormalRV.QParamPPM.CSite
  frame : List PFactorS
  deriving DecidableEq, Repr

def readSource (program : QParamPPMAST) : Option SourceUnit :=
  match sourceSpine program with
  | [.measP ps dst, .cond guard (.frameP fs)] => some ⟨ps, dst, guard, fs⟩
  | [.meas q c, .cond guard (.frameP fs)] => some ⟨[⟨q, .z, .q⟩], ⟨c, .c⟩, guard, fs⟩
  | _ => none

structure TargetUnit where
  protocol : Protocol
  selector : CSel
  frame : LTarget
  deriving DecidableEq, Repr

def readTarget (program : Prog) : Option TargetUnit :=
  match readPrefix program.spine with
  | some (p, [.stmt (.condFrame [selector] frame)]) => some ⟨p, selector, frame⟩
  | _ => none

def recordIndex (e : Environment) (s : FormalRV.QParamPPM.CSite) : Nat :=
  s.idx.eval e.vars e.arrays

def sameRecord (e : Environment) (src : SourceUnit) : Prop :=
  src.guard.reg = src.destination.reg ∧ recordIndex e src.guard = recordIndex e src.destination

instance (e : Environment) (src : SourceUnit) : Decidable (sameRecord e src) := by
  unfold sameRecord
  infer_instance

def checkAdaptive (code : CodeBlock) (decls : List (String × String × Nat))
    (e : Environment) (source : QParamPPMAST) (target : Prog) : Bool :=
  match readSource source, readTarget target with
  | some src, some tgt =>
      tgt.protocol.check code decls e && tgt.protocol.matchesSource code e src.measurement &&
      decide (sameRecord e src) && tgt.protocol.checkSelector e tgt.selector &&
      decide (sourceTarget code e src.frame = some (groundTarget e tgt.frame))
  | _, _ => false

theorem checkAdaptive_sound (code : CodeBlock) (decls : List (String × String × Nat))
    (e : Environment) (source : QParamPPMAST) (target : Prog)
    (h : checkAdaptive code decls e source target = true) :
    ∃ src tgt, readSource source = some src ∧ readTarget target = some tgt ∧
      tgt.protocol.Valid code decls e ∧
      sourceTarget code e src.measurement = some (groundTarget e tgt.protocol.target) ∧
      sameRecord e src ∧ tgt.protocol.checkSelector e tgt.selector = true ∧
      sourceTarget code e src.frame = some (groundTarget e tgt.frame) := by
  cases hs : readSource source with
  | none => simp [checkAdaptive, hs] at h
  | some src =>
      cases ht : readTarget target with
      | none => simp [checkAdaptive, hs, ht] at h
      | some tgt =>
          simp only [checkAdaptive, hs, ht, Bool.and_eq_true, decide_eq_true_eq,
            Protocol.matchesSource] at h
          refine ⟨src, tgt, rfl, rfl, (tgt.protocol.check_iff code decls e).mp h.1.1.1.1,
            ?_, h.1.1.2, h.1.2, h.2⟩
          simpa using h.1.1.1.2

/-- Recognition consumes exactly the eight measurement instructions and one conditional frame. -/
theorem readTarget_sound (program : Prog) (tgt : TargetUnit)
    (h : readTarget program = some tgt) :
    program.spine = tgt.protocol.instructions ++ [.stmt (.condFrame [tgt.selector] tgt.frame)] := by
  unfold readTarget at h
  split at h
  · cases Option.some.inj h
    exact readPrefix_sound _ _ _ (by assumption)
  · cases h

variable {d : Type*} [Fintype d] [DecidableEq d]

noncomputable def frameIf (F : Matrix d d ℂ) (b : Bool) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  if b then F * ρ * F.conjTranspose else ρ

/-- Evaluate the source guard on the post-measurement record store, not on a guessed bit. -/
noncomputable def sourceBranch (e : Environment) (src : SourceUnit) (P F : Matrix d d ℂ)
    (s : State (Matrix d d ℂ)) (b : Bool) : State (Matrix d d ℂ) :=
  let after := measuredState s src.destination.reg (recordIndex e src.destination) b
    (projHalf P b * s.quantum * projHalf P b)
  { after with quantum :=
      (frameIf F (after.records src.guard.reg (recordIndex e src.guard)) after.quantum) }

theorem sourceBranch_sameRecord (e : Environment) (src : SourceUnit) (P F : Matrix d d ℂ)
    (s : State (Matrix d d ℂ)) (b : Bool) (h : sameRecord e src) :
    sourceBranch e src P F s b = measuredState s src.destination.reg
      (recordIndex e src.destination) b
      (frameIf F b (projHalf P b * s.quantum * projHalf P b)) := by
  simp only [sourceBranch, measuredState, State.write, h.1, h.2, and_self,
    ite_true]

noncomputable def denoteSource (model : OperatorModel d) (code : CodeBlock)
    (e : Environment) (source : QParamPPMAST) (s : State (Matrix d d ℂ)) (b : Bool) :
    Option (State (Matrix d d ℂ)) :=
  match readSource source with
  | none => none
  | some src => match sourceObservable model code e src.measurement,
      sourceObservable model code e src.frame with
    | some P, some F => some (sourceBranch e src P F s b)
    | _, _ => none

/-- A partial selector interpretation for precisely the final pair whose XOR is the public
outcome. Other selectors are refused; the checker proves this case is the one actually emitted. -/
def selectedOutcome (p : Protocol) (e : Environment) (selector : CSel) (b : Bool) : Option Bool :=
  if p.checkSelector e selector then some b else none

/-- Interpret the actual target frame and actual measurement protocol. The source parser supplies
only the destination key for observing the compiler's outcome-record renaming. -/
noncomputable def denoteTarget (model : OperatorModel d) (code : CodeBlock)
    (e : Environment) (source : QParamPPMAST) (target : Prog)
    (s : State (Matrix d d ℂ)) (b : Bool) : Option (State (Matrix d d ℂ)) :=
  match readSource source, readTarget target with
  | some src, some tgt => match selectedOutcome tgt.protocol e tgt.selector b with
    | none => none
    | some active =>
      let plan := tgt.protocol.plan model code e
      let ρ := runRepeatedThenParents (List.replicate plan.parentRounds plan.parents).flatten
        plan.precedingRounds plan.observable s.quantum b
      some (measuredState s src.destination.reg (recordIndex e src.destination) b
        (frameIf (model.product code (groundTarget e tgt.frame)) active ρ))
  | _, _ => none

/-- An accepted complete adaptive source-to-target unit preserves every public outcome branch,
its source record, and entangled spectators. The only quantum premise is the local code/operator
validity of the actual recognized surgery protocol on the input state. -/
theorem checked_adaptive_correct (model : OperatorModel d) (code : CodeBlock)
    (decls : List (String × String × Nat)) (e : Environment)
    (source : QParamPPMAST) (target : Prog) (s : State (Matrix d d ℂ)) (b : Bool)
    (hcheck : checkAdaptive code decls e source target = true)
    (hvalid : ∀ tgt, readTarget target = some tgt → (tgt.protocol.plan model code e).ValidFor
    s.quantum) :
    denoteTarget model code e source target s b = denoteSource model code e source s b := by
  obtain ⟨src, tgt, hs, ht, _, hmeasure, hrecord, hselector, hframe⟩ :=
    checkAdaptive_sound code decls e source target hcheck
  have hv := hvalid tgt ht
  have hsourceP : sourceObservable model code e src.measurement =
      some (tgt.protocol.plan model code e).observable := by
    simp [sourceObservable, hmeasure, Protocol.plan]
  have hsourceF : sourceObservable model code e src.frame =
      some (model.product code (groundTarget e tgt.frame)) := by
    simp [sourceObservable, hframe]
  simp only [denoteTarget, denoteSource, hs, ht, hsourceP, hsourceF, selectedOutcome, hselector,
    ite_true]
  rw [runRepeatedThenParentRounds_eq_source _ _ _ _ s.quantum hv.1 hv.2.1 b hv.2.2]
  rw [sourceBranch_sameRecord e src _ _ s b hrecord]

/-- The source-named record really contains the outcome, while the quantum frame update leaves
the record store intact. This applies equally to the `c` and `m` register namespaces. -/
theorem checked_adaptive_record (model : OperatorModel d) (code : CodeBlock)
    (decls : List (String × String × Nat)) (e : Environment)
    (source : QParamPPMAST) (target : Prog) (s out : State (Matrix d d ℂ)) (b : Bool)
    (src : SourceUnit) (hs : readSource source = some src)
    (hcheck : checkAdaptive code decls e source target = true)
    (hout : denoteTarget model code e source target s b = some out) :
    out.records src.destination.reg (recordIndex e src.destination) = b := by
  obtain ⟨src', tgt, hs', ht, _, _, _, hselector, _⟩ :=
    checkAdaptive_sound code decls e source target hcheck
  have heq : src' = src := Option.some.inj (hs'.symm.trans hs)
  subst src'
  simp only [denoteTarget, hs, ht, selectedOutcome, hselector, ite_true,
    Option.some.injEq] at hout
  rw [← hout]
  simp [measuredState, State.write]

#verify_clean checkAdaptive_sound
#verify_clean readTarget_sound
#verify_clean sourceBranch_sameRecord
#verify_clean checked_adaptive_correct
#verify_clean checked_adaptive_record

end FormalRV.Compile.ValidatedAdaptive
