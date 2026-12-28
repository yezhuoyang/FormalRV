import FormalRV.Compile.Execution.Preparation.PreparationMatch

/-!
# Bookkeeping cursor for a retained runtime guard

This module defines the standalone bookkeeping `Cursor` for a retained runtime guard. The compiler
reserves an emitted logical band regardless of the branch (`reservation_exact`,
`reservation_monotone`, `next_band_independent`), while active source ports and records change only
on the taken branch (`false_preserves_active`, `true_port`, `other_port`,
`conditional_record_observation`). This does not add guarded quantum execution to the existing
simulator; a final observation must use active bindings, not infer them from reservation.
-/

namespace FormalRV.Compile.GuardedPreparationCursor

open FormalRV.QParamPPM
open PreparationExecution
open ExecutionSimulation

/-- Reservation is static; addressing and records describe the current execution branch. -/
structure Cursor where
  reserved : Nat := 0
  family : String := "LogicalAncilla"
  addressing : ExecutionMatch.Addressing := {}
  records : Records := {}

def Cursor.ports (c : Cursor) : Ports :=
  { addressing := c.addressing, family := c.family, next := c.reserved }

def Cursor.matching (c : Cursor) : PreparationMatch.Cursor :=
  ⟨c.ports, c.records⟩

def Cursor.band (c : Cursor) (species : MagicSpecies) : TargetExecution.Pair :=
  (c.reserved, c.reserved + arity species)

/-- Visit one syntactic preparation, reserving its band even when the enclosing guard is false. -/
def Cursor.prepare (c : Cursor) (taken : Bool) (species : MagicSpecies) (source : Nat) : Cursor :=
  { c with
    reserved := c.reserved + arity species
    addressing := if taken then (c.ports.bind species source).addressing else c.addressing }

/-- A source record gains its new writer only on the branch that performs the measurement. -/
def Cursor.write (c : Cursor) (taken : Bool) (reg : CReg) (source : Nat)
    (pair : TargetExecution.Pair) : Cursor :=
  { c with records := if taken then c.records.bind reg source pair else c.records }

theorem reservation_exact (c : Cursor) (taken : Bool) (species : MagicSpecies) (source : Nat) :
    (c.prepare taken species source).reserved = c.reserved + arity species := rfl

theorem reservation_monotone (c : Cursor) (taken : Bool) (species : MagicSpecies) (source : Nat) :
    c.reserved ≤ (c.prepare taken species source).reserved := Nat.le_add_right _ _

theorem next_band_independent (c : Cursor) (species next : MagicSpecies) (source : Nat) :
    (c.prepare false species source).band next = (c.prepare true species source).band next := rfl

theorem false_preserves_active (c : Cursor) (species : MagicSpecies) (source : Nat) :
    (c.prepare false species source).addressing = c.addressing ∧
      (c.prepare false species source).records = c.records := ⟨rfl, rfl⟩

theorem true_port (c : Cursor) (species : MagicSpecies) (source offset : Nat)
    (h : offset < arity species) :
    (c.prepare true species source).addressing.ancilla (source + offset) =
      some (c.family, c.reserved + offset, 0) :=
  Ports.bind_port c.ports species source offset h

theorem other_port (c : Cursor) (taken : Bool) (species : MagicSpecies) (source index : Nat)
    (h : ¬(source ≤ index ∧ index < source + arity species)) :
    (c.prepare taken species source).addressing.ancilla index = c.addressing.ancilla index := by
  cases taken with
  | false => rfl
  | true => exact Ports.bind_other c.ports species source index h

/-- Taken preparation agrees with the published local preparation matcher. -/
theorem true_matches (c : Cursor) (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (decls : List (String × String × Nat)) (ctx : Instrument.Context)
    (species : MagicSpecies) (source : FormalRV.Shor.Program.GateLang.GExpr)
    (hk : 0 < code.k) :
    PreparationMatch.Atom code decls c.matching (.leaf ctx (.prepMagic species source))
      (.preparation species c.family (c.band species))
      (c.prepare true species (ctx.index source)).matching := by
  exact .preparation hk

/-- False-branch measurement preserves both the target state and the visible old records. -/
theorem false_record_observation (c : Cursor) (initial : CReg → Nat → Bool)
    (state : TargetExecution.State α) (reg : CReg) (source : Nat) (pair : TargetExecution.Pair) :
    observe (c.write false reg source pair).records initial state =
    observe c.records initial state := rfl

/-- The taken branch uses the same latest-writer law as the published ordinary simulator. -/
theorem true_record_observation (c : Cursor) (initial : CReg → Nat → Bool)
    (state : TargetExecution.State α) (reg : CReg) (source : Nat) (pair : TargetExecution.Pair)
    (outcome : Bool) (hfresh : pair ∉ c.records.used) :
    observe (c.write true reg source pair).records initial (state.write pair outcome) =
      (observe c.records initial state).write reg source outcome :=
  observe_bind_write c.records initial state reg source pair outcome hfresh

/-- Replacing a source-visible record still leaves the chosen guard outcome as an explicit input. -/
theorem conditional_record_observation (c : Cursor) (taken : Bool) (initial : CReg → Nat → Bool)
    (state : TargetExecution.State α) (reg : CReg) (source : Nat) (pair : TargetExecution.Pair)
    (outcome : Bool) (hfresh : pair ∉ c.records.used) :
    observe (c.write taken reg source pair).records initial
        (if taken then state.write pair outcome else state) =
      if taken then (observe c.records initial state).write reg source outcome
      else observe c.records initial state := by
  cases taken with
  | false => rfl
  | true => exact true_record_observation c initial state reg source pair outcome hfresh

#verify_clean reservation_exact
#verify_clean reservation_monotone
#verify_clean next_band_independent
#verify_clean false_preserves_active
#verify_clean true_port
#verify_clean other_port
#verify_clean true_matches
#verify_clean false_record_observation
#verify_clean true_record_observation
#verify_clean conditional_record_observation

end FormalRV.Compile.GuardedPreparationCursor
