import FormalRV.Compile.Lowering.Resources.ProgramRelocation
import FormalRV.Compile.Lowering.Records.RecordFamilies

/-!
# Record origins for scoped relocation

This module tags record exports with their origin (`Export`), distinguishing imported producers from local
producers during relocation (`erase`, `shift`, `move`, `movePair`). Scalar selector synthesis (`readOne`,
`resolve`, `selector`) preserves newest-writer barriers, as `readOne_sound`, `resolve_sound`, `lookup`,
`readOne_move`, `resolve_move` and `selector_move` prove. A retained family is refused explicitly here, since
resolving it needs the index inversion that a symbolic family-selector rule supplies.
-/

namespace FormalRV.Compile.ScopedRecordOrigins

open FormalRV.QParamPPM (CReg)
open FormalRV.QParamQEC.Syntax (Band CSel)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

structure Export where
  entry : RecordFamilies.Export
  depth : Nat

def erase (entries : List Export) : List RecordFamilies.Export := entries.map Export.entry

def shift (offset : IdxExpr) : RecordFamilies.Export → RecordFamilies.Export
  | .scalar entry => .scalar { entry with band := ProgramRelocation.band offset entry.band }
  | .loop family => .loop { family with base := .add offset family.base }

def move (offset : IdxExpr) (above : Nat) (entry : Export) : Export :=
  if above < entry.depth then { entry with entry := shift offset entry.entry } else entry

def movePair (offset : IdxExpr) (above : Nat) (pair : Band × Nat) : Band × Nat :=
  (if above < pair.2 then ProgramRelocation.band offset pair.1 else pair.1, pair.2)

def readOne (reg : CReg) (index : IdxExpr) (entry : Export) : Except Unit (Option (Band × Nat)) :=
  match entry.entry with
  | .scalar scalar => do
      let band ← SymbolicRecordLookup.resolve reg index [scalar]
      return band.map (fun b ↦ (b, entry.depth))
  | .loop _ => .error ()

def resolve (reg : CReg) (index : IdxExpr) : List Export → Except Unit (Option (Band × Nat))
  | [] => .ok none
  | entry :: rest => do
      let result ← readOne reg index entry
      match result with
      | some pair => .ok (some pair)
      | none => resolve reg index rest

def selector (reg : CReg) (index : IdxExpr) (entries : List Export) : Except Unit CSel := do
  let some pair ← resolve reg index entries | .error ()
  return .bits .cRec pair.1 pair.2

theorem scalar_shift (offset index : IdxExpr) (reg : CReg) (entry : SymbolicRecordLookup.Entry) :
    SymbolicRecordLookup.resolve reg index
      [{ entry with band := ProgramRelocation.band offset entry.band }] =
        (SymbolicRecordLookup.resolve reg index [entry]).map
          (Option.map (ProgramRelocation.band offset)) := by
  by_cases same : entry.reg = reg <;>
    cases h : SymbolicRecordLookup.compare entry.index index <;> cases hc : entry.certain <;>
    simp [SymbolicRecordLookup.resolve, same, h, hc, Except.map]

theorem readOne_move (offset index : IdxExpr) (above : Nat) (reg : CReg) (entry : Export) :
    readOne reg index (move offset above entry) =
      (readOne reg index entry).map (Option.map (movePair offset above)) := by
  obtain ⟨entry, depth⟩ := entry
  cases entry with
  | loop family =>
      by_cases h : above < depth <;> simp [readOne, move, shift, h, Except.map]
  | scalar entry =>
      by_cases h : above < depth
      · simp only [move, h, ↓reduceIte, shift, readOne, scalar_shift]
        cases found : SymbolicRecordLookup.resolve reg index [entry] with
        | error message => rfl
        | ok band => cases band <;>
            simp [Except.map, Except.bind, Bind.bind, Except.pure, Pure.pure, movePair, h]
      · simp only [move, h, ↓reduceIte, readOne]
        cases found : SymbolicRecordLookup.resolve reg index [entry] with
        | error message => rfl
        | ok band => cases band <;>
            simp [Except.map, Except.bind, Bind.bind, Except.pure, Pure.pure, movePair, h]

theorem resolve_move (offset index : IdxExpr) (above : Nat) (reg : CReg) (entries : List Export) :
    resolve reg index (entries.map (move offset above)) =
      (resolve reg index entries).map (Option.map (movePair offset above)) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      simp only [List.map_cons, resolve, readOne_move]
      cases found : readOne reg index entry with
      | error message => rfl
      | ok band => cases band <;>
          simp [Except.map, Except.bind, Bind.bind, ih]

theorem readOne_sound (env : Environment) (reg : CReg) (index : IdxExpr) (entry : Export)
    (result : Option (Band × Nat)) (accepted : readOne reg index entry = .ok result) :
    RecordFamilies.readOne env reg index entry.entry =
      .ok (result.map (fun pair ↦ pair.1.at env)) := by
  obtain ⟨entry, depth⟩ := entry
  cases entry with
  | loop family => cases accepted
  | scalar entry =>
      cases found : SymbolicRecordLookup.resolve reg index [entry] with
      | error message => simp [readOne, found, Except.bind, Bind.bind] at accepted
      | ok band =>
          have equal : band.map (fun b ↦ (b, depth)) = result := by
            simpa [readOne, found, Except.bind, Bind.bind, Except.pure, Pure.pure] using! accepted
          rw [← equal]
          cases band <;>
            simp [RecordFamilies.readOne, found, Except.bind, Bind.bind, Except.pure, Pure.pure]

theorem resolve_sound (env : Environment) (reg : CReg) (index : IdxExpr) (entries : List Export)
    (result : Option (Band × Nat)) (accepted : resolve reg index entries = .ok result) :
    RecordFamilies.resolve env reg index (erase entries) =
      .ok (result.map (fun pair ↦ pair.1.at env)) := by
  induction entries with
  | nil => cases Except.ok.inj accepted; rfl
  | cons entry rest ih =>
      cases found : readOne reg index entry with
      | error message => simp [resolve, found, Except.bind, Bind.bind] at accepted
      | ok band =>
          have head := readOne_sound env reg index entry band found
          cases band with
          | none =>
              have tail := ih (by simpa [resolve, found, Except.bind, Bind.bind] using! accepted)
              simpa only [erase, List.map_cons, RecordFamilies.resolve, head, Option.map_none,
                Except.bind, Bind.bind] using! tail
          | some pair =>
              have equal : some pair = result := by
                simpa [resolve, found, Except.bind, Bind.bind] using! accepted
              rw [← equal]
              simp [erase, RecordFamilies.resolve, head, Except.bind, Bind.bind]

theorem lookup (env : Environment) (reg : CReg) (index : IdxExpr) (entries : List Export)
    (records : ExecutionSimulation.Records)
    (tracked : RecordFamilies.Tracks env (erase entries) records)
    (pair : Band × Nat) (accepted : resolve reg index entries = .ok (some pair)) :
    records.lookup reg (env.eval index) = some (pair.1.at env) :=
  tracked.selector (resolve_sound env reg index entries (some pair) accepted)

theorem selector_move (offset : ProgramRelocation.Offsets) (above : Nat) (reg : CReg)
    (index : IdxExpr) (entries : List Export) :
    selector reg index (entries.map (move offset.record above)) =
      (selector reg index entries).map (ProgramRelocation.selector offset above) := by
  simp only [selector, resolve_move]
  cases found : resolve reg index entries with
  | error message => rfl
  | ok band => cases band with
    | none => rfl
    | some pair =>
        simp [Except.map, Except.bind, Bind.bind, Except.pure, Pure.pure, movePair,
          ProgramRelocation.selector, ProgramRelocation.Offsets.classical]

#verify_clean scalar_shift
#verify_clean readOne_move
#verify_clean resolve_move
#verify_clean readOne_sound
#verify_clean resolve_sound
#verify_clean lookup
#verify_clean selector_move

end FormalRV.Compile.ScopedRecordOrigins
