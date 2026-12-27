import FormalRV.Compile.Lowering.Walk.Effect.EffectInference
import FormalRV.Compile.Lowering.Calls.CallReturn

/-!
# Namespace-wide barriers for recursive record exports

This module defines namespace-wide barriers for recursive record exports (`Export`, `barriers`): such an
export has no source index or target band that a caller may use, and `resolve` fails on it. The barrier
survives argument substitution and record rebasing (`rebase_barriers`, `rebase_unknown`), while a newer
definite write can establish a usable binding above it (`newer_write`). `known_resolve`, `barrier_lookup`,
`selector_origin` and `inferred_selector` relate resolution to the symbolic record lookup.
-/

namespace FormalRV.Compile.OpaqueRecords

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (Band)
open TranslationValidation (Environment)
open SourceEffects

inductive Export where
  | known (entry : SymbolicRecordLookup.Entry)
  | opaque (reg : CReg)

def resolve (reg : CReg) (index : IdxExpr) : List Export → Except Unit (Option Band)
  | [] => .ok none
  | .opaque r :: rest => if r = reg then .error () else resolve reg index rest
  | .known e :: rest =>
      if e.reg = reg then
        match SymbolicRecordLookup.compare e.index index with
        | .same _ => if e.certain then .ok (some e.band) else .error ()
        | .apart _ => resolve reg index rest
        | .unknown => .error ()
      else resolve reg index rest

def barriers (effects : Flags) : List Export :=
  (if effects.c then [.opaque .c] else []) ++ (if effects.m then [.opaque .m] else [])

def rebase (args : List (String × IdxExpr)) (base : IdxExpr) : Export → Export
  | .known e => .known (CallReturn.record args base e)
  | .opaque reg => .opaque reg

theorem known_resolve (reg : CReg) (index : IdxExpr)
    (entries : List SymbolicRecordLookup.Entry) :
    resolve reg index (entries.map .known) = SymbolicRecordLookup.resolve reg index entries := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      simp only [List.map_cons, resolve, SymbolicRecordLookup.resolve]
      split
      · cases SymbolicRecordLookup.compare entry.index index <;> simp [ih]
      · exact ih

theorem barrier_lookup (effects : Flags) (reg : CReg) (index : IdxExpr) (older : List Export) :
    resolve reg index (barriers effects ++ older) =
      if effects.record reg then .error () else resolve reg index older := by
  cases effects with | mk ports c m =>
    cases c <;> cases m <;> cases reg <;> simp [barriers, Flags.record, resolve]

theorem selector_origin (effects : Flags) (reg : CReg) (index : IdxExpr)
    (older : List SymbolicRecordLookup.Entry) (band : Band)
    (accepted : resolve reg index (barriers effects ++ older.map .known) = .ok (some band)) :
    effects.record reg = false ∧ SymbolicRecordLookup.resolve reg index older =
      .ok (some band) := by
  rw [barrier_lookup, known_resolve] at accepted
  cases effect : effects.record reg with
  | true => simp [effect] at accepted
  | false => exact ⟨rfl, by simpa [effect] using! accepted⟩

theorem rebase_barriers (effects : Flags) (args : List (String × IdxExpr)) (base : IdxExpr) :
    (barriers effects).map (rebase args base) = barriers effects := by
  cases effects with | mk ports c m =>
    cases c <;> cases m <;> rfl

theorem rebase_unknown (reg : CReg) (args : List (String × IdxExpr)) (base index : IdxExpr)
    (older : List Export) :
    resolve reg index ((.opaque reg :: older).map (rebase args base)) = .error () := by
  simp [rebase, resolve]

theorem newer_write (reg : CReg) (index : IdxExpr) (band : Band) (older : List Export)
    (same : ∃ law, SymbolicRecordLookup.compare index index = .same law) :
    resolve reg index (.known ⟨reg, index, band, true⟩ :: .opaque reg :: older) =
      .ok (some band) := by
  obtain ⟨law, same⟩ := same
  simp [resolve, same]

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

/-- Unknown recursive writes invalidate imports even at call sites outside loops. Inference
determines which namespaces need barriers; no write history or effect table is an input. -/
theorem inferred_selector
    (d : SourceComposition.Derivation code decls gadgets fuel ctx program before target after)
    (env : Environment) (entries : List SymbolicRecordLookup.Entry)
    (tracked : ∀ c ∈ before, RecordComposition.Tracks env entries c)
    (reg : CReg) (index : IdxExpr) (band : Band)
    (accepted : resolve reg index
      (barriers (body (EffectInference.lookup (EffectInference.infer gadgets)) program) ++
        entries.map .known) = .ok (some band)) :
    ∀ c ∈ after, c.records.lookup reg (env.eval index) = some (band.at env) := by
  obtain ⟨absent, original⟩ := selector_origin _ reg index entries band accepted
  intro output ho
  obtain ⟨input, hi, h⟩ := EffectInference.inferred_sound d output ho
  have unchanged : output.records.lookup reg = input.records.lookup reg := h.records reg absent
  rw [unchanged]
  exact RecordComposition.selector env entries input (tracked input hi) reg index band original

#verify_clean known_resolve
#verify_clean barrier_lookup
#verify_clean selector_origin
#verify_clean rebase_barriers
#verify_clean rebase_unknown
#verify_clean newer_write
#verify_clean inferred_selector

end FormalRV.Compile.OpaqueRecords
