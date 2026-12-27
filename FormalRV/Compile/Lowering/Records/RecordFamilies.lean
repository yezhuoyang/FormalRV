import FormalRV.Compile.Lowering.Records.SymbolicLoopRecords
import FormalRV.Compile.Lowering.Records.RecordComposition

/-!
# Record context of scalar writes and parametric loop families

This module defines one newest-first record context for scalar writes and parametric loop families: `Family`
and `Export`, with `Known`, `writes` and `Represents` giving their semantics. Family syntax is retained, and
evaluation does not expand the compiled program. `readOne` and `resolve` look up records, and `readOne_sound`
and `resolve_sound` prove that a failed newest lookup stops the search, so uncertain or unsupported families
cannot reveal stale records. `Tracks`, with `Tracks.empty`, `Tracks.push` and `Tracks.selector`, relates the
context to a cursor.
-/

namespace FormalRV.Compile.RecordFamilies

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open SymbolicRecordLookup (Entry)

structure Family where
  binder : String
  lower : IdxExpr
  upper : IdxExpr
  pitch : IdxExpr
  base : IdxExpr
  body : List Entry

def Family.context (family : Family) (env : Environment) : SymbolicLoopRecords.Context :=
  ⟨family.binder, env.eval family.lower, env.eval family.upper - env.eval family.lower,
    env.eval family.pitch, fun name ↦ (env.vars.lookup name).getD 0, env.arrays⟩

def Family.entry (family : Family) (site : Nat) : Entry :=
  family.body[site]?.getD ⟨.c, .lit 0, ⟨.lit 0, .lit 0⟩, false⟩

def Family.sites (family : Family) : List Nat := List.range family.body.length

inductive Export where
  | scalar (entry : Entry)
  | loop (family : Family)

abbrev Outcomes := Nat → Nat → Bool

def Known (env : Environment) : Export → Outcomes → Prop
  | .scalar entry, taken => entry.certain = true → taken 0 0 = true
  | .loop family, taken => ∀ s ∈ family.sites, (family.entry s).certain = true →
      ∀ i < (family.context env).count, taken i s = true

def writes (env : Environment) : Export → Outcomes → List RecordLedger.Write
  | .scalar entry, taken => SymbolicRecordLookup.writes env entry (taken 0 0)
  | .loop family, taken =>
      (LoopRecordSummary.executed (List.range (family.context env).count).reverse family.sites
        (SymbolicLoopRecords.cell (family.context env) family.entry taken)).map
          (RecordLedger.shifted (env.eval family.base))

def Represents (env : Environment) (entry : Export) (actual : List RecordLedger.Write) : Prop :=
  ∃ taken, Known env entry taken ∧ actual = writes env entry taken

def readOne (env : Environment) (reg : CReg) (index : IdxExpr) :
    Export → Except Unit (Option TargetExecution.Pair)
  | .scalar entry => do
      let result ← SymbolicRecordLookup.resolve reg index [entry]
      return result.map (fun band ↦ band.at env)
  | .loop family => do
      let result ← SymbolicLoopRecords.resolve (family.context env) family.sites family.entry
        reg (env.eval index)
      return result.map (fun pair ↦ (env.eval family.base + pair.1, env.eval family.base + pair.2))

def resolve (env : Environment) (reg : CReg) (index : IdxExpr) :
    List Export → Except Unit (Option TargetExecution.Pair)
  | [] => .ok none
  | entry :: rest => do
      let result ← readOne env reg index entry
      match result with
      | some pair => .ok (some pair)
      | none => resolve env reg index rest

theorem readOne_sound (env : Environment) (reg : CReg) (index : IdxExpr)
    (entry : Export) (actual : List RecordLedger.Write) (represented : Represents env entry actual)
    (result : Option TargetExecution.Pair) (accepted : readOne env reg index entry = .ok result)
    (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply actual caller).lookup reg (env.eval index) =
      result.orElse (fun _ ↦ caller.lookup reg (env.eval index)) := by
  obtain ⟨taken, known, rfl⟩ := represented
  cases entry with
  | scalar entry =>
      cases found : SymbolicRecordLookup.resolve reg index [entry] with
      | error message =>
          simp [readOne, found, Except.bind, Bind.bind, Except.pure, Pure.pure] at accepted
      | ok selected =>
          have same : selected.map (fun band ↦ band.at env) = result := by
            simpa [readOne, found, Except.bind, Bind.bind, Except.pure, Pure.pure] using! accepted
          have selected := SymbolicRecordLookup.sound env reg index [(entry, taken 0 0)]
            (by intro item member; obtain rfl := List.mem_singleton.mp member; exact known)
            selected found
          have head : RecordLedger.latest reg (env.eval index)
              (writes env (.scalar entry) taken) = result := by
            simpa only [writes, SymbolicRecordLookup.history, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, same] using! selected
          rw [RecordLedger.lookup, head]
  | loop family =>
      cases found : SymbolicLoopRecords.resolve (family.context env) family.sites family.entry
          reg (env.eval index) with
      | error message =>
          simp [readOne, found, Except.bind, Bind.bind, Except.pure, Pure.pure] at accepted
      | ok selected =>
          have same : selected.map (fun pair ↦
              (env.eval family.base + pair.1, env.eval family.base + pair.2)) = result := by
            simpa [readOne, found, Except.bind, Bind.bind, Except.pure, Pure.pure] using! accepted
          simpa only [writes, same] using! SymbolicLoopRecords.lookup (family.context env)
            family.sites family.entry taken known reg (env.eval index) selected found
            (env.eval family.base) caller

def history (actual : List (Export × List RecordLedger.Write)) : List RecordLedger.Write :=
  actual.flatMap Prod.snd

theorem resolve_sound (env : Environment) (reg : CReg) (index : IdxExpr)
    (actual : List (Export × List RecordLedger.Write))
    (represented : ∀ item ∈ actual, Represents env item.1 item.2)
    (result : Option TargetExecution.Pair)
    (accepted : resolve env reg index (actual.map Prod.fst) = .ok result)
    (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply (history actual) caller).lookup reg (env.eval index) =
      result.orElse (fun _ ↦ caller.lookup reg (env.eval index)) := by
  induction actual with
  | nil => cases Except.ok.inj accepted; rfl
  | cons item rest ih =>
      cases found : readOne env reg index item.1 with
      | error message =>
          simp [resolve, found, Except.bind, Bind.bind, Except.pure, Pure.pure] at accepted
      | ok selected =>
          change (RecordLedger.apply (item.2 ++ history rest) caller).lookup _ _ = _
          rw [RecordLedger.apply_append,
            readOne_sound env reg index item.1 item.2 (represented item (by simp)) selected found]
          cases selected with
          | some pair =>
              have same : some pair = result := by
                simpa [resolve, found, Except.bind, Bind.bind] using! accepted
              rw [← same]
              rfl
          | none =>
              exact ih (fun entry member ↦ represented entry (by simp [member]))
                (by simpa [resolve, found, Except.bind, Bind.bind, Except.pure, Pure.pure]
                  using! accepted)

def Tracks (env : Environment) (entries : List Export) (records : ExecutionSimulation.Records) :
    Prop :=
  ∃ actual initial, actual.map Prod.fst = entries ∧
    (∀ item ∈ actual, Represents env item.1 item.2) ∧
    records.lookup = (RecordLedger.apply (history actual) initial).lookup

theorem Tracks.empty (env : Environment) (records : ExecutionSimulation.Records) :
    Tracks env [] records := ⟨[], records, rfl, by simp, rfl⟩

theorem Tracks.push (tracked : Tracks env entries records) (known : Known env entry taken) :
    Tracks env (entry :: entries) (RecordLedger.apply (writes env entry taken) records) := by
  obtain ⟨actual, initial, shape, represented, same⟩ := tracked
  refine ⟨(entry, writes env entry taken) :: actual, initial, by simp [shape], ?_, ?_⟩
  · intro item member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨taken, known, rfl⟩
    · exact represented item member
  · simp only [history, List.flatMap_cons, RecordLedger.apply_append]
    exact RecordComposition.apply_lookup_congr _ _ _ same

theorem Tracks.selector (tracked : Tracks env entries records)
    (accepted : resolve env reg index entries = .ok (some pair)) :
    records.lookup reg (env.eval index) = some pair := by
  obtain ⟨actual, initial, shape, represented, same⟩ := tracked
  rw [same]
  exact resolve_sound env reg index actual represented (some pair) (shape ▸ accepted) initial

#verify_clean readOne_sound
#verify_clean resolve_sound
#verify_clean Tracks.empty
#verify_clean Tracks.push
#verify_clean Tracks.selector

end FormalRV.Compile.RecordFamilies
