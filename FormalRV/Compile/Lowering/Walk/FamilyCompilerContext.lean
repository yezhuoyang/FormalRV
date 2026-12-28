import FormalRV.Compile.Lowering.Records.RecordFamilies
import FormalRV.Compile.Lowering.Walk.CompilerContext

/-!
# Compiler context with retained record families

This module extends the joint compiler context with retained record families: `State` and
`Invariant`, with `State.ofScalar` and `Invariant.ofScalar` embedding scalar contexts without
changing their interpretation. Preparations preserve record families (`Invariant.prepare`); scalar
writes and completed record families enter the same newest-first context (`Invariant.write`,
`Invariant.writeFamily`). Selector acceptance (`Invariant.selector`, `conditionalFrame`) is
evaluated in the parameter environment; symbolic selector generation remains separate.
-/

namespace FormalRV.Compile.FamilyCompilerContext

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (Band CodeBlock LTarget)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open SymbolicRecordLookup (Entry)

structure State where
  ports : List SymbolicPorts.Export := []
  records : List RecordFamilies.Export := []
  next : IdxExpr := .lit 0

def State.ofScalar (state : CompilerContext.State) : State :=
  ⟨state.ports, state.records.map .scalar, state.next⟩

structure Invariant (env : Environment) (ctx : Instrument.Context) (base : IdxExpr)
    (state : State) (cursor : Cursor) : Prop where
  scope : FactorCompilation.Scope env ctx cursor base state.ports
  records : RecordFamilies.Tracks env state.records cursor.records
  reserved : env.eval state.next = cursor.reserved

theorem scalar_records (tracked : RecordComposition.Tracks env entries cursor) :
    RecordFamilies.Tracks env (entries.map .scalar) cursor.records := by
  obtain ⟨actual, initial, shape, known, ledger⟩ := tracked
  let lifted := actual.map (fun item ↦ (RecordFamilies.Export.scalar item.1,
    SymbolicRecordLookup.writes env item.1 item.2))
  refine ⟨lifted, initial, ?_, ?_, ?_⟩
  · simp only [lifted, List.map_map, ← shape, Function.comp_def]
  · intro item member
    change item ∈ actual.map _ at member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    exact ⟨fun _ _ ↦ original.2, known original originalMember, rfl⟩
  · rw [ledger]
    simp only [lifted, RecordFamilies.history, SymbolicRecordLookup.history,
      List.flatMap_map]

theorem Invariant.ofScalar (valid : CompilerContext.Invariant env ctx base state cursor) :
    Invariant env ctx base (State.ofScalar state) cursor :=
  ⟨valid.scope, scalar_records valid.records, valid.reserved⟩

def State.prepare (state : State) (certain : Bool) (species : MagicSpecies)
    (source : IdxExpr) : State :=
  {state with
    ports := PortPreparation.exports certain source state.next
      (PreparationExecution.arity species) ++ state.ports,
    next := .add state.next (.lit (PreparationExecution.arity species))}

def State.write (state : State) (entry : Entry) : State :=
  {state with records := .scalar entry :: state.records}

def State.writeFamily (state : State) (family : RecordFamilies.Family) : State :=
  {state with records := .loop family :: state.records}

def writeFamily (cursor : Cursor) (env : Environment) (family : RecordFamilies.Family)
    (taken : RecordFamilies.Outcomes) : Cursor :=
  { cursor with
    records := RecordLedger.apply (RecordFamilies.writes env (.loop family) taken) cursor.records }

theorem Invariant.prepare (valid : Invariant env ctx base state cursor)
    (certain taken : Bool) (species : MagicSpecies) (source : IdxExpr)
    (executes : certain = true → taken = true) :
    Invariant env ctx base (state.prepare certain species source)
      (cursor.prepare taken species (env.eval source)) := by
  refine ⟨⟨valid.scope.scalars, valid.scope.arrays, valid.scope.placement, ?_⟩,
    valid.records, ?_⟩
  · exact PortPreparation.prepare env cursor state.ports valid.scope.ports certain taken source
      state.next species executes valid.reserved
  · change env.eval state.next + PreparationExecution.arity species =
      cursor.reserved + PreparationExecution.arity species
    rw [valid.reserved]

theorem Invariant.write (valid : Invariant env ctx base state cursor)
    (entry : Entry) (taken : Bool) (executes : entry.certain = true → taken = true) :
    Invariant env ctx base (state.write entry)
      (cursor.write taken entry.reg (env.eval entry.index) (entry.band.at env)) := by
  refine ⟨⟨valid.scope.scalars, valid.scope.arrays, valid.scope.placement, valid.scope.ports⟩,
    ?_, valid.reserved⟩
  have pushed := valid.records.push (entry := .scalar entry) (taken := fun _ _ ↦ taken) executes
  cases taken <;> simpa only [State.write, RecordFamilies.writes, SymbolicRecordLookup.writes,
    Bool.false_eq_true, ite_false, ite_true, RecordLedger.apply, List.foldr_cons, List.foldr_nil,
    Cursor.write] using pushed

theorem Invariant.writeFamily (valid : Invariant env ctx base state cursor)
    (family : RecordFamilies.Family) (taken : RecordFamilies.Outcomes)
    (executes : RecordFamilies.Known env (.loop family) taken) :
    Invariant env ctx base (state.writeFamily family) (FamilyCompilerContext.writeFamily cursor env
      family taken) :=
  ⟨⟨valid.scope.scalars, valid.scope.arrays, valid.scope.placement, valid.scope.ports⟩,
    valid.records.push executes, valid.reserved⟩

theorem Invariant.selector {band : Band} (valid : Invariant env ctx base state cursor)
    (accepted : RecordFamilies.resolve env reg index state.records = .ok (some (band.at env))) :
    cursor.records.lookup reg (env.eval index) = some (band.at env) :=
  valid.records.selector accepted

def conditionalFrame (code : CodeBlock) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Instrument.Context) (site : CSite)
    (factors : List PFactorS) (target : LTarget) (before : List Cursor) (env : Environment)
    (base : IdxExpr) (state : State) (index : IdxExpr) (band : Band)
    (positive : 0 < code.k) (indexed : SourceIndex.lower site.idx = some index)
    (valid : ∀ c ∈ before, Invariant env ctx base state c)
    (accepted : RecordFamilies.resolve env site.reg index state.records = .ok (some (band.at env)))
    (lowered : ∀ c ∈ before, factors.mapM (FactorCompilation.lower code
      c.addressing.dataFamily c.family base state.ports) = .ok target) :
    SourceComposition.Derivation code decls gadgets fuel ctx (.cond site (.frameP factors))
      before [.atom (.conditional (band.at env) (TranslationValidation.groundTarget env target))]
      before := by
  apply SourceComposition.Derivation.conditionalFrame
  induction before with
  | nil => exact .nil
  | cons c rest ih =>
      apply List.Forall₂.cons
      · apply PreparationMatch.Atom.ordinary
        apply ExecutionMatch.Atom.conditional
        · change c.records.lookup site.reg (ctx.index site.idx) = some (band.at env)
          rw [(valid c (by simp)).scope.index env ctx c base state.ports site.idx index indexed]
          exact (valid c (by simp)).selector accepted
        · exact FactorCompilation.list_sound code positive env ctx c base state.ports
            (valid c (by simp)).scope factors target (lowered c (by simp))
      · exact ih (fun c member ↦ valid c (by simp [member]))
          (fun c member ↦ lowered c (by simp [member]))

#verify_clean scalar_records
#verify_clean Invariant.ofScalar
#verify_clean Invariant.prepare
#verify_clean Invariant.write
#verify_clean Invariant.writeFamily
#verify_clean Invariant.selector
#verify_clean conditionalFrame

end FormalRV.Compile.FamilyCompilerContext
