import FormalRV.Compile.Lowering.Walk.FactorCompilation
import FormalRV.Compile.Lowering.Records.RecordComposition
import FormalRV.Compile.Lowering.Walk.SurgeryComposition

/-!
# Joint compiler-context invariant

This module defines the joint compiler-context invariant for the current source scope. A `State`
holds the active prepared ports, the newest source records and the next logical reservation, and
`Invariant` maintains factor scope, record tracking and reservation together; a runtime guard does
not turn reserved but inactive ports into valid factor bindings. `Invariant.prepare`,
`Invariant.write`, `Invariant.factors` and `Invariant.selector` keep and use the invariant, and
`measurement` constructs the published measurement derivation from it and local source, code and
resource conditions.
-/

namespace FormalRV.Compile.CompilerContext

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)

structure State where
  ports : List SymbolicPorts.Export := []
  records : List SymbolicRecordLookup.Entry := []
  next : IdxExpr := .lit 0

structure Invariant (env : Environment) (ctx : Instrument.Context) (base : IdxExpr)
    (state : State) (cursor : Cursor) : Prop where
  scope : FactorCompilation.Scope env ctx cursor base state.ports
  records : RecordComposition.Tracks env state.records cursor
  reserved : env.eval state.next = cursor.reserved

def State.prepare (state : State) (certain : Bool) (species : MagicSpecies)
    (source : IdxExpr) : State :=
  { state with
    ports := PortPreparation.exports certain source state.next
      (PreparationExecution.arity species) ++ state.ports
    next := .add state.next (.lit (PreparationExecution.arity species)) }

def State.write (state : State) (entry : SymbolicRecordLookup.Entry) : State :=
  { state with records := entry :: state.records }

theorem Invariant.prepare (env : Environment) (ctx : Instrument.Context) (base : IdxExpr)
    (state : State) (cursor : Cursor) (valid : Invariant env ctx base state cursor)
    (certain taken : Bool) (species : MagicSpecies) (source : IdxExpr)
    (executes : certain = true → taken = true) :
    Invariant env ctx base (state.prepare certain species source)
      (cursor.prepare taken species (env.eval source)) := by
  refine ⟨⟨valid.scope.scalars, valid.scope.arrays, valid.scope.placement, ?_⟩,
    valid.records.prepare env state.records cursor taken species (env.eval source), ?_⟩
  · exact PortPreparation.prepare env cursor state.ports valid.scope.ports
      certain taken source state.next species executes valid.reserved
  · change env.eval state.next + PreparationExecution.arity species =
      cursor.reserved + PreparationExecution.arity species
    rw [valid.reserved]

theorem Invariant.write (env : Environment) (ctx : Instrument.Context) (base : IdxExpr)
    (state : State) (cursor : Cursor) (valid : Invariant env ctx base state cursor)
    (entry : SymbolicRecordLookup.Entry) (taken : Bool)
    (executes : entry.certain = true → taken = true) :
    Invariant env ctx base (state.write entry)
      (cursor.write taken entry.reg (env.eval entry.index) (entry.band.at env)) :=
  ⟨⟨valid.scope.scalars, valid.scope.arrays, valid.scope.placement, valid.scope.ports⟩,
    valid.records.write env state.records cursor entry taken executes, valid.reserved⟩

theorem Invariant.factors (env : Environment) (ctx : Instrument.Context) (base : IdxExpr)
    (state : State) (cursor : Cursor) (valid : Invariant env ctx base state cursor)
    (code : FormalRV.QParamQEC.Syntax.CodeBlock) (positive : 0 < code.k)
    (source : List PFactorS) (target : FormalRV.QParamQEC.Syntax.LTarget)
    (accepted : source.mapM (FactorCompilation.lower code cursor.addressing.dataFamily
      cursor.family base state.ports) = .ok target) :
    ExecutionMatch.groundSource code cursor.addressing ctx source =
      some (TranslationValidation.groundTarget env target) :=
  FactorCompilation.list_sound code positive env ctx cursor base state.ports valid.scope
    source target accepted

theorem Invariant.selector (env : Environment) (ctx : Instrument.Context) (base : IdxExpr)
    (state : State) (cursor : Cursor) (valid : Invariant env ctx base state cursor)
    (reg : CReg) (index : IdxExpr) (band : FormalRV.QParamQEC.Syntax.Band)
    (accepted : SymbolicRecordLookup.resolve reg index state.records = .ok (some band)) :
    cursor.records.lookup reg (env.eval index) = some (band.at env) :=
  RecordComposition.selector env state.records cursor valid.records reg index band accepted

/-- Construct the published measurement derivation from the combined context invariant and
local source/code/resource conditions. Semantic factor matching is a conclusion of lowering. -/
def measurement (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (target : FormalRV.QParamQEC.Syntax.LTarget) (typeName blockName : String)
    (physical syndrome record : IdxExpr) (env : Environment)
    (decls : List (String × String × Nat)) (logicalPositive : 0 < code.k)
    (roundsPositive : 0 < code.d) (nonempty : target ≠ [])
    (declared : (typeName, code.name, target.length) ∈ decls)
    (commuting : (TranslationValidation.groundTarget env target).Pairwise
      TranslationValidation.factorsCommute)
    (logical : ∀ f ∈ target, env.eval f.logical < code.k)
    (priorPhysical : ∀ old ∈ env.usedAncilla, old.2 ≤ env.eval physical)
    (priorRecord : ∀ old ∈ env.usedRecord, old.2 ≤ env.eval record)
    (priorSyndrome : ∀ old ∈ env.usedSyndrome, old.2 ≤ env.eval syndrome)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Instrument.Context)
    (factors : List PFactorS) (destination : CSite) (before : List Cursor)
    (base : IdxExpr) (state : State)
    (valid : ∀ c ∈ before, Invariant env ctx base state c)
    (lowered : ∀ c ∈ before, factors.mapM (FactorCompilation.lower code
      c.addressing.dataFamily c.family base state.ports) = .ok target)
    (bounded : ∀ c ∈ before, ∀ pair ∈ c.records.used, pair.2 ≤ env.eval record) :
    SourceComposition.Derivation code decls gadgets fuel ctx (.measP factors destination) before
      [.atom (.measurement env
        (SurgeryComposition.protocol code target typeName blockName physical syndrome record))]
      (before.map (fun c ↦ c.write true destination.reg (ctx.index destination.idx)
        (ExecutionMatch.finalPair env
          (SurgeryComposition.protocol code target typeName blockName
            physical syndrome record)))) :=
  SurgeryComposition.measurement code target typeName blockName physical syndrome record
    env decls logicalPositive roundsPositive nonempty declared commuting logical
    priorPhysical priorRecord priorSyndrome gadgets fuel ctx factors destination before
    (fun c hc ↦ (valid c hc).factors env ctx base state c code logicalPositive
      factors target (lowered c hc)) bounded

#verify_clean Invariant.prepare
#verify_clean Invariant.write
#verify_clean Invariant.factors
#verify_clean Invariant.selector
#verify_clean measurement

end FormalRV.Compile.CompilerContext
