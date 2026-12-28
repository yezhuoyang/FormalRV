import FormalRV.Compile.Lowering.Walk.Local.LocalLowering

/-!
# Joint invariant of the local lowering induction

This module defines `Invariant`, the joint invariant used by the executable local lowering
induction: the compiler-context invariant together with the cursor families and the record and
resource floors. Record freshness is kept separately from latest-writer tracking. Every operation
advances the actual branch cursor and the symbolic compiler context together (`update`,
`Invariant.next`), with no supplied intermediate history; `Invariant.index`, `Invariant.factors` and
`Invariant.selector` read the invariant.
-/

namespace FormalRV.Compile.LocalLowering

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)

structure Invariant (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (state : State) (cursor : Cursor) : Prop where
  bindings : CompilerContext.Invariant env ctx cfg.base state.bindings cursor
  family : cursor.family = cfg.ancillaFamily
  dataFamily : cursor.addressing.dataFamily = cfg.dataFamily
  recordCeiling : ∀ pair ∈ cursor.records.used, pair.2 ≤ env.eval state.record
  physicalFloor : ∀ pair ∈ env.usedAncilla, pair.2 ≤ env.eval state.physical
  syndromeFloor : ∀ pair ∈ env.usedSyndrome, pair.2 ≤ env.eval state.syndrome
  recordFloor : ∀ pair ∈ env.usedRecord, pair.2 ≤ env.eval state.record
  names : ∀ serial : Nat, cfg.dataFamily ++ "Merged" ++ toString serial ≠ cfg.ancillaFamily

def update (cfg : Config) (env : Environment) (state : State) (op : Op) (cursor : Cursor) :
    Cursor := match op with
  | .prepare species source => cursor.prepare true species (env.eval source)
  | .measure _ reg source => cursor.write true reg (env.eval source) ((recordBand cfg state).at env)
  | .frame _ | .conditional _ _ | .rotation _ => cursor

theorem Invariant.next (valid : Invariant cfg env ctx state cursor) (op : Op) :
    Invariant cfg env ctx (LocalLowering.next cfg state op) (update cfg env state op cursor) := by
  cases op with
  | frame factors | conditional band factors => exact valid
  | rotation spec =>
      refine ⟨valid.bindings, valid.family, valid.dataFamily, ?_, ?_,
        valid.syndromeFloor, ?_, valid.names⟩
      all_goals
        intro pair member
        first
        | exact (valid.recordCeiling pair member).trans
            ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
        | exact (valid.physicalFloor pair member).trans
            ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
        | exact (valid.recordFloor pair member).trans
            ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  | prepare species source =>
      exact ⟨valid.bindings.prepare env ctx cfg.base state.bindings cursor true true species source
        (by simp), valid.family, valid.dataFamily, valid.recordCeiling,
        valid.physicalFloor, valid.syndromeFloor, valid.recordFloor, valid.names⟩
  | measure factors reg source =>
      refine ⟨valid.bindings.write env ctx cfg.base state.bindings cursor
        ⟨reg, source, recordBand cfg state, true⟩ true (by simp),
        valid.family, valid.dataFamily, ?_, ?_, ?_, ?_, valid.names⟩
      · intro pair hp
        change pair ∈ (recordBand cfg state).at env :: cursor.records.used at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Nat.le_refl _
        · exact (valid.recordCeiling pair hp).trans (Nat.le_add_right _ _)
      · intro pair hp
        exact (valid.physicalFloor pair hp).trans
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      · intro pair hp
        exact (valid.syndromeFloor pair hp).trans (Nat.le_add_right _ _)
      · intro pair hp
        exact (valid.recordFloor pair hp).trans (Nat.le_add_right _ _)

theorem Invariant.index (valid : Invariant cfg env ctx state cursor)
    (source : FormalRV.QParam.GateLang.GExpr) (target : FormalRV.QEC.Parametric.IdxExpr)
    (accepted : SourceIndex.lower source = some target) : ctx.index source = env.eval target :=
  valid.bindings.scope.index env ctx cursor cfg.base state.bindings.ports source target accepted

theorem Invariant.factors (valid : Invariant cfg env ctx state cursor)
    (positive : 0 < cfg.code.k) (source : List PFactorS)
    (target : FormalRV.QParamQEC.Syntax.LTarget)
    (accepted : LocalLowering.factors cfg state source = .ok target) :
    ExecutionMatch.groundSource cfg.code cursor.addressing ctx source =
      some (TranslationValidation.groundTarget env target) := by
  apply valid.bindings.factors env ctx cfg.base state.bindings cursor cfg.code positive
    source target
  simpa only [factors, valid.family, valid.dataFamily] using! accepted

theorem Invariant.selector (valid : Invariant cfg env ctx state cursor)
    (reg : CReg) (index : FormalRV.QEC.Parametric.IdxExpr) (band : FormalRV.QParamQEC.Syntax.Band)
    (accepted : SymbolicRecordLookup.resolve reg index state.bindings.records = .ok (some band)) :
    cursor.records.lookup reg (env.eval index) = some (band.at env) :=
  valid.bindings.selector env ctx cfg.base state.bindings cursor reg index band accepted

theorem final_pair (cfg : Config) (env : Environment) (state : State)
    (factors : FormalRV.QParamQEC.Syntax.LTarget) :
    ExecutionMatch.finalPair env (protocol cfg state factors) = (recordBand cfg state).at env := rfl

#verify_clean Invariant.next
#verify_clean Invariant.index
#verify_clean Invariant.factors
#verify_clean Invariant.selector
#verify_clean final_pair

end FormalRV.Compile.LocalLowering
