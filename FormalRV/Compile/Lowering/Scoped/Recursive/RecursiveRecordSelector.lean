import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordHistory
import FormalRV.Compile.Lowering.Records.SymbolicFamilySelector
import FormalRV.Compile.Lowering.Calls.CallReturn
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordRows
import FormalRV.Compile.Lowering.Calls.RecordFamilySubstitution
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordDisjoint
import FormalRV.Compile.Lowering.Records.RecordBandNormalization

/-!
# Symbolic selection through recursive record summaries

This module defines symbolic selection through retained recursive record summaries: the receipt `Read` and the
selectors `indexed`, `indexedAt` and `resolve`. Substitutions are simultaneous and evaluated in the reader's
environment, keeping the requested source index outside producer binders, and a later uncertain write stops
lookup. Range selection requires a proved nonempty range (`nonempty`, `nonempty_sound`) and a definite write
in its last iteration; it never unrolls a loop. `Read.latest`, `Read.lookup` and `Read.execution` give the
semantics of an accepted read.
-/

namespace FormalRV.Compile.RecursiveRecordSelector

-- Indexed family receipts below additionally select earlier iterations of scalar-row ranges.

open FormalRV.QParamPPM (CReg)
open FormalRV.QParamQEC.Syntax (Band)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open RecursiveRecordSummary (Summary Represents)
open SymbolicSelectorRange (Bound Holds leq)
open CallSubstitution (index bind)

def nonempty (scope : List Bound) (lo hi : IdxExpr) : Bool :=
  leq (.add lo (.lit 1)) hi || scope.any (fun b ↦
    (leq (.add lo (.lit 1)) b.lower && leq (.var b.name) hi) ||
    (leq lo b.lower && leq b.upper hi))

theorem nonempty_sound (checked : nonempty scope lo hi = true)
    (env : Environment) (held : Holds env scope) : env.eval lo < env.eval hi := by
  rcases Bool.or_eq_true_iff.mp checked with direct | witnessed
  · have bound := SymbolicSelectorRange.leq_sound direct env
    change env.eval lo + 1 ≤ env.eval hi at bound
    omega
  · obtain ⟨b, member, checked⟩ := List.any_eq_true.mp witnessed
    rcases Bool.or_eq_true_iff.mp checked with lower | inside
    · obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp lower
      have first := SymbolicSelectorRange.leq_sound first env
      have second := SymbolicSelectorRange.leq_sound second env
      have current := held b member
      change env.eval lo + 1 ≤ env.eval b.lower at first
      omega
    · obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp inside
      exact (SymbolicSelectorRange.leq_sound first env).trans_lt
        ((held b member).1.trans_lt ((held b member).2.trans_le
          (SymbolicSelectorRange.leq_sound second env)))

def lastArgs (args : List (String × IdxExpr)) (binder : String) (hi : IdxExpr) :=
  (binder, .sub (index args hi) (.lit 1)) :: args

def shifted (base : IdxExpr) (band : Band) : Band :=
  ⟨.add base band.lo, .add base band.hi⟩

inductive Read (scope : List Bound) (reg : CReg) (query : IdxExpr) :
    List (String × IdxExpr) → Summary → Option Band → Type where
  | empty : Read scope reg query args .empty none
  | barrier (outside : reg ∉ registers) :
      Read scope reg query args (.barrier registers) none
  | normalized (body : Read scope reg query args summary (some band)) :
      Read scope reg query args summary (some (RecordBandNormalization.band band))
  | disjoint (checked : RecursiveRecordDisjoint.check reg query summary = true) :
      Read scope reg query [] summary none
  | scalar (entry : SymbolicRecordLookup.Entry)
      (checked : SymbolicRecordLookup.resolve reg query [CallReturn.record args (.lit 0) entry] =
        .ok result) : Read scope reg query args (.leaf (.scalar entry)) result
  | leaf (checked : SymbolicFamilySelector.EntryRead scope reg query ⟨entry, 0⟩ result) :
      Read scope reg query [] (.leaf entry) (result.map Prod.fst)
  | hit (second : Read scope reg query args b (some band)) :
      Read scope reg query args (.seq a b) (some band)
  | miss (second : Read scope reg query args b none) (first : Read scope reg query args a result) :
      Read scope reg query args (.seq a b) result
  | optional (body : Read scope reg query args inside none) :
      Read scope reg query args (.optional inside) none
  | shift (body : Read scope reg query args inside result) :
      Read scope reg query args (.shift base inside) (result.map (shifted (index args base)))
  | emptyRange (checked : leq (index args hi) (index args lo) = true) :
      Read scope reg query args (.range binder lo hi body) none
  | last (checked : nonempty scope (index args lo) (index args hi) = true)
      (body : Read scope reg query (lastArgs args binder hi) inside (some band)) :
      Read scope reg query args (.range binder lo hi inside) (some band)
  | indexed (rows : RecursiveRecordRows.Rows body entries)
      (checked : SymbolicFamilySelector.EntryRead scope reg query
        ⟨.loop (RecursiveRecordRows.family binder lo hi entries), 0⟩ result) :
      Read scope reg query [] (.range binder lo hi body) (result.map Prod.fst)
  | familyAt (free : CallBinderSubstitution.free family.binder args = true)
      (checked : SymbolicFamilySelector.EntryRead scope reg query
        ⟨.loop (RecordFamilySubstitution.rebase args family), 0⟩ result) :
      Read scope reg query args (.leaf (.loop family)) (result.map Prod.fst)
  | indexedAt (rows : RecursiveRecordRows.Rows body entries)
      (free : CallBinderSubstitution.free binder args = true)
      (checked : SymbolicFamilySelector.EntryRead scope reg query
        ⟨.loop (RecordFamilySubstitution.rebase args
          (RecursiveRecordRows.family binder lo hi entries)), 0⟩ result) :
      Read scope reg query args (.range binder lo hi body) (result.map Prod.fst)

theorem scalar_latest (env : Environment) (args : List (String × IdxExpr))
    (valid : RecordFamilies.Represents (bind env args) (.scalar entry) actual)
    (checked : SymbolicRecordLookup.resolve reg query [CallReturn.record args (.lit 0) entry] =
      .ok result) :
    RecordLedger.latest reg (env.eval query) actual = result.map (fun band ↦ band.at env) := by
  obtain ⟨taken, known, rfl⟩ := valid
  have found := SymbolicRecordLookup.sound env reg query
    [(CallReturn.record args (.lit 0) entry, taken 0 0)]
    (by intro item member; obtain rfl := List.mem_singleton.mp member; exact known) result checked
  simpa [SymbolicRecordLookup.history, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    CallReturn.record_writes, RecordLedger.latest_shifted, Environment.eval, nexpr_eval,
    Nat.zero_add, Prod.mk.eta, Option.map_id, RecordFamilies.writes] using! found

theorem Read.latest (receipt : Read scope reg query args summary result)
    (env : Environment) (held : Holds env scope) (actual : List RecordLedger.Write)
    (valid : Represents (bind env args) summary actual) :
    RecordLedger.latest reg (env.eval query) actual = result.map (fun band ↦ band.at env) := by
  induction receipt generalizing actual with
  | empty => cases valid; rfl
  | barrier outside => cases valid with
    | barrier allowed => exact RecursiveRecordSummary.latest_outside allowed outside
  | normalized body ih =>
      simpa only [Option.map_some, RecordBandNormalization.band_at] using! ih actual valid
  | disjoint checked => exact RecursiveRecordDisjoint.sound _ checked env actual valid
  | scalar entry checked =>
      cases valid with
      | leaf represented => exact scalar_latest env _ represented checked
  | leaf checked =>
      cases valid with
      | leaf represented =>
          simpa only [Option.map_map, Function.comp_def] using!
            checked.latest env held actual represented
  | hit second ih =>
      cases valid with
      | seq left right => rw [RecordLedger.latest_append, ih _ right]; rfl
  | miss second first ib ia =>
      cases valid with
      | seq left right =>
          rw [RecordLedger.latest_append, ib _ right]
          exact ia _ left
  | optional body ih =>
      cases valid with
      | taken represented => exact ih _ represented
      | skipped => rfl
  | shift body ih =>
      cases valid with
      | shift represented =>
          rw [RecordLedger.latest_shifted, ih _ represented]
          simp only [Option.map_map, Function.comp_def]
          congr 1
          funext band
          change ((bind env _).eval _ + env.eval band.lo,
            (bind env _).eval _ + env.eval band.hi) =
            (env.eval (index _ _) + env.eval band.lo, env.eval (index _ _) + env.eval band.hi)
          rw [CallSubstitution.index_eval]
  | emptyRange checked =>
      cases valid with
      | range chunks steps =>
          have bound := SymbolicSelectorRange.leq_sound checked env
          rw [CallSubstitution.index_eval, CallSubstitution.index_eval] at bound
          simp [RecursiveRecordSummary.iterations, Nat.sub_eq_zero_of_le bound,
            RecordLedger.latest]
  | @last args lo hi binder inside band checked body ih =>
      cases valid with
      | range chunks steps =>
          have positive := nonempty_sound checked env held
          rw [CallSubstitution.index_eval, CallSubstitution.index_eval] at positive
          let count := (bind env args).eval hi - (bind env args).eval lo - 1
          have countEq : (bind env args).eval hi - (bind env args).eval lo = count + 1 := by
            dsimp only [count]
            omega
          have lastEq : (bind env args).eval lo + count = (bind env args).eval hi - 1 := by
            dsimp only [count]
            omega
          have binding : bind env (lastArgs args binder hi) =
              EnvironmentTransport.bind (bind env args) binder
                ((bind env args).eval lo + count) := by
            change EnvironmentTransport.bind (bind env args) binder
              (env.eval (index args hi) - 1) = _
            rw [CallSubstitution.index_eval, lastEq]
          have selected := ih (chunks count) (binding ▸ steps count (by omega))
          rw [countEq, RecursiveRecordHistory.iterations_succ, RecordLedger.latest_append, selected]
          rfl
  | indexed rows checked =>
      simpa only [Option.map_map, Function.comp_def] using!
        checked.latest env held actual (rows.range env valid)
  | familyAt free checked =>
      cases valid with
      | leaf represented =>
          simpa only [Option.map_map, Function.comp_def] using! checked.latest env held actual
            (RecordFamilySubstitution.represented env _ _ free represented)
  | indexedAt rows free checked =>
      simpa only [Option.map_map, Function.comp_def] using! checked.latest env held actual
        (RecordFamilySubstitution.represented env _ _ free (rows.range (bind env _) valid))

def indexed (scope : List Bound) (reg : CReg) (query : IdxExpr)
    (binder : String) (lo hi : IdxExpr) (body : Summary) :
    Option (Σ result, Read scope reg query [] (.range binder lo hi body) result) := do
  let ⟨entries, rows⟩ ← RecursiveRecordRows.produce body
  let ⟨result, checked⟩ ← (SymbolicFamilySelector.readOne scope reg query
    ⟨.loop (RecursiveRecordRows.family binder lo hi entries), 0⟩).toOption
  return ⟨result.map Prod.fst, .indexed rows checked⟩

def indexedAt (scope : List Bound) (reg : CReg) (query : IdxExpr)
    (args : List (String × IdxExpr)) (binder : String) (lo hi : IdxExpr) (body : Summary) :
    Option (Σ result, Read scope reg query args (.range binder lo hi body) result) := do
  if free : CallBinderSubstitution.free binder args = true then
    let ⟨entries, rows⟩ ← RecursiveRecordRows.produce body
    let ⟨result, checked⟩ ← (SymbolicFamilySelector.readOne scope reg query
      ⟨.loop (RecordFamilySubstitution.rebase args
        (RecursiveRecordRows.family binder lo hi entries)), 0⟩).toOption
    return ⟨result.map Prod.fst, .indexedAt rows free checked⟩
  else none

def resolve (scope : List Bound) (reg : CReg) (query : IdxExpr)
    (args : List (String × IdxExpr)) : (summary : Summary) →
      Except Unit (Σ result, Read scope reg query args summary result)
  | .empty => .ok ⟨none, .empty⟩
  | .barrier registers =>
      if affected : reg ∈ registers then .error () else .ok ⟨none, .barrier affected⟩
  | .leaf (.scalar entry) =>
      match checked : SymbolicRecordLookup.resolve reg query
          [CallReturn.record args (.lit 0) entry] with
      | .error message => .error message
      | .ok result => .ok ⟨result, .scalar entry checked⟩
  | .leaf (.loop family) =>
      match args with
      | [] => do
          let ⟨result, checked⟩ ← SymbolicFamilySelector.readOne scope reg query ⟨.loop family, 0⟩
          return ⟨result.map Prod.fst, .leaf checked⟩
      | first :: rest =>
          if free : CallBinderSubstitution.free family.binder (first :: rest) = true then do
            let ⟨result, checked⟩ ← SymbolicFamilySelector.readOne scope reg query
              ⟨.loop (RecordFamilySubstitution.rebase (first :: rest) family), 0⟩
            return ⟨result.map Prod.fst, .familyAt free checked⟩
          else .error ()
  | .seq a b => do
      let ⟨result, second⟩ ← resolve scope reg query args b
      match result, second with
      | some band, second => return ⟨some band, .hit second⟩
      | none, second =>
          let ⟨result, first⟩ ← resolve scope reg query args a
          return ⟨result, .miss second first⟩
  | .optional body => do
      let ⟨result, checked⟩ ← resolve scope reg query args body
      match result, checked with
      | some _, _ => .error ()
      | none, checked => return ⟨none, .optional checked⟩
  | .shift base body => do
      let ⟨result, checked⟩ ← resolve scope reg query args body
      return ⟨result.map (shifted (index args base)), .shift checked⟩
  | .range binder lo hi body =>
      let fallback : Except Unit (Σ result, Read scope reg query args
          (.range binder lo hi body) result) :=
        if empty : leq (index args hi) (index args lo) = true then
          .ok ⟨none, .emptyRange empty⟩
        else if positive : nonempty scope (index args lo) (index args hi) = true then do
          let ⟨result, checked⟩ ← resolve scope reg query (lastArgs args binder hi) body
          match result, checked with
          | none, _ => .error ()
          | some band, checked => return ⟨some band, .last positive checked⟩
        else .error ()
      if unbound : args = [] then
        if absent : RecursiveRecordDisjoint.check reg query (.range binder lo hi body) = true then
          .ok ⟨none, unbound.symm ▸ .disjoint absent⟩
        else match indexed scope reg query binder lo hi body with
          | some found => .ok (unbound.symm ▸ found)
          | none => fallback
      else
        match indexedAt scope reg query args binder lo hi body with
        | some found => .ok found
        | none => fallback

theorem Read.lookup (receipt : Read scope reg query args summary (some band))
    (env : Environment) (held : Holds env scope)
    (tracked : RecursiveRecordSummary.Tracks (bind env args) summary records) :
    records.lookup reg (env.eval query) = some (band.at env) := by
  obtain ⟨actual, initial, valid, same⟩ := tracked
  rw [same, RecordLedger.lookup, receipt.latest env held actual valid]
  rfl

theorem Read.execution (receipt : Read scope reg query args summary (some band))
    (env : Environment) (held : Holds env scope)
    (executed : RecursiveRecordHistory.Execution (bind env args) summary initial records) :
    records.lookup reg (env.eval query) = some (band.at env) := by
  obtain ⟨actual, valid, same⟩ := executed
  rw [same, RecordLedger.lookup, receipt.latest env held actual valid]
  rfl

#verify_clean nonempty_sound
#verify_clean scalar_latest
#verify_clean Read.latest
#verify_clean indexed
#verify_clean indexedAt
#verify_clean resolve
#verify_clean Read.lookup
#verify_clean Read.execution

end FormalRV.Compile.RecursiveRecordSelector
