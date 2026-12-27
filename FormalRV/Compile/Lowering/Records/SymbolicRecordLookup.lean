import FormalRV.Compile.Lowering.Records.RecordLedger
import FormalRV.Compile.Artifact.ArtifactSurface

/-!
# Proof-producing symbolic newest-writer lookup

This module defines a proof-producing symbolic newest-writer lookup: `compare` decides how two symbolic
indices relate (`Comparison`, `offset`), and `resolve` searches the `Entry` history. Syntactic inequality is
never evidence of distinct runtime indices, and possible guarded writes block lookup unless they are disjoint.
`sound` and `selector` quantify over every parameter and table valuation and every allowed guard outcome.
-/

namespace FormalRV.Compile.SymbolicRecordLookup

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Band)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

inductive Comparison (a b : IdxExpr) where
  | same (law : ∀ vars tables, a.eval vars tables = b.eval vars tables)
  | apart (law : ∀ vars tables, a.eval vars tables ≠ b.eval vars tables)
  | unknown

def offset : IdxExpr → IdxExpr × Nat
  | .lit n => (.lit 0, n)
  | .add a (.lit n) => let inner := offset a; (inner.1, inner.2 + n)
  | .add (.lit n) a => let inner := offset a; (inner.1, n + inner.2)
  | a => (a, 0)

theorem offset_eval (a : IdxExpr) (vars : String → Nat) (tables : FormalRV.Symbolic.ArrEnv) :
    a.eval vars tables = (offset a).1.eval vars tables + (offset a).2 := by
  induction a using offset.induct <;>
    simp_all [offset, nexpr_eval, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def compare (a b : IdxExpr) : Comparison a b :=
  let left := ArtifactSurface.foldIndex a
  let right := ArtifactSurface.foldIndex b
  if same : (offset left).1 = (offset right).1 then
    if equal : (offset left).2 = (offset right).2 then
      .same (fun vars tables ↦ by
        rw [← ArtifactSurface.foldIndex_correct a vars tables,
          ← ArtifactSurface.foldIndex_correct b vars tables,
          offset_eval (ArtifactSurface.foldIndex a),
          offset_eval (ArtifactSurface.foldIndex b), same, equal])
    else .apart (fun vars tables eq ↦ by
      rw [← ArtifactSurface.foldIndex_correct a vars tables,
        ← ArtifactSurface.foldIndex_correct b vars tables,
        offset_eval (ArtifactSurface.foldIndex a),
          offset_eval (ArtifactSurface.foldIndex b), same] at eq
      exact equal (Nat.add_left_cancel eq))
  else .unknown

structure Entry where
  reg : CReg
  index : IdxExpr
  band : Band
  certain : Bool := true

def writes (env : Environment) (entry : Entry) (taken : Bool) : List RecordLedger.Write :=
  if taken then [⟨entry.reg, env.eval entry.index, entry.band.at env⟩] else []

def history (env : Environment) (actual : List (Entry × Bool)) : List RecordLedger.Write :=
  actual.flatMap (fun item ↦ writes env item.1 item.2)

def resolve (reg : CReg) (index : IdxExpr) : List Entry → Except Unit (Option Band)
  | [] => .ok none
  | e :: rest =>
      if e.reg = reg then
        match compare e.index index with
        | .same _ => if e.certain then .ok (some e.band) else .error ()
        | .apart _ => resolve reg index rest
        | .unknown => .error ()
      else resolve reg index rest

theorem sound (env : Environment) (reg : CReg) (index : IdxExpr)
    (actual : List (Entry × Bool))
    (known : ∀ item ∈ actual, item.1.certain = true → item.2 = true)
    (result : Option Band) (accepted : resolve reg index (actual.map Prod.fst) = .ok result) :
    RecordLedger.latest reg (env.eval index) (history env actual) =
      result.map (fun band ↦ band.at env) := by
  induction actual with
  | nil =>
      have eq : none = result := Except.ok.inj accepted
      rw [← eq]
      rfl
  | cons item rest ih =>
      obtain ⟨e, taken⟩ := item
      have tail := ih (fun item hi ↦ known item (by simp [hi]))
      by_cases register : e.reg = reg
      · cases hc : compare e.index index with
        | same law =>
            by_cases certain : e.certain = true
            · have active : taken = true := known (e, taken) (by simp) certain
              have eq : some e.band = result := by
                simpa [resolve, register, hc, certain] using! accepted
              rw [← eq]
              simp [history, writes, active, RecordLedger.latest, RecordLedger.sameKey,
                register, Environment.eval, law]
            · simp [resolve, register, hc, certain] at accepted
        | apart law =>
            have next : resolve reg index (rest.map Prod.fst) = .ok result := by
              simpa [resolve, register, hc] using! accepted
            have different : env.eval e.index ≠ env.eval index := law _ _
            cases taken <;>
              simpa [history, writes, RecordLedger.latest, RecordLedger.sameKey,
                register, different] using! tail next
        | unknown => simp [resolve, register, hc] at accepted
      · have next : resolve reg index (rest.map Prod.fst) = .ok result := by
          simpa [resolve, register] using! accepted
        cases taken <;>
          simpa [history, writes, RecordLedger.latest, RecordLedger.sameKey,
            register] using! tail next

theorem selector (env : Environment) (reg : CReg) (index : IdxExpr)
    (actual : List (Entry × Bool)) (initial : ExecutionSimulation.Records)
    (known : ∀ item ∈ actual, item.1.certain = true → item.2 = true)
    (band : Band) (accepted : resolve reg index (actual.map Prod.fst) = .ok (some band)) :
    (RecordLedger.apply (history env actual) initial).lookup reg (env.eval index) =
      some (band.at env) := by
  rw [RecordLedger.lookup, sound env reg index actual known (some band) accepted]
  rfl

#verify_clean offset_eval
#verify_clean compare
#verify_clean sound
#verify_clean selector

end FormalRV.Compile.SymbolicRecordLookup
