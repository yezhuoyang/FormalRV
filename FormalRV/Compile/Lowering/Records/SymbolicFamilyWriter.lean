import FormalRV.Compile.Lowering.Records.SymbolicSelectorRange
import FormalRV.Compile.Lowering.Records.ScopedRecordOrigins

/-!
# Symbolic selectors for a single affine loop writer

This module produces symbolic selectors for a single affine writer in a retained loop: `produce`
(with `choose`) searches the arithmetic inverse and lexical reader binders, checks re-substitution
and range containment, and returns a proof `Receipt`. The emitted band keeps the producer base and
iteration pitch (`Receipt.band`, `Receipt.range`, `Receipt.band_at`), and `Receipt.latest`,
`Receipt.lookup` and `Receipt.relocated` give the selected writer. No loop expansion, outcome
history or index-inversion proof is supplied by the caller.
-/

namespace FormalRV.Compile.SymbolicFamilySelector

open FormalRV.QParamPPM (CReg)
open FormalRV.QParamQEC.Syntax (Band)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open SymbolicSelectorRange (Bound Holds)
open RecordFamilies (Family)

structure Receipt (scope : List Bound) (family : Family) (reg : CReg) (index : IdxExpr) where
  entry : SymbolicRecordLookup.Entry
  single : family.body = [entry]
  register : entry.reg = reg
  certain : entry.certain = true
  stride : Nat
  affine : SymbolicLoopAffine.step family.binder entry.index = some stride
  chosen : IdxExpr
  identity : SymbolicLoopAffine.candidate family.binder entry.index index chosen = true
  inside : SymbolicSelectorRange.contains scope chosen family.lower family.upper = true

def choose (scope : List Bound) (family : Family) (source index : IdxExpr) :
    List IdxExpr → Option { chosen : IdxExpr //
      SymbolicLoopAffine.candidate family.binder source index chosen = true ∧
      SymbolicSelectorRange.contains scope chosen family.lower family.upper = true }
  | [] => none
  | chosen :: rest =>
      if checked : SymbolicLoopAffine.candidate family.binder source index chosen = true ∧
          SymbolicSelectorRange.contains scope chosen family.lower family.upper = true then
        some ⟨chosen, checked⟩
      else choose scope family source index rest

def produce (scope : List Bound) (family : Family) (reg : CReg) (index : IdxExpr) :
    Option (Receipt scope family reg index) := do
  match shape : family.body with
  | [entry] =>
      if register : entry.reg = reg then
        if certain : entry.certain = true then
          match affine : SymbolicLoopAffine.step family.binder entry.index with
          | none => none
          | some stride =>
              let inverse := SymbolicLoopAffine.normal (.div
                (.sub index (SymbolicLoopAffine.sample family.binder (.lit 0) entry.index))
                (.lit stride))
              let selected ← choose scope family entry.index index
                (inverse :: scope.map (fun b ↦ .var b.name))
              return ⟨entry, shape, register, certain, stride, affine,
                selected.val, selected.property.1, selected.property.2⟩
        else none
      else none
  | _ => none

def Receipt.band (receipt : Receipt scope family reg index) : Band :=
  let delta := IdxExpr.mul (.sub receipt.chosen family.lower) family.pitch
  ⟨.add family.base (.add delta
      (SymbolicLoopAffine.sample family.binder receipt.chosen receipt.entry.band.lo)),
    .add family.base (.add delta
      (SymbolicLoopAffine.sample family.binder receipt.chosen receipt.entry.band.hi))⟩

theorem Receipt.range (receipt : Receipt scope family reg index) (env : Environment)
    (valid : Holds env scope) :
    env.eval family.lower ≤ env.eval receipt.chosen ∧
      env.eval receipt.chosen < env.eval family.upper :=
  SymbolicSelectorRange.contains_sound receipt.inside env valid

theorem Receipt.band_at (receipt : Receipt scope family reg index) (env : Environment)
    (valid : Holds env scope) :
    receipt.band.at env =
      let pair := SymbolicLoopRecords.pairs (family.context env) family.entry
        (env.eval receipt.chosen - env.eval family.lower) 0
      (env.eval family.base + pair.1, env.eval family.base + pair.2) := by
  have restore : env.eval family.lower + (env.eval receipt.chosen - env.eval family.lower) =
      env.eval receipt.chosen := Nat.add_sub_of_le (receipt.range env valid).1
  simp only [band, Band.at, Environment.eval, nexpr_eval,
    SymbolicLoopAffine.sample_eval]
  simp only [SymbolicLoopRecords.pairs, Family.context, Family.entry, receipt.single,
    List.getElem?_cons_zero, Option.getD_some, ResourcePitch.band, Nat.zero_add]
  simp only [Environment.eval] at restore ⊢
  rw [restore]

theorem Receipt.latest (receipt : Receipt scope family reg index) (env : Environment)
    (valid : Holds env scope) (taken : RecordFamilies.Outcomes)
    (known : RecordFamilies.Known env (.loop family) taken) :
    RecordLedger.latest reg (env.eval index) (RecordFamilies.writes env (.loop family) taken) =
      some (receipt.band.at env) := by
  let trip := env.eval receipt.chosen - env.eval family.lower
  have range := receipt.range env valid
  have inside : trip < (family.context env).count := by
    change trip < env.eval family.upper - env.eval family.lower
    dsimp only [trip]
    omega
  have restore : env.eval family.lower + trip = env.eval receipt.chosen :=
    Nat.add_sub_of_le range.1
  have sites : family.sites = [0] := by simp [Family.sites, receipt.single, List.range_succ]
  have entry : family.entry 0 = receipt.entry := by simp [Family.entry, receipt.single]
  have active : taken trip 0 = true :=
    known 0 (by simp [sites]) (by simpa [entry] using receipt.certain) trip inside
  have selected := SymbolicLoopAffine.candidate_sound receipt.identity
    (fun name ↦ (env.vars.lookup name).getD 0) env.arrays
  change receipt.entry.index.eval
    (Core.Symbolic.Env.update _ family.binder (env.eval receipt.chosen)) _ =
      env.eval index at selected
  rw [receipt.band_at env valid, RecordFamilies.writes, RecordLedger.latest_shifted]
  suffices head : RecordLedger.latest reg (env.eval index)
      (LoopRecordSummary.executed (List.range (family.context env).count).reverse family.sites
        (SymbolicLoopRecords.cell (family.context env) family.entry taken)) =
      some (SymbolicLoopRecords.pairs (family.context env) family.entry trip 0) by
    rw [head]
    rfl
  rw [sites]
  simp only [LoopRecordSummary.executed, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply RecordLedger.unique
  · refine ⟨⟨reg, env.eval index,
      SymbolicLoopRecords.pairs (family.context env) family.entry trip 0⟩, ?_, rfl, rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨trip, List.mem_reverse.mpr (List.mem_range.mpr inside), ?_⟩
    simp [SymbolicLoopRecords.cell, active, entry, Family.context, restore,
      selected, receipt.register]
  · intro write member key
    obtain ⟨i, _, member⟩ := List.mem_flatMap.mp member
    unfold SymbolicLoopRecords.cell at member
    split at member
    · obtain rfl := List.mem_singleton.mp member
      have written := key.2
      simp only [entry, Family.context] at written
      have equal := SymbolicLoopAffine.candidate_unique receipt.affine receipt.identity
        (fun name ↦ (env.vars.lookup name).getD 0) env.arrays
        (env.eval family.lower + i) written
      change env.eval family.lower + i = env.eval receipt.chosen at equal
      have same : i = trip := by dsimp only [trip]; omega
      rw [same]
    · simp at member

theorem Receipt.lookup (receipt : Receipt scope family reg index) (env : Environment)
    (valid : Holds env scope) (actual : List RecordLedger.Write)
    (represented : RecordFamilies.Represents env (.loop family) actual)
    (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply actual caller).lookup reg (env.eval index) =
      some (receipt.band.at env) := by
  obtain ⟨taken, known, rfl⟩ := represented
  rw [RecordLedger.lookup, receipt.latest env valid taken known]
  rfl

theorem Receipt.relocated (receipt : Receipt scope family reg index) (env : Environment)
    (valid : Holds env scope) (actual : List RecordLedger.Write)
    (represented : RecordFamilies.Represents env (.loop family) actual)
    (offset : IdxExpr) (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply (actual.map (RecordLedger.shifted (env.eval offset))) caller).lookup
      reg (env.eval index) = some ((ProgramRelocation.band offset receipt.band).at env) := by
  obtain ⟨taken, known, rfl⟩ := represented
  rw [RecordLedger.lookup, RecordLedger.latest_shifted, receipt.latest env valid taken known]
  rfl

#verify_clean choose
#verify_clean produce
#verify_clean Receipt.range
#verify_clean Receipt.band_at
#verify_clean Receipt.latest
#verify_clean Receipt.lookup
#verify_clean Receipt.relocated

end FormalRV.Compile.SymbolicFamilySelector
