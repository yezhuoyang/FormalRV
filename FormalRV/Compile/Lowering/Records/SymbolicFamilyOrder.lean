import FormalRV.Compile.Lowering.Records.SymbolicFamilyWriter
import FormalRV.Compile.Lowering.Records.LoopLatestWriter

/-!
# Multi-writer symbolic loop selection in iteration order

This module selects among multiple symbolic loop writers in iteration-before-body order: the
executable producer `produce` (with `search`) checks that one candidate `dominates` every possible
competing writer (`apart`, `apart_sound`, `dominates_sound`) and returns a `Receipt`. Equal
iterations use newest-first body order, and a later iteration beats every earlier body position
(`Receipt.entry`, `Receipt.latest`, `Receipt.lookup`).
-/

namespace FormalRV.Compile.SymbolicFamilyOrder

open FormalRV.Core
open FormalRV.QParamPPM (CReg)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open RecordFamilies (Family)
open SymbolicSelectorRange (Bound Holds leq leq_sound)
open SymbolicRecordLookup (Entry)

def single (family : Family) (site : Nat) : Family :=
  { family with body := [family.entry site] }

def apart (family : Family) (source index : IdxExpr) : Bool :=
  (SymbolicLoopAffine.step family.binder source).isSome &&
    (leq (.add index (.lit 1)) (SymbolicLoopAffine.sample family.binder family.lower source) ||
      leq (.add (SymbolicLoopAffine.sample family.binder (.sub family.upper (.lit 1)) source)
        (.lit 1)) index)

theorem apart_sound (checked : apart family source index = true) (env : Environment)
    (value : Nat) (lower : env.eval family.lower ≤ value) (upper : value < env.eval family.upper) :
    source.eval (Symbolic.Env.update (fun name ↦ (env.vars.lookup name).getD 0) family.binder value)
      env.arrays ≠ env.eval index := by
  obtain ⟨affine, bounds⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨stride, accepted⟩ := Option.isSome_iff_exists.mp affine
  let vars := fun name ↦ (env.vars.lookup name).getD 0
  have lowerValue := SymbolicLoopAffine.step_sound accepted vars env.arrays (env.eval family.lower)
  have upperValue := SymbolicLoopAffine.step_sound accepted vars env.arrays
    (env.eval family.upper - 1)
  have current := SymbolicLoopAffine.step_sound accepted vars env.arrays value
  have lowerMul := Nat.mul_le_mul_left stride lower
  have upperMul := Nat.mul_le_mul_left stride (show value ≤ env.eval family.upper - 1 by omega)
  have sampleLo := SymbolicLoopAffine.sample_eval family.binder family.lower source vars env.arrays
  have sampleHi := SymbolicLoopAffine.sample_eval family.binder (.sub family.upper (.lit 1))
    source vars env.arrays
  change env.eval (SymbolicLoopAffine.sample family.binder family.lower source) =
    source.eval (Symbolic.Env.update vars family.binder (env.eval family.lower))
    env.arrays at sampleLo
  change env.eval (SymbolicLoopAffine.sample family.binder (.sub family.upper (.lit 1)) source) =
    source.eval (Symbolic.Env.update vars family.binder (env.eval family.upper - 1)) env.arrays
    at sampleHi
  rw [lowerValue] at sampleLo
  rw [upperValue] at sampleHi
  intro equal
  change source.eval (Symbolic.Env.update vars family.binder value) env.arrays =
    env.eval index at equal
  rw [current] at equal
  rcases Bool.or_eq_true_iff.mp bounds with before | after
  · have ordered := leq_sound before env
    change env.eval index + 1 ≤ _ at ordered
    omega
  · have ordered := leq_sound after env
    change env.eval (SymbolicLoopAffine.sample family.binder (.sub family.upper (.lit 1)) source)
      + 1 ≤ env.eval index at ordered
    omega

def dominates (scope : List Bound) (family : Family) (reg : CReg) (index chosen : IdxExpr)
    (winner site : Nat) : Bool :=
  if (family.entry site).reg ≠ reg then true
  else if apart family (family.entry site).index index then true
  else match SymbolicFamilySelector.produce scope (single family site) reg index with
    | none => false
    | some receipt =>
        if site < winner then leq (.add receipt.chosen (.lit 1)) chosen
        else leq receipt.chosen chosen

theorem dominates_sound (checked : dominates scope family reg index chosen winner site = true)
    (env : Environment) (value : Nat) (lower : env.eval family.lower ≤ value)
    (upper : value < env.eval family.upper) (register : (family.entry site).reg = reg)
    (written : (family.entry site).index.eval
      (Symbolic.Env.update (fun name ↦ (env.vars.lookup name).getD 0) family.binder value)
      env.arrays = env.eval index) :
    value ≤ env.eval chosen ∧ (site < winner → value < env.eval chosen) := by
  unfold dominates at checked
  simp only [register, ne_eq, not_true_eq_false, ↓reduceIte] at checked
  split at checked
  · rename_i disjoint
    exact False.elim (apart_sound disjoint env value lower upper written)
  · split at checked
    · contradiction
    · rename_i receipt found
      have entry : receipt.entry = family.entry site := by
        exact List.singleton_injective receipt.single.symm
      have selected := SymbolicLoopAffine.candidate_unique receipt.affine receipt.identity
        (fun name ↦ (env.vars.lookup name).getD 0) env.arrays value
        (by simpa only [entry, single] using! written)
      change value = env.eval receipt.chosen at selected
      rw [selected]
      split at checked
      · rename_i newer
        have ordered := leq_sound checked env
        change env.eval receipt.chosen + 1 ≤ env.eval chosen at ordered
        exact ⟨by omega, fun _ ↦ by omega⟩
      · rename_i older
        exact ⟨leq_sound checked env, fun h ↦ False.elim (older h)⟩

structure Receipt (scope : List Bound) (family : Family) (reg : CReg) (index : IdxExpr) where
  site : Nat
  inside : site ∈ family.sites
  writer : SymbolicFamilySelector.Receipt scope (single family site) reg index
  checked : family.sites.all (dominates scope family reg index writer.chosen site) = true

def search (scope : List Bound) (family : Family) (reg : CReg) (index : IdxExpr) :
    (sites : List Nat) → (∀ site ∈ sites, site ∈ family.sites) →
      Option (Receipt scope family reg index)
  | [], _ => none
  | site :: rest, members =>
      match SymbolicFamilySelector.produce scope (single family site) reg index with
      | none => search scope family reg index rest (fun s member ↦ members s (by simp [member]))
      | some writer =>
          if checked : family.sites.all
              (dominates scope family reg index writer.chosen site) = true then
            some ⟨site, members site (by simp), writer, checked⟩
          else search scope family reg index rest (fun s member ↦ members s (by simp [member]))

def produce (scope : List Bound) (family : Family) (reg : CReg) (index : IdxExpr) :
    Option (Receipt scope family reg index) :=
  search scope family reg index family.sites (fun _ member ↦ member)

theorem Receipt.entry (receipt : Receipt scope family reg index) :
    receipt.writer.entry = family.entry receipt.site :=
  List.singleton_injective receipt.writer.single.symm

theorem Receipt.latest (receipt : Receipt scope family reg index) (env : Environment)
    (valid : Holds env scope) (taken : RecordFamilies.Outcomes)
    (known : RecordFamilies.Known env (.loop family) taken) :
    RecordLedger.latest reg (env.eval index) (RecordFamilies.writes env (.loop family) taken) =
      some (receipt.writer.band.at env) := by
  let trip := env.eval receipt.writer.chosen - env.eval family.lower
  have range := receipt.writer.range env valid
  change env.eval family.lower ≤ env.eval receipt.writer.chosen ∧
    env.eval receipt.writer.chosen < env.eval family.upper at range
  have inside : trip < (family.context env).count := by
    change trip < env.eval family.upper - env.eval family.lower
    dsimp only [trip]
    omega
  have restore : env.eval family.lower + trip = env.eval receipt.writer.chosen :=
    Nat.add_sub_of_le range.1
  have band : receipt.writer.band.at env =
      let pair := SymbolicLoopRecords.pairs (family.context env) family.entry trip receipt.site
      (env.eval family.base + pair.1, env.eval family.base + pair.2) := by
    rw [receipt.writer.band_at env valid]
    simp only [single, Family.context, Family.entry]
    rfl
  have earlier (i : Nat) (hi : i < (family.context env).count) (s : Nat) (hs : s ∈ family.sites)
      (before : trip < i ∨ (trip = i ∧ s < receipt.site)) :
      RecordLedger.latest reg (env.eval index)
        (SymbolicLoopRecords.cell (family.context env) family.entry taken i s) = none := by
    apply RecordLedger.absent
    intro write member key
    unfold SymbolicLoopRecords.cell at member
    split at member
    · obtain rfl := List.mem_singleton.mp member
      have hi' : env.eval family.lower + i < env.eval family.upper := by
        change i < env.eval family.upper - env.eval family.lower at hi
        omega
      have bound := dominates_sound (List.all_eq_true.mp receipt.checked s hs) env
        (env.eval family.lower + i) (by omega) hi' key.1 key.2
      rcases before with later | ⟨same, newer⟩
      · omega
      · have strict := bound.2 newer
        omega
    · simp at member
  have active : taken trip receipt.site = true := known receipt.site receipt.inside
    (by rw [← receipt.entry]; exact receipt.writer.certain) trip inside
  have identity := SymbolicLoopAffine.candidate_sound receipt.writer.identity
    (fun name ↦ (env.vars.lookup name).getD 0) env.arrays
  change receipt.writer.entry.index.eval
    (Symbolic.Env.update _ family.binder (env.eval receipt.writer.chosen)) _ = env.eval index
    at identity
  rw [receipt.entry] at identity
  have selected : RecordLedger.latest reg (env.eval index)
      (SymbolicLoopRecords.cell (family.context env) family.entry taken trip receipt.site) =
      some (SymbolicLoopRecords.pairs (family.context env) family.entry trip receipt.site) := by
    have register : (family.entry receipt.site).reg = reg := receipt.entry ▸ receipt.writer.register
    simp [SymbolicLoopRecords.cell, active, RecordLedger.latest, RecordLedger.sameKey,
      Family.context, restore, identity, register]
  rw [band, RecordFamilies.writes, RecordLedger.latest_shifted]
  have hit := LoopLatestWriter.site reg (env.eval index) family.body.length receipt.site
    (SymbolicLoopRecords.cell (family.context env) family.entry taken trip)
    (List.mem_range.mp receipt.inside) _ selected
    (fun s newer ↦ earlier trip inside s
      (List.mem_range.mpr (newer.trans (List.mem_range.mp receipt.inside))) (Or.inr ⟨rfl, newer⟩))
  have outer := LoopLatestWriter.iteration reg (env.eval index) (family.context env).count trip
    (fun i ↦ family.sites.flatMap
      (SymbolicLoopRecords.cell (family.context env) family.entry taken i)) inside _ hit
    (fun i hi later ↦ LoopLatestWriter.absent_rows reg (env.eval index) family.sites _
      (fun s hs ↦ earlier i hi s hs (Or.inl later)))
  change (RecordLedger.latest reg (env.eval index) _).map _ = _
  simp only [LoopRecordSummary.executed]
  rw [outer]
  rfl

theorem Receipt.lookup (receipt : Receipt scope family reg index) (env : Environment)
    (valid : Holds env scope) (actual : List RecordLedger.Write)
    (represented : RecordFamilies.Represents env (.loop family) actual)
    (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply actual caller).lookup reg (env.eval index) =
      some (receipt.writer.band.at env) := by
  obtain ⟨taken, known, rfl⟩ := represented
  rw [RecordLedger.lookup, receipt.latest env valid taken known]
  rfl

#verify_clean apart_sound
#verify_clean dominates_sound
#verify_clean search
#verify_clean produce
#verify_clean Receipt.entry
#verify_clean Receipt.latest
#verify_clean Receipt.lookup

end FormalRV.Compile.SymbolicFamilyOrder
