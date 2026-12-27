import FormalRV.Compile.Lowering.Records.SymbolicFamilySelector

/-!
# Rebasing record families to the caller's depth

This module proves that an offset independent of a family's binder may move from its body bands (`body`) to
its base (`base`), preserving every write, including duplicate sites and arbitrary skipped outcomes (`sites`,
`entry`, `known`, `cell`, `writes`, `represents`, `tracks_head`, `tracks`). This is the semantic rebasing law
needed when a body-depth family escapes to its caller's depth.
-/

namespace FormalRV.Compile.RecordFamilyRebase

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open RecordFamilies (Family)

def row (offset : IdxExpr) (entry : SymbolicRecordLookup.Entry) : SymbolicRecordLookup.Entry :=
  { entry with band := ProgramRelocation.band offset entry.band }

def body (offset : IdxExpr) (family : Family) : Family :=
  { family with body := family.body.map (row offset) }

def base (offset : IdxExpr) (family : Family) : Family :=
  { family with base := .add offset family.base }

theorem sites (offset : IdxExpr) (family : Family) :
    (body offset family).sites = family.sites := by
  simp [Family.sites, body]

theorem entry (offset : IdxExpr) (family : Family) (s : Nat) (member : s ∈ family.sites) :
    (body offset family).entry s = row offset (family.entry s) := by
  have bound : s < family.body.length := List.mem_range.mp member
  simp [Family.entry, body, bound]

theorem known (env : Environment) (offset : IdxExpr) (family : Family)
    (taken : RecordFamilies.Outcomes) :
    RecordFamilies.Known env (.loop (body offset family)) taken ↔
      RecordFamilies.Known env (.loop (base offset family)) taken := by
  simp only [RecordFamilies.Known, sites]
  constructor <;> intro valid s member certain i inside
  · exact valid s member (by simpa [entry offset family s member, row] using! certain) i inside
  · exact valid s member (by simpa [entry offset family s member, row] using! certain) i inside

theorem cell (env : Environment) (offset : IdxExpr) (family : Family)
    (unused : IndexScope.absent family.binder offset = true)
    (taken : RecordFamilies.Outcomes) (i s : Nat) (member : s ∈ family.sites) :
    (SymbolicLoopRecords.cell ((body offset family).context env) (body offset family).entry
      taken i s).map (RecordLedger.shifted (env.eval family.base)) =
    (SymbolicLoopRecords.cell (family.context env) family.entry taken i s).map
      (RecordLedger.shifted (env.eval offset + env.eval family.base)) := by
  have independent := IndexScope.independent family.binder offset unused
    (fun name ↦ (env.vars.lookup name).getD 0) env.arrays (env.eval family.lower + i)
  simp only [SymbolicLoopRecords.cell, SymbolicLoopRecords.pairs,
    entry offset family s member, row]
  cases taken i s with
  | false => rfl
  | true =>
      simp only [body, Family.context, ResourcePitch.band, ProgramRelocation.band,
        nexpr_eval, Environment.eval] at independent ⊢
      rw [independent]
      simp [RecordLedger.shifted, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem writes (env : Environment) (offset : IdxExpr) (family : Family)
    (unused : IndexScope.absent family.binder offset = true)
    (taken : RecordFamilies.Outcomes) :
    RecordFamilies.writes env (.loop (body offset family)) taken =
      RecordFamilies.writes env (.loop (base offset family)) taken := by
  simp only [RecordFamilies.writes, LoopRecordSummary.executed, List.map_flatMap]
  change ((List.range (family.context env).count).reverse.flatMap fun i ↦
    ((body offset family).sites.flatMap fun s ↦
      (SymbolicLoopRecords.cell ((body offset family).context env) (body offset family).entry
        taken i s).map (RecordLedger.shifted (env.eval family.base)))) = _
  rw [sites]
  apply List.flatMap_congr
  intro i _
  apply List.flatMap_congr
  intro s member
  exact cell env offset family unused taken i s member

theorem represents (env : Environment) (offset : IdxExpr) (family : Family)
    (unused : IndexScope.absent family.binder offset = true) (actual : List RecordLedger.Write) :
    RecordFamilies.Represents env (.loop (body offset family)) actual ↔
      RecordFamilies.Represents env (.loop (base offset family)) actual := by
  simp only [RecordFamilies.Represents, known, writes env offset family unused]

theorem tracks_head
    (equivalent : ∀ actual, RecordFamilies.Represents env first actual →
      RecordFamilies.Represents env second actual)
    (tracked : RecordFamilies.Tracks env (first :: older) records) :
    RecordFamilies.Tracks env (second :: older) records := by
  obtain ⟨actual, initial, shape, represented, same⟩ := tracked
  cases actual with
  | nil => simp at shape
  | cons item rest =>
      obtain ⟨entry, chunk⟩ := item
      have head : entry = first := (List.cons.inj shape).1
      subst entry
      refine ⟨(second, chunk) :: rest, initial, ?_, ?_, same⟩
      · simpa only [List.map_cons] using! congrArg (second :: ·) (List.cons.inj shape).2
      · intro item member
        rcases List.mem_cons.mp member with rfl | member
        · exact equivalent chunk (represented _ List.mem_cons_self)
        · exact represented item (List.mem_cons_of_mem _ member)

theorem tracks (unused : IndexScope.absent family.binder offset = true)
    (tracked : RecordFamilies.Tracks env (.loop (body offset family) :: older) records) :
    RecordFamilies.Tracks env (.loop (base offset family) :: older) records :=
  tracks_head (fun actual ↦ (represents env offset family unused actual).mp) tracked

#verify_clean sites
#verify_clean entry
#verify_clean known
#verify_clean cell
#verify_clean writes
#verify_clean represents
#verify_clean tracks_head
#verify_clean tracks

end FormalRV.Compile.RecordFamilyRebase
