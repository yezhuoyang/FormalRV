import FormalRV.Compile.Lowering.Loops.LoopRecordFamilyHistory
import FormalRV.Compile.Lowering.Loops.LoopBodyLowering
import FormalRV.Compile.Lowering.Walk.FamilyCompilerContext
import FormalRV.Compile.Lowering.Calls.CallReturn

/-!
# Retained record-family writes from compiled loop-body histories

This module reconstructs retained family writes from the body compiler's actual branch histories: each row is
evaluated under the loop binder and translated into its allocated record slot, and the family summary has
exactly the same newest-first order, including skipped writes (`compiled_tracked`, `lookup`). `used`,
`row_bounded`, `execute_bounded` and `compiled_bounded` bound the record slots the writes use.
-/

namespace FormalRV.Compile.LoopRecordHistory

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open RecordFamilies (Family)
open ContextHistory (History)
open LoopBodyLowering (recordOutcome)

/-- Histories supplied by the checked body replay already satisfy the family shape and
outcome contracts; callers do not separately assert either correspondence. -/
theorem compiled_tracked
    (result : LoopBodyLowering.Result cfg entry serial source binder lo hi)
    (env : Environment) (base : IdxExpr) (inputs outputs : Nat → GuardedPreparationCursor.Cursor)
    (histories : Nat → History)
    (runs : ∀ i < ((result.family base).context env).count,
      ContextHistory.Relates (iteration env (result.family base) i) entry result.body.after
        (inputs i) (outputs i) (histories i))
    (before : RecordFamilies.Tracks env exports records) :
    RecordFamilies.Tracks env (.loop (result.family base) :: exports)
      (execute env (result.family base) histories
        ((result.family base).context env).count records) :=
  sequential_tracked env (result.family base) histories
    (fun i inside ↦ ChoiceContext.records_prefix (runs i inside).records)
    (fun i inside ↦ (runs i inside).valid.records) before

theorem lookup (env : Environment) (family : Family) (histories : Nat → History)
    (shape : ∀ i < (family.context env).count, family.body = (histories i).records.map Prod.fst)
    (executes : ∀ i < (family.context env).count, ∀ item ∈ (histories i).records,
      item.1.certain = true → item.2 = true)
    (reg : FormalRV.QParamPPM.CReg) (index : IdxExpr) (result : Option TargetExecution.Pair)
    (accepted : RecordFamilies.readOne env reg index (.loop family) = .ok result)
    (before : ExecutionSimulation.Records) :
    (execute env family histories (family.context env).count before).lookup reg (env.eval index) =
      result.orElse (fun _ ↦ before.lookup reg (env.eval index)) := by
  rw [execute_eq]
  exact RecordFamilies.readOne_sound env reg index (.loop family) (actual env family histories)
    ⟨_, known env family histories shape executes, actual_eq env family histories shape⟩
    result accepted before

theorem used (writes : List RecordLedger.Write) (before : ExecutionSimulation.Records) :
    (RecordLedger.apply writes before).used =
      writes.map RecordLedger.Write.pair ++ before.used := by
  induction writes with
  | nil => rfl
  | cons head tail ih =>
      simp only [RecordLedger.apply, List.foldr_cons, ExecutionSimulation.Records.bind,
        List.map_cons, List.cons_append]
      exact congrArg (head.pair :: ·) ih

/-- The body's proven record ceiling and computed pitch bound every translated write. -/
theorem row_bounded (result : LoopBodyLowering.Result cfg entry serial source binder lo hi)
    (env : Environment) (base : IdxExpr) (i : Nat)
    (inside : i < ((result.family base).context env).count)
    (related : ContextHistory.Relates (iteration env (result.family base) i) entry
      result.body.after input output history)
    (valid : HierarchicalLowering.SparseInvariant cfg (iteration env (result.family base) i)
      ctx result.body.after output) (write : RecordLedger.Write)
    (member : write ∈ row env (result.family base) i history) :
    write.pair.2 ≤ env.eval base + (i + 1) * env.eval result.record.upper := by
  obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
  have recorded : original.pair ∈ output.records.used := by
    rw [related.ledger, used]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨original, present, rfl⟩)
  have ceiling := valid.exact.recordCeiling original.pair recorded
  rw [iteration_eval] at ceiling
  have bounds := result.bounds ((result.family base).context env).vars env.arrays
    (env.eval lo + i) (by change env.eval lo ≤ env.eval lo + i; omega)
    (by change env.eval lo + i < env.eval hi; change i < env.eval hi - env.eval lo at inside; omega)
  have bounded : original.pair.2 ≤ env.eval result.record.upper := ceiling.trans bounds.2.1
  change env.eval base + i * env.eval result.record.upper + original.pair.2 ≤ _
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem execute_bounded (env : Environment) (family : Family) (histories : Nat → History)
    (count : Nat) (before : ExecutionSimulation.Records)
    (initial : ∀ pair ∈ before.used, pair.2 ≤ env.eval family.base)
    (rows : ∀ i < count, ∀ write ∈ row env family i (histories i),
      write.pair.2 ≤ env.eval family.base + (i + 1) * env.eval family.pitch) :
    ∀ pair ∈ (execute env family histories count before).used,
      pair.2 ≤ env.eval family.base + count * env.eval family.pitch := by
  induction count with
  | zero => simpa only [execute, Nat.zero_mul, Nat.add_zero] using! initial
  | succ count ih =>
      intro pair member
      rw [execute, used] at member
      rcases List.mem_append.mp member with member | member
      · obtain ⟨write, present, rfl⟩ := List.mem_map.mp member
        exact rows count (by omega) write present
      · have previous := ih (fun i inside ↦ rows i (by omega)) pair member
        have monotone := Nat.mul_le_mul_right (env.eval family.pitch) (Nat.le_succ count)
        exact previous.trans (Nat.add_le_add_left monotone _)

theorem compiled_bounded
    (result : LoopBodyLowering.Result cfg entry serial source binder lo hi)
    (env : Environment) (base : IdxExpr) (inputs outputs : Nat → GuardedPreparationCursor.Cursor)
    (contexts : Nat → FormalRV.QParamPPM.Instrument.Context) (histories : Nat → History)
    (runs : ∀ i < ((result.family base).context env).count,
      ContextHistory.Relates (iteration env (result.family base) i) entry result.body.after
        (inputs i) (outputs i) (histories i))
    (valid : ∀ i < ((result.family base).context env).count,
      HierarchicalLowering.SparseInvariant cfg (iteration env (result.family base) i)
        (contexts i) result.body.after (outputs i))
    (before : ExecutionSimulation.Records)
    (initial : ∀ pair ∈ before.used, pair.2 ≤ env.eval base) :
    ∀ pair ∈ (execute env (result.family base) histories
      ((result.family base).context env).count before).used,
      pair.2 ≤ env.eval base + ((result.family base).context env).count *
        env.eval result.record.upper :=
  execute_bounded env (result.family base) histories _ before initial
    (fun i inside write member ↦ row_bounded result env base i inside
      (runs i inside) (valid i inside) write member)

#verify_clean compiled_bounded
#verify_clean used
#verify_clean row_bounded
#verify_clean execute_bounded
#verify_clean lookup
#verify_clean compiled_tracked

end FormalRV.Compile.LoopRecordHistory