import FormalRV.Compile.Lowering.Scoped.Record.ScopedRecordContext

/-!
# Origin context of a relocated measurement's record write

A relocated measurement's actual record update establishes its generated origin context. This module defines
the positioned entry `positioned`, proves that pushing it keeps the context (`push`), and proves `measurement`
for a lowered measurement leaf. The `final_pair` proof accounts for natural subtraction at the lower endpoint.
-/

namespace FormalRV.Compile.ScopedRecordWrites

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Band LTarget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ScopedRecordContext (Context Tracks placed prepend)
open LocalLowering (Config State)

def positioned (offset : IdxExpr) (above depth : Nat) (entry : SymbolicRecordLookup.Entry) :
    SymbolicRecordLookup.Entry :=
  if above < depth then { entry with band := ProgramRelocation.band offset entry.band } else entry

theorem push (env : Environment) (offset : IdxExpr) (above depth : Nat) (older : Context entries)
    (records : ExecutionSimulation.Records) (tracked : Tracks env offset above older records)
    (entry : SymbolicRecordLookup.Entry) (taken : Bool)
    (known : entry.certain = true → taken = true) :
    Tracks env offset above (prepend depth [.scalar entry] older)
      (RecordLedger.apply
        (SymbolicRecordLookup.writes env (positioned offset above depth entry) taken) records) := by
  have certain : RecordFamilies.Known env (.scalar (positioned offset above depth entry))
      (fun _ _ ↦ taken) := by
    change (positioned offset above depth entry).certain = true → taken = true
    by_cases h : above < depth <;> simpa only [positioned, h, ↓reduceIte] using! known
  have pushed := tracked.push certain
  unfold Tracks
  rw [ScopedRecordContext.placed_prepend]
  by_cases h : above < depth <;>
    simpa only [List.map_cons, List.map_nil, List.singleton_append, h, ↓reduceIte,
      RecordFamilies.writes, positioned, ScopedRecordOrigins.shift] using! pushed

theorem final_pair (cfg : Config) (state : State) (target : LTarget)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (rounds : 0 < cfg.code.d) :
    (ProgramRelocation.band offset.record (LocalLowering.recordBand cfg state)).at env =
      ExecutionMatch.finalPair env (RelocatedSurgerySyntax.decoded
        (ProgramRelocation.protocol offset above
          (ScopedLeafEmission.protocol cfg state target))) := by
  rw [RelocatedSurgerySyntax.decoded, LocalLowering.framed_final_pair]
  change (env.eval offset.record + (env.eval state.record + 2 * cfg.code.d - 2),
    env.eval offset.record + (env.eval state.record + 2 * cfg.code.d)) =
      (env.eval offset.record + (env.eval state.record + 2 * cfg.code.d) - 2,
        env.eval offset.record + (env.eval state.record + 2 * cfg.code.d))
  congr 1
  omega

theorem measurement (result : ScopedLeafEmission.Result cfg caller position source)
    (older : Context caller.records) (offset : ProgramRelocation.Offsets) (above depth : Nat)
    (env : Environment) (records : ExecutionSimulation.Records)
    (tracked : Tracks env offset.record above older records) (fresh : above < depth)
    (rounds : 0 < cfg.code.d) (target : LTarget) (reg : CReg) (index : IdxExpr)
    (shape : result.op = .measure target reg index) :
    Tracks env offset.record above (ScopedRecordContext.leaf depth result older)
      (records.bind reg (env.eval index)
        (ExecutionMatch.finalPair env (RelocatedSurgerySyntax.decoded
          (ProgramRelocation.protocol offset above (ScopedLeafEmission.protocol cfg
            (ScopedRecursiveContext.entry caller position) target))))) := by
  let entry : SymbolicRecordLookup.Entry :=
    ⟨reg, index, LocalLowering.recordBand cfg (ScopedRecursiveContext.entry caller position), true⟩
  have pushed := push env offset.record above depth older records tracked entry true (by simp)
  have endpoint := final_pair cfg (ScopedRecursiveContext.entry caller position) target
    offset above env rounds
  unfold Tracks placed at pushed ⊢
  rw [ScopedRecordContext.leaf_exports, shape]
  change RecordFamilies.Tracks env
    (ScopedRecordOrigins.erase
      ((⟨.scalar entry, depth⟩ :: older.exports).map
        (ScopedRecordOrigins.move offset.record above))) _
  simpa only [prepend, List.map_cons, List.map_nil, List.singleton_append, positioned, fresh,
    ↓reduceIte, SymbolicRecordLookup.writes, Bool.true_eq, ite_true, RecordLedger.apply,
    List.foldr_cons, List.foldr_nil, entry, endpoint] using! pushed

#verify_clean push
#verify_clean final_pair
#verify_clean measurement

end FormalRV.Compile.ScopedRecordWrites
