import FormalRV.Compile.Lowering.Loops.LoopBodyReentry
import FormalRV.Compile.Source.SourceScope
import FormalRV.Examples.CompilerExport.MixedLoopRecordsCore

/-! The actual MixedLoopRecords prefix writes m[0] and then c[3]. The second write must not
invalidate the first binding merely because it prepends another allocated pair to the log. -/
namespace FormalRV.CompilerExportTests.LoopRecordReentry

open FormalRV.Compile FormalRV.QParamPPM
open GuardedPreparationCursor (Cursor)
open MixedLoopRecords (oldM oldC environment)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def before : Cursor := ({} : Cursor).write true .m 0 (0, 2)
def after : Cursor := before.write true .c 3 (2, 4)


theorem actual_prefix_bands (n : Nat) :
    ((MixedLoopRecords.producerRecords MixedLoopRecordsFixture.target.body)[0]?.getD
      (⟨.lit 0, .lit 0⟩ : FormalRV.QParamQEC.Syntax.Band)).at (environment n) =
        oldM.band.at (environment n) ∧
    ((MixedLoopRecords.producerRecords MixedLoopRecordsFixture.target.body)[1]?.getD
      (⟨.lit 0, .lit 0⟩ : FormalRV.QParamQEC.Syntax.Band)).at (environment n) =
        oldC.band.at (environment n) := by
  constructor <;> rfl

theorem actual_prefix_destinations :
    (match MixedLoopRecordsFixture.source.progBody with
      | some (.app (.measP _ first) (.app (.measP _ second) _)) =>
          [(first.reg, first.idx), (second.reg, second.idx)]
      | _ => []) = [(.m, .lit 0), (.c, .lit 3)] := rfl

#verify_clean actual_prefix_bands
#verify_clean actual_prefix_destinations
def exactLogTracking (env : TranslationValidation.Environment)
    (entries : List SymbolicRecordLookup.Entry) (cursor : Cursor) : Prop :=
  ∃ actual initial, actual.map Prod.fst = entries ∧
    (∀ item ∈ actual, item.1.certain = true → item.2 = true) ∧
    cursor.records = RecordLedger.apply (SymbolicRecordLookup.history env actual) initial

theorem exact_log_obstruction : ¬ exactLogTracking (environment 0) [oldM] after := by
  intro tracked
  obtain ⟨actual, initial, shape, known, ledger⟩ := tracked
  cases actual with
  | nil => simp at shape
  | cons head tail =>
      have shape := List.cons.inj shape
      have empty : tail = [] := List.map_eq_nil_iff.mp shape.2
      subst tail
      obtain ⟨entry, taken⟩ := head
      have equal : entry = oldM := shape.1
      subst entry
      have yes : taken = true := known (oldM, taken) (by simp) rfl
      subst taken
      have first := congrArg (fun r : ExecutionSimulation.Records ↦ r.used.head?) ledger
      change some (2, 4) = some (0, 2) at first
      cases first

theorem before_tracked (n : Nat) : RecordComposition.Tracks (environment n) [oldM] before :=
  (RecordComposition.Tracks.empty (environment n) ({} : Cursor)).write _ _ _ oldM true (by simp)

def effects := SourceEffects.body (fun _ ↦ SourceEffects.Flags.top) MixedLoopRecords.producerBody

theorem effects_checked : effects = SourceEffects.Flags.write .c := rfl

theorem preserved : SourceEffects.Keeps effects before.matching after.matching := by
  refine ⟨rfl, rfl, fun _ ↦ rfl, ?_, ?_⟩
  · intro reg absent
    cases reg with
    | c => simp [effects_checked, SourceEffects.Flags.write, SourceEffects.Flags.record] at absent
    | m => rfl
  · intro impossible _
    simp [effects_checked, SourceEffects.Flags.write] at impossible

theorem reentered (n : Nat) : RecordComposition.Tracks (environment n) [oldM] after := by
  exact EffectLoopEntry.reenter_records (environment n) effects [oldM] before after
    preserved (before_tracked n)

theorem old_value_selected (n : Nat) : after.records.lookup .m 0 = some (0, 2) :=
  RecordComposition.selector (environment n) [oldM] after (reentered n) .m (.lit 0)
    oldM.band rfl

theorem allocation_log_preserved : after.records.used = [(2, 4), (0, 2)] := rfl

theorem allocation_ceiling : ∀ pair ∈ after.records.used, pair.2 ≤ 4 := by decide +kernel

theorem written_namespace_refused : SymbolicRecordLookup.resolve .m (.lit 0)
    [EffectLoopEntry.record (SourceEffects.Flags.write .m) oldM] = .error () := rfl

#verify_clean exact_log_obstruction
#verify_clean before_tracked
#verify_clean effects_checked
#verify_clean preserved
#verify_clean reentered
#verify_clean old_value_selected
#verify_clean allocation_log_preserved
#verify_clean allocation_ceiling
#verify_clean written_namespace_refused


def bodyEnvironment (n i : Nat) : TranslationValidation.Environment :=
  LoopRecordHistory.iteration (environment n) MixedLoopRecords.family i

def bodyContext (n i : Nat) := CheckedExecution.sourceContext (bodyEnvironment n i)

theorem body_entry (n i : Nat) : LocalLowering.Invariant MixedLoopRecords.cfg
    (bodyEnvironment n i) (bodyContext n i) {} {} := by
  refine ⟨⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordComposition.Tracks.empty _ _, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · funext name
    exact SourceScope.scalar_lookup _ _
  · intro wire; rfl
  · intro pair member; simp at member
  · intro pair member; simp [bodyEnvironment, LoopRecordHistory.iteration, environment,
      EnvironmentTransport.bind] at member
  · intro pair member; simp [bodyEnvironment, LoopRecordHistory.iteration, environment,
      EnvironmentTransport.bind] at member
  · intro pair member; simp [bodyEnvironment, LoopRecordHistory.iteration, environment,
      EnvironmentTransport.bind] at member
  · intro serial equal
    have size := congrArg String.length equal
    simp [MixedLoopRecords.cfg, String.length_append] at size
    change 15 + serial.repr.length = 14 at size
    omega

theorem body_fresh (n i : Nat) : ChoiceSpine.Fresh (bodyEnvironment n i) := by
  intro serial
  have different (stem : String) (long : 1 < stem.length) (name : String)
      (short : name.length = 1) : stem ++ toString serial ≠ name := by
    intro equal
    have size := congrArg String.length equal
    simp only [String.length_append, short] at size
    omega
  have yi := different "rv_g" (by decide +kernel) "i" rfl
  have yn := different "rv_g" (by decide +kernel) "n" rfl
  have ni := different "rv_e" (by decide +kernel) "i" rfl
  have nn := different "rv_e" (by decide +kernel) "n" rfl
  change ([("i", 1 + i), ("n", n)].lookup (ChoiceSpine.yesName serial)).getD 0 = 0 ∧
    ([("i", 1 + i), ("n", n)].lookup (ChoiceSpine.noName serial)).getD 0 = 0
  change ChoiceSpine.yesName serial ≠ "i" at yi
  change ChoiceSpine.yesName serial ≠ "n" at yn
  change ChoiceSpine.noName serial ≠ "i" at ni
  change ChoiceSpine.noName serial ≠ "n" at nn
  simp [List.lookup,
    beq_eq_false_iff_ne.mpr yi, beq_eq_false_iff_ne.mpr yn,
    beq_eq_false_iff_ne.mpr ni, beq_eq_false_iff_ne.mpr nn]

theorem body_conditions (n i : Nat) : MixedLoopRecords.compiled.body.output.Conditions
    MixedLoopRecords.cfg (bodyEnvironment n i) MixedLoopRecordsFixture.target.mergedDecls := by
  change ∀ item ∈ [({ before := {}, op := MixedLoopRecords.bodyOperation } : LocalLowering.Item)],
    LocalLowering.LocalConditions MixedLoopRecords.cfg (bodyEnvironment n i)
      MixedLoopRecordsFixture.target.mergedDecls item.op
  intro item member
  obtain rfl := List.mem_singleton.mp member
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact List.pairwise_singleton _ _
  · intro factor member
    obtain rfl := List.mem_singleton.mp member
    change 0 < 1
    decide +kernel

/-- The exported body supplies all hypotheses of joint re-entry for every n, iteration and fuel. -/
theorem body_constructed (n i fuel : Nat) : ∃ outputs,
    SparseReplay.Derivation MixedLoopRecords.cfg.code MixedLoopRecordsFixture.target.mergedDecls
      [({} : Cursor)]
      (SourceExecution.expand MixedLoopRecordsFixture.source.gadgets fuel (bodyContext n i)
        MixedLoopRecords.producerBody)
      (DynamicPreparationMatch.spine
        (MixedLoopRecords.compiled.body.output.tree MixedLoopRecords.cfg (bodyEnvironment n i)))
      outputs ∧
    ∀ cursor ∈ outputs, HierarchicalLowering.SparseInvariant MixedLoopRecords.cfg
      (bodyEnvironment n i) (bodyContext n i)
      (LoopReentryContext.entry
        (EffectInference.effects MixedLoopRecordsFixture.source.gadgets
          MixedLoopRecords.producerBody)
        {} MixedLoopRecords.compiled.body.after) cursor := by
  obtain ⟨outputs, replay, _, restored, _⟩ := LoopBodyReentry.correct MixedLoopRecords.compiled
    (bodyEnvironment n i) (bodyContext n i) MixedLoopRecordsFixture.target.mergedDecls
    MixedLoopRecordsFixture.source.gadgets fuel [{}] (.lit 4) (by decide +kernel)
    (by decide +kernel) (body_conditions n i) (body_fresh n i) (by simp)
    (by intro cursor member; obtain rfl := List.mem_singleton.mp member
        exact ⟨Nat.le_refl 0, body_entry n i⟩)
  exact ⟨outputs, replay, restored⟩

#verify_clean body_entry
#verify_clean body_fresh
#verify_clean body_conditions
#verify_clean body_constructed
end FormalRV.CompilerExportTests.LoopRecordReentry