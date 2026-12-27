import FormalRV.Compile.Lowering.Walk.Choice.ChoiceLowering
import FormalRV.Compile.FileCertificate.FileFuel
import FormalRV.Examples.CompilerExport.ChoiceRecordsFixture

/-! An actual exported choice with old bindings, guarded overwrites in both arms, and a
continuation. Relative histories and sparse replay are constructed uniformly in the parameter
and source fuel. The semantic choice tree is used here; retained-loop decoding remains separate. -/
namespace FormalRV.CompilerExportTests.ChoiceRecords

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ChoiceRecordsFixture HierarchicalLowering
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def cfg : LocalLowering.Config := { code := target.codes[0] }
def environment (n : Nat) : Environment := { vars := [("n", n)] }
def context (n : Nat) := CheckedExecution.sourceContext (environment n)
def start (n : Nat) := DynamicFileStructure.initialCursor (environment n)
def preparation : QParamPPMAST := .prepMagic .cczState (.lit 0)
def measurement : QParamPPMAST := .measP [⟨.lit 0, .z, .q⟩] ⟨.lit 0, .c⟩
def first : QParamPPMAST := .cond ⟨.lit 0, .c⟩
  (.app (.prepMagic .yState (.lit 1)) (.measP [⟨.lit 0, .z, .q⟩] ⟨.lit 1, .c⟩))
def second : QParamPPMAST := .cond ⟨.lit 0, .c⟩
  (.app (.prepMagic .tState (.lit 2)) (.measP [⟨.lit 0, .z, .q⟩] ⟨.lit 1, .c⟩))
def ending : QParamPPMAST := .app (.cond ⟨.lit 0, .c⟩ (.frameP [⟨.lit 0, .x, .anc⟩]))
  (.app (.prepMagic .tState (.lit 3)) (.measP [⟨.lit 3, .z, .anc⟩] ⟨.lit 2, .c⟩))
def predicate : FormalRV.Shor.Program.GateLang.GPred := .isZero (.var "n")

theorem source_shape : source.progBody.getD .nop =
    .app preparation (.app measurement (.app (.ite predicate first second) ending)) := rfl

def fallback : HierarchicalLowering.Result := ⟨{}, .local ⟨{}, []⟩⟩
def prep := (lower cfg {} preparation).toOption.getD fallback
def measured := (lower cfg prep.after measurement).toOption.getD fallback
def result := (ChoiceLowering.lowerThen cfg measured.after first second ending).toOption.getD
  (⟨fallback, fallback⟩, fallback)
def joined := result.1.after measured.after

theorem prep_lowered : lower cfg {} preparation = .ok prep := rfl
theorem measure_lowered : lower cfg prep.after measurement = .ok measured := rfl
theorem choice_lowered : ChoiceLowering.lowerThen cfg measured.after first second ending =
    .ok result := rfl

theorem entry (n : Nat) : SparseInvariant cfg (environment n) (context n) {} (start n) := by
  refine ⟨by change 0 ≤ 0; omega, ?_⟩
  refine ⟨⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordComposition.Tracks.empty _ _, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · funext name
    by_cases same : name = "n"
    · simp [context, CheckedExecution.sourceContext, environment, List.lookup, same]
    · have different : (name == "n") = false := beq_eq_false_iff_ne.mpr same
      simp [context, CheckedExecution.sourceContext, environment, List.lookup, same,
        Ne.symm, different]
  · intro wire; rfl
  · intro pair member; simp [staticCursor, start, DynamicFileStructure.initialCursor] at member
  · intro pair member; simp [environment] at member
  · intro pair member; simp [environment] at member
  · intro pair member; simp [environment] at member
  · intro serial equal
    have length := congrArg String.length equal
    simp [cfg, String.length_append] at length
    change 15 + serial.repr.length = 14 at length
    omega

instance (op : LocalLowering.Op) (env : Environment) :
    Decidable (LocalLowering.LocalConditions cfg env target.mergedDecls op) := by
  cases op <;> dsimp [LocalLowering.LocalConditions]
  all_goals infer_instance

def items := prep.output.items ++ measured.output.items ++ result.1.left.output.items ++
  result.1.right.output.items ++ result.2.output.items

theorem conditions (n : Nat) : ∀ item ∈ items,
    LocalLowering.LocalConditions cfg (environment n) target.mergedDecls item.op := by
  have checked : items.all (fun item ↦ decide
      (LocalLowering.LocalConditions cfg (environment n) target.mergedDecls item.op)) = true := by
    change items.all (fun item ↦ decide
      (LocalLowering.LocalConditions cfg (environment 0) target.mergedDecls item.op)) = true
    decide +kernel
  exact fun item member ↦ of_decide_eq_true (List.all_eq_true.mp checked item member)

def tree (n : Nat) := TargetContinuation.attach (prep.output.tree cfg (environment n))
  (TargetContinuation.attach (measured.output.tree cfg (environment n))
    (TargetContinuation.attach (result.1.tree cfg (environment n)
      (predicate.eval (context n).env (context n).aenv))
      (result.2.output.tree cfg (environment n))))

/-- Old bindings and both guarded outcomes are handled by the constructor, with no branch
histories, intermediate invariants, or replay derivations supplied by the fixture. -/
theorem constructed (n fuel : Nat) : ∃ after,
    SparseReplay.Derivation cfg.code target.mergedDecls [start n]
      (SourceExecution.expand source.gadgets fuel (context n) (source.progBody.getD .nop))
      (DynamicPreparationMatch.spine (tree n)) after ∧
    (∀ c ∈ after, SparseInvariant cfg (environment n) (context n) result.2.after c) ∧
    ContextHistory.Branches (environment n) {} result.2.after [start n] after := by
  have hp : prep.summary.Conditions cfg (environment n) target.mergedDecls := by
    intro item member
    change item ∈ prep.output.items at member
    exact conditions n item (by simp [items, member])
  have hm : measured.summary.Conditions cfg (environment n) target.mergedDecls := by
    intro item member
    change item ∈ measured.output.items at member
    exact conditions n item (by simp [items, member])
  have hc : result.1.Conditions cfg (environment n) target.mergedDecls := by
    constructor
    · intro item member
      change item ∈ result.1.left.output.items at member
      exact conditions n item (by simp [items, member])
    · intro item member
      change item ∈ result.1.right.output.items at member
      exact conditions n item (by simp [items, member])
  have ht : result.2.summary.Conditions cfg (environment n) target.mergedDecls := by
    intro item member
    change item ∈ result.2.output.items at member
    exact conditions n item (by simp [items, member])
  obtain ⟨prepared, prepReplay, prepValid, prepHistory⟩ := sparse_history cfg (environment n)
    (context n) target.mergedDecls source.gadgets fuel {} preparation [start n] prep
    (by decide +kernel) (by decide +kernel) prep_lowered hp (by simp)
    (by intro c member; rcases List.mem_singleton.mp member with rfl; exact entry n)
  obtain ⟨ready, measureReplay, measureValid, measureHistory⟩ := sparse_history cfg (environment n)
    (context n) target.mergedDecls source.gadgets fuel prep.after measurement prepared measured
    (by decide +kernel) (by decide +kernel) measure_lowered hm
    (prepReplay.nonempty (by simp)) prepValid
  obtain ⟨after, choiceReplay, choiceValid, choiceHistory⟩ := ChoiceLowering.correct_then cfg
    (environment n) (context n) target.mergedDecls source.gadgets fuel measured.after predicate
    first second ending ready result (by decide +kernel) (by decide +kernel) choice_lowered hc ht
    (measureReplay.nonempty (prepReplay.nonempty (by simp))) measureValid
  refine ⟨after, ?_, choiceValid, prepHistory.trans (measureHistory.trans choiceHistory)⟩
  simpa only [source_shape, tree, TargetContinuation.spine_attach, SourceComposition.expansion,
    SourceExecution.expandBody] using!
      SparseReplay.Derivation.seq prepReplay (.seq measureReplay choiceReplay)

theorem preserved_old_bindings :
    SymbolicPorts.resolve (.lit 0) joined.bindings.ports =
      SymbolicPorts.resolve (.lit 0) measured.after.bindings.ports ∧
    SymbolicRecordLookup.resolve .c (.lit 0) joined.bindings.records =
      SymbolicRecordLookup.resolve .c (.lit 0) measured.after.bindings.records ∧
    (SymbolicPorts.resolve (.lit 0) joined.bindings.ports).isOk = true ∧
    (SymbolicRecordLookup.resolve .c (.lit 0) joined.bindings.records).isOk = true := by
  decide +kernel

theorem conditional_bindings_unavailable :
    (SymbolicPorts.resolve (.lit 1) joined.bindings.ports).isOk = false ∧
    (SymbolicPorts.resolve (.lit 2) joined.bindings.ports).isOk = false ∧
    (SymbolicRecordLookup.resolve .c (.lit 1) joined.bindings.records).isOk = false := by
  decide +kernel

theorem capacities (n : Nat) :
    (environment n).eval joined.bindings.next = 5 ∧
    (environment n).eval result.2.after.bindings.next = 6 ∧
    (environment n).eval result.2.after.physical = 12 ∧
    (environment n).eval result.2.after.record = 8 := by
  change 5 = 5 ∧ 6 = 6 ∧ 12 = 12 ∧ 8 = 8
  decide

#verify_clean source_shape
#verify_clean prep_lowered
#verify_clean measure_lowered
#verify_clean choice_lowered
#verify_clean entry
#verify_clean conditions
#verify_clean constructed
#verify_clean preserved_old_bindings
#verify_clean conditional_bindings_unavailable
#verify_clean capacities

end FormalRV.CompilerExportTests.ChoiceRecords
