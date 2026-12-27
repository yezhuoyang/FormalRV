import FormalRV.Compile.Lowering.Walk.GuardLowering
import FormalRV.Compile.Target.TargetContinuation
import FormalRV.Examples.CompilerExport.ArtifactFixtures

/-! Real OCaml guarded-preparation source, with a post-guard preparation and measurement.
All intermediate compiler contexts and both guard exits are constructed by the lowering proofs. -/
namespace FormalRV.CompilerExportTests.ConstructedGuard

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation LocalLowering
open FormalRV.CompilerArtifactTests.GuardedPreparation (source target)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def cfg : Config := { code := target.codes[0] }
def ctx := CheckedExecution.sourceContext ({} : Environment)
def first : QParamPPMAST := .measP [⟨.lit 0, .z, .q⟩] ⟨.lit 0, .c⟩
def site : CSite := ⟨.lit 0, .c⟩
def body : QParamPPMAST := .prepMagic .yState (.lit 0)
def tail : QParamPPMAST := .app (.prepMagic .tState (.lit 1))
  (.measP [⟨.lit 1, .z, .anc⟩] ⟨.lit 1, .c⟩)

theorem source_shape : source.progBody = some (.app first (.app (.cond site body) tail)) := rfl

def initial := (lower cfg {} first).toOption.getD ⟨{}, []⟩
theorem first_lowered : lower cfg {} first = .ok initial := rfl
def guarded := (GuardLowering.lower cfg initial.after site body).toOption.getD
  ⟨.lit 0, ⟨.lit 0, .lit 0⟩, ⟨{}, []⟩⟩
theorem guard_lowered : GuardLowering.lower cfg initial.after site body = .ok guarded := rfl
def finalResult := (lower cfg (guarded.after initial.after) tail).toOption.getD ⟨{}, []⟩
theorem tail_lowered : lower cfg (guarded.after initial.after) tail = .ok finalResult := rfl

theorem entry : Invariant cfg {} ctx {} (DynamicFileStructure.initialCursor {}) := by
  refine ⟨⟨⟨rfl, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordComposition.Tracks.empty _ _, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro wire; rfl
  · intro pair member; simp [DynamicFileStructure.initialCursor] at member
  · intro pair member; simp at member
  · intro pair member; simp at member
  · intro pair member; simp at member
  · intro serial equal
    have length := congrArg String.length equal
    simp [cfg, String.length_append] at length
    change 15 + serial.repr.length = 14 at length
    omega

instance (op : Op) : Decidable (LocalConditions cfg {} target.mergedDecls op) :=
  by cases op <;> unfold LocalConditions <;> infer_instance

theorem conditions : initial.Conditions cfg {} target.mergedDecls ∧
    guarded.inside.Conditions cfg {} target.mergedDecls ∧
    finalResult.Conditions cfg {} target.mergedDecls := by
  have checked : (initial.items ++ guarded.inside.items ++ finalResult.items).all
      (fun item ↦ decide (LocalConditions cfg {} target.mergedDecls item.op)) = true :=
    by decide +kernel
  simp only [List.all_append, Bool.and_eq_true] at checked
  exact ⟨fun item member ↦ of_decide_eq_true (List.all_eq_true.mp checked.1.1 item member),
    fun item member ↦ of_decide_eq_true (List.all_eq_true.mp checked.1.2 item member),
    fun item member ↦ of_decide_eq_true (List.all_eq_true.mp checked.2 item member)⟩

noncomputable def firstReceipt (fuel : Nat) := lower_correct cfg {} ctx target.mergedDecls
  source.gadgets fuel {} first [DynamicFileStructure.initialCursor {}] initial
  (by decide) (by decide) first_lowered conditions.1 (by
    intro c member; rcases List.mem_singleton.mp member with rfl; exact entry)

theorem joined_lowered : GuardLowering.lowerThen cfg initial.after site body tail =
    .ok (guarded, finalResult) := rfl

noncomputable def joinedReceipt (fuel : Nat) := GuardLowering.correct_then cfg {} ctx
  target.mergedDecls source.gadgets fuel initial.after site body tail (firstReceipt fuel).after
  (guarded, finalResult) (by decide) (by decide) joined_lowered conditions.2.1 conditions.2.2
  (firstReceipt fuel).invariant

noncomputable def source_derivation (fuel : Nat) := SourceComposition.Derivation.seq
  (firstReceipt fuel).derivation (joinedReceipt fuel).sourceProof

def generated := FormalRV.QParamQEC.Syntax.Prog.seq (initial.program cfg)
  (.seq (guarded.program cfg) (finalResult.program cfg))

noncomputable def target_derivation (fuel : Nat) :=
  TargetContinuation.append (LocalLowering.target_derivation cfg {} target.gadgets fuel initial)
    (GuardLowering.then_target_derivation cfg {} target.gadgets fuel (guarded, finalResult))

def tree := TargetContinuation.attach (GuardedTargetExecution.sequence (initial.actions cfg {}))
  (TargetContinuation.attach (.seq (guarded.branch cfg {}) .skip)
    (GuardedTargetExecution.sequence (finalResult.actions cfg {})))

theorem emitted_expands (fuel : Nat) :
    GuardedTargetExecution.expand target.gadgets
      ((initial.items.length + 1) + ((guarded.inside.items.length + 2) +
        (finalResult.items.length + 1))) fuel (LocalLowering.targetContext cfg {})
      generated.spine = .ok tree := by
  simpa only [generated, FormalRV.QParamQEC.Syntax.Prog.spine, program_spine] using!
    (target_derivation fuel).expands

theorem actual_bands : (GuardedTargetExecution.expand target.gadgets 32 8
    (CheckedExecution.targetContext {}) target.body.spine).map
      (fun tree ↦ DynamicFileScope.collect (GuardedTargetExecution.atoms tree)) =
        .ok (DynamicFileScope.collect (GuardedTargetExecution.atoms tree)) := rfl

theorem reserved_continuation :
    ({} : Environment).eval (guarded.after initial.after).bindings.next = 1 ∧
    ({} : Environment).eval finalResult.after.bindings.next = 2 := by decide +kernel

theorem guarded_port_refused :
    SymbolicPorts.resolve (.lit 0) (guarded.after initial.after).bindings.ports = .error () := rfl

theorem earlier_record_preserved :
    SymbolicRecordLookup.resolve .c (.lit 0) (guarded.after initial.after).bindings.records =
      .ok (some ⟨.sub (.add (.lit 0) (.lit 2)) (.lit 2), .add (.lit 0) (.lit 2)⟩) := rfl

def recordGuard := (GuardLowering.lower cfg initial.after site first).toOption.getD
  ⟨.lit 0, ⟨.lit 0, .lit 0⟩, ⟨{}, []⟩⟩

theorem guarded_write_lowered :
    GuardLowering.lower cfg initial.after site first = .ok recordGuard := rfl

theorem selector_resolved_before_body : recordGuard.band.at {} = (0, 2) ∧
    ({} : Environment).eval recordGuard.inside.after.record = 4 := by decide +kernel

theorem uncertain_record_refused : SymbolicRecordLookup.resolve .c (.lit 0)
    (recordGuard.after initial.after).bindings.records = .error () := rfl

#verify_clean source_shape
#verify_clean first_lowered
#verify_clean guard_lowered
#verify_clean tail_lowered
#verify_clean entry
#verify_clean conditions
#verify_clean firstReceipt
#verify_clean joined_lowered
#verify_clean joinedReceipt
#verify_clean source_derivation
#verify_clean target_derivation
#verify_clean emitted_expands
#verify_clean actual_bands
#verify_clean reserved_continuation
#verify_clean guarded_port_refused
#verify_clean earlier_record_preserved
#verify_clean guarded_write_lowered
#verify_clean selector_resolved_before_body
#verify_clean uncertain_record_refused

end FormalRV.CompilerExportTests.ConstructedGuard
