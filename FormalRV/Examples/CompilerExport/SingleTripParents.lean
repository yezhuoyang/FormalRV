import FormalRV.Compile.Lowering.Loops.SingleTripLoop
import FormalRV.Examples.CompilerExport.ScopedLoopParents

/-! The actual imported-T/fresh-Y source now has a constructed whole-program replay and
returned context. The old masked entry rejects this body. Parameters and execution fuel are
arbitrary; the retained-loop compiler, rather than a supplied cursor history, constructs it. -/
namespace FormalRV.CompilerExportTests.SingleTripParents

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open GuardedPreparationCursor (Cursor)
open ScopedLoopParentsFixture (source target)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def cfg : LocalLowering.Config := { code := target.codes[0] }
def environment (n : Nat) : TranslationValidation.Environment := { vars := [("n", n)] }
def lead : QParamPPMAST := .prepMagic .tState (.lit 0)
def body : QParamPPMAST := match source.progBody with
  | some (.app _ (.forRange _ _ _ inside)) => inside
  | _ => .nop
def prefixAttempt := RecursiveChoice.lower cfg {} 0 lead
theorem prefix_accepted : prefixAttempt.toOption.isSome = true := by decide +kernel
def prefixResult := prefixAttempt.toOption.get prefix_accepted
def imports := prefixResult.after
def attempt := SingleTripLoop.lower cfg imports prefixResult.nextName "i" (.lit 0) (.lit 1) body
theorem accepted : attempt.isSome = true := by decide +kernel
def compiled := attempt.get accepted
def returned := compiled.close []

theorem exact_source : source.progBody = some (.app lead (.forRange "i" (.lit 0) (.lit 1) body)) :=
  rfl

theorem masked_refused : RecursiveChoice.lower cfg
    (CompiledLoopIterations.entry [] body imports imports) 0 body = .error () := by
  rfl

theorem resource_bounds (n : Nat) :
    (environment n).eval returned.bindings.next = 2 ∧
    (environment n).eval returned.physical = 43 ∧
    (environment n).eval returned.syndrome = 36 ∧
    (environment n).eval returned.record = 6 := ⟨rfl, rfl, rfl, rfl⟩

theorem initial (n : Nat) : HierarchicalLowering.SparseInvariant cfg (environment n)
    (CheckedExecution.sourceContext (environment n)) {} ({} : Cursor) := by
  refine ⟨Nat.le_refl 0, ?_⟩
  refine ⟨⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordComposition.Tracks.empty _ _, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · funext name; exact SourceScope.scalar_lookup _ _
  · intro wire; rfl
  · intro pair member; change pair ∈ ([] : List TargetExecution.Pair) at member; simp at member
  · intro pair member; simp [environment] at member
  · intro pair member; simp [environment] at member
  · intro pair member; simp [environment] at member
  · intro serial equal
    have size := congrArg String.length equal
    simp [cfg, String.length_append] at size
    change 15 + serial.repr.length = 14 at size
    omega

theorem fresh (n : Nat) : ChoiceSpine.Fresh (environment n) ∧
    ChoiceSpine.Fresh (EnvironmentTransport.bind (environment n) "i" 0) := by
  have different (stem : String) (long : 1 < stem.length) (serial : Nat) (name : String)
      (short : name.length = 1) : stem ++ toString serial ≠ name := by
    intro equal
    have size := congrArg String.length equal
    simp only [String.length_append, short] at size
    omega
  constructor <;> intro serial
  all_goals
    have yi := different "rv_g" (by decide +kernel) serial "i" rfl
    have yn := different "rv_g" (by decide +kernel) serial "n" rfl
    have ni := different "rv_e" (by decide +kernel) serial "i" rfl
    have nn := different "rv_e" (by decide +kernel) serial "n" rfl
    change ChoiceSpine.yesName serial ≠ "i" at yi
    change ChoiceSpine.yesName serial ≠ "n" at yn
    change ChoiceSpine.noName serial ≠ "i" at ni
    change ChoiceSpine.noName serial ≠ "n" at nn
    simp only [environment, EnvironmentTransport.bind,
      List.lookup, beq_eq_false_iff_ne.mpr yi, beq_eq_false_iff_ne.mpr yn,
      beq_eq_false_iff_ne.mpr ni, beq_eq_false_iff_ne.mpr nn]
    exact ⟨rfl, rfl⟩

theorem conditions (n : Nat) : compiled.body.output.Conditions cfg
    (EnvironmentTransport.bind (environment n) "i" 0) target.mergedDecls := by
  constructor
  · intro item member; obtain rfl := List.mem_singleton.mp member; trivial
  · intro item member; obtain rfl := List.mem_singleton.mp member
    refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
    · change ([("LogicalAncilla", 0, 0, .z), ("LogicalAncilla", 1, 0, .z)] :
        List TranslationValidation.GroundFactor).Pairwise TranslationValidation.factorsCommute
      decide +kernel
    · intro f present
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl <;> exact Nat.zero_lt_succ 0

def tree (n : Nat) := TargetContinuation.attach (prefixResult.output.tree cfg (environment n))
  (CompiledLoopSyntax.tree cfg (environment n) "i" compiled.lower compiled.upper
    compiled.body.output)

/-- The whole saved source has a uniform replay and exact returned context, including its prefix. -/
theorem whole_source (n fuel : Nat) : ∃ outputs,
    SparseReplay.Derivation cfg.code target.mergedDecls [({} : Cursor)]
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment n))
        (source.progBody.getD .nop))
      (DynamicPreparationMatch.spine (tree n)) outputs ∧
    ∀ c ∈ outputs, FamilySparseContext.Invariant cfg (environment n)
      (CheckedExecution.sourceContext (environment n)) returned c := by
  obtain ⟨middle, replay, invariants, histories⟩ := RecursiveChoice.correct cfg {} 0 lead
    prefixResult rfl (environment n) (CheckedExecution.sourceContext (environment n))
    target.mergedDecls [] fuel [({} : Cursor)] (by decide +kernel) (by decide +kernel)
    (by intro item member; obtain rfl := List.mem_singleton.mp member; trivial) (fresh n).1
    (by simp) (by intro c member; obtain rfl := List.mem_singleton.mp member; exact initial n)
  obtain ⟨after, retained, returnedContext⟩ := compiled.correct (environment n) [] fuel
    target.mergedDecls middle (by decide +kernel) (by decide +kernel) (conditions n) (fresh n).2
    (replay.nonempty (by simp)) invariants []
    (fun c member ↦
      FamilyCompilerContext.scalar_records (invariants c member).exact.bindings.records)
  refine ⟨after, ?_, returnedContext⟩
  have composed := SparseReplay.Derivation.seq replay retained
  rw [exact_source]
  simpa only [Option.getD_some, SourceComposition.expansion, SourceExecution.expandBody,
    tree, TargetContinuation.spine_attach] using! composed

theorem imported_port : SymbolicPorts.resolve (.lit 0) returned.bindings.ports = .ok (.lit 0) :=
  rfl

theorem fresh_port_barrier : SymbolicPorts.resolve (.lit 1) returned.bindings.ports = .error () :=
  rfl

theorem record_selector (n : Nat) : RecordFamilies.resolve (environment n) .c (.lit 0)
    returned.bindings.records = .ok (some (4, 6)) := by
  change RecordFamilies.resolve (environment 0) .c (.lit 0)
    returned.bindings.records = .ok (some (4, 6))
  decide +kernel

theorem caller_record (n : Nat) (cursor : Cursor)
    (valid : FamilySparseContext.Invariant cfg (environment n)
      (CheckedExecution.sourceContext (environment n)) returned cursor) :
    cursor.records.lookup .c 0 = some (4, 6) :=
  valid.selector .c (.lit 0) ⟨.lit 4, .lit 6⟩ (record_selector n)

theorem repeated_not_single :
    (SingleTripLoop.lower cfg imports 0 "i" (.lit 0) (.lit 2) body).isSome = false := rfl

theorem empty_not_single :
    (SingleTripLoop.lower cfg imports 0 "i" (.lit 3) (.lit 3) body).isSome = false := rfl

theorem nonzero_single :
    (SingleTripLoop.lower cfg imports 0 "i" (.lit 3) (.lit 4) body).isSome = true := by
  decide +kernel

def capturedImports : LocalLowering.State :=
  { imports with bindings.ports := [.prepared (.var "i") (.lit 0)] }

theorem captured_import_refused :
    (SingleTripLoop.lower cfg capturedImports 0 "i" (.lit 0) (.lit 1) body).isSome = false := rfl

theorem replay_accepted (n fuel : Nat) :
    (SparseReplay.certifyAll cfg.code target.mergedDecls [({} : Cursor)]
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment n))
        (source.progBody.getD .nop)) (tree n)).isSome = true := by
  obtain ⟨outputs, replay, _⟩ := whole_source n fuel
  exact replay.accepted (by simp)

def uncertainFamily : RecordFamilies.Family :=
  { CompiledLoopRecords.family "i" compiled.lower compiled.upper imports compiled.body.after with
    body := [⟨.c, .lit 0, ⟨.lit 4, .lit 6⟩, false⟩] }

theorem uncertain_record_refused : RecordFamilies.resolve (environment 0) .c (.lit 0)
    [.loop uncertainFamily, .scalar ⟨.c, .lit 0, ⟨.lit 0, .lit 2⟩, true⟩] = .error () := by
  decide +kernel

def overwrittenFamily : RecordFamilies.Family :=
  { uncertainFamily with
    body := [⟨.c, .lit 0, ⟨.lit 6, .lit 8⟩, true⟩, ⟨.c, .lit 0, ⟨.lit 4, .lit 6⟩, true⟩] }

theorem newest_constant_record : RecordFamilies.resolve (environment 0) .c (.lit 0)
    [.loop overwrittenFamily] = .ok (some (6, 8)) := by decide +kernel

theorem repeated_constant_refused : RecordFamilies.resolve (environment 0) .c (.lit 0)
    [.loop { overwrittenFamily with upper := .lit 2 }] = .error () := by decide +kernel

#verify_clean prefix_accepted
#verify_clean accepted
#verify_clean exact_source
#verify_clean masked_refused
#verify_clean resource_bounds
#verify_clean initial
#verify_clean fresh
#verify_clean conditions
#verify_clean whole_source
#verify_clean imported_port
#verify_clean fresh_port_barrier
#verify_clean record_selector
#verify_clean caller_record
#verify_clean repeated_not_single
#verify_clean empty_not_single
#verify_clean nonzero_single
#verify_clean captured_import_refused
#verify_clean replay_accepted
#verify_clean uncertain_record_refused
#verify_clean newest_constant_record
#verify_clean repeated_constant_refused

end FormalRV.CompilerExportTests.SingleTripParents
