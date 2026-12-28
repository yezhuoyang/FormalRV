import FormalRV.Examples.CompilerExport.LoopGap
import FormalRV.Compile.Target.TargetComposition

/-! Uniform decoding and constructed replay for the actual retained OCaml loop artifact.
The cursor history is computed from the loop pitch, rather than supplied by a caller. -/
namespace FormalRV.CompilerExportTests.LoopGapUniform

open FormalRV.Compile FormalRV.QParamPPM LoopGapFixture LoopGap
open TranslationValidation
open FormalRV.QParamQEC.Syntax (Band)
open GuardedPreparationCursor (Cursor)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def ctx (n : Nat) := CheckedExecution.targetContext (environment n)
def sourceCtx (n i : Nat) : Instrument.Context :=
  { CheckedExecution.sourceContext (environment n) with env := [("i", i), ("n", n)] }
def protocol := ((readPrefix (target.body.spine.drop 3)).get (by decide)).1

def positive (i : Nat) : GuardedTargetExecution.Action :=
  .seq (.atom (.preparation .tState "LogicalAncilla" (i * 2, i * 2 + 1))) .skip
def negative (i : Nat) : GuardedTargetExecution.Action :=
  .seq (.atom (.preparation .yState "LogicalAncilla" (i * 2 + 1, i * 2 + 2))) .skip
def iteration (i : Nat) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range (1 - (1 - (1 - i)))).map
    (fun _ ↦ positive i)))
    (.seq (GuardedTargetExecution.sequence ((List.range (1 - (1 - (1 - (1 - i))))).map
      (fun _ ↦ negative i))) .skip)
def tail (n : Nat) : GuardedTargetExecution.Action :=
  .seq (.atom (.preparation .tState "LogicalAncilla" (n * 2, n * 2 + 1)))
    (.seq (.atom (.measurement (environment n)
      ((ctx n).frame.protocol (ctx n).logicalFamily protocol))) .skip)
def tree (n : Nat) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range n).map iteration)) (tail n)

def derivation (n : Nat) : TargetComposition.Derivation target.gadgets 32 8 (ctx n)
    target.body.spine (tree n) := by
  apply TargetComposition.Derivation.range iteration
  · intro i hi
    simp only [iteration, ctx, CheckedExecution.targetContext, environment, Environment.eval,
      nexpr_eval, List.lookup, Option.getD, Nat.zero_add, Nat.sub_zero]
    apply TargetComposition.Derivation.range (fun _ ↦ positive i)
    · intro j hj
      apply TargetComposition.Derivation.preparation (continuation := .nil)
      simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
        Band.at, ValidationTraversal.offsetBand, Environment.eval,
        nexpr_eval,
        Except.bind, Bind.bind, Except.pure, Pure.pure]
      rfl
    · apply TargetComposition.Derivation.range (fun _ ↦ negative i)
      · intro j hj
        apply TargetComposition.Derivation.preparation (continuation := .nil)
        simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
          Band.at, ValidationTraversal.offsetBand, Environment.eval,
          nexpr_eval,
          Except.bind, Bind.bind, Except.pure, Pure.pure]
        rfl
      · exact .nil
  · apply TargetComposition.Derivation.preparation (continuation := .protocol protocol .nil)
    simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix, ctx,
      CheckedExecution.targetContext, environment, Band.at, ValidationTraversal.offsetBand,
      Environment.eval,
      nexpr_eval, Except.bind, Bind.bind, Except.pure, Pure.pure]
    rfl

theorem iteration_spine (i : Nat) : DynamicPreparationMatch.spine (iteration i) =
    [.atom (.preparation (species i) "LogicalAncilla"
      (i * 2 + offset i, i * 2 + offset i + PreparationExecution.arity (species i)))] := by
  cases i with
  | zero => rfl
  | succ i =>
      have h : 1 - (i + 1) = 0 := by omega
      simp [iteration, h, positive, negative, species, offset,
        GuardedTargetExecution.sequence, DynamicPreparationMatch.spine, PreparationExecution.arity]

def expanded (n : Nat) := SourceExecution.expand source.gadgets 8
  (CheckedExecution.sourceContext (environment n)) (source.progBody.getD .nop)

theorem source_shape (n : Nat) : expanded n =
    .seq (SparsePreparationLoop.source (sourceCtx n) species (fun _ ↦ .lit 0) n)
      (.seq (.leaf (CheckedExecution.sourceContext (environment n)) (.prepMagic .tState (.lit 1)))
        (.leaf (CheckedExecution.sourceContext (environment n))
          (.measP [⟨.lit 1, .z, .anc⟩] ⟨.lit 0, .c⟩))) := by
  unfold expanded
  simp only [source, Option.getD_some, SourceExecution.expand, SourceExecution.expandBody,
    Instrument.Context.index, CheckedExecution.sourceContext, environment,
    nexpr_eval, List.lookup, Option.getD, Nat.zero_add,
    Nat.sub_zero]
  congr 2
  simp only [SparsePreparationLoop.source, List.range'_eq_map_range, List.map_map, Nat.zero_add]
  apply List.map_congr_left
  intro i hi
  by_cases h : i = 0 <;>
    simp [sourceCtx, species, h, CheckedExecution.sourceContext, environment,
      Instrument.Context.index, FormalRV.Shor.Program.GateLang.GPred.eval,
      nexpr_eval]

theorem loop_spine (n : Nat) :
    DynamicPreparationMatch.spine
      (GuardedTargetExecution.sequence ((List.range n).map iteration)) =
    DynamicPreparationMatch.spine
      (SparsePreparationLoop.target "LogicalAncilla" 0 2 offset species n) := by
  simp only [SparsePreparationLoop.target, ParametricExpansion.spine_sequence,
    List.map_map, List.range'_eq_map_range, Nat.zero_add]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  exact iteration_spine i

def history (n : Nat) := SparsePreparationLoop.history
  (DynamicFileStructure.initialCursor (environment n)) 0 2 offset species (fun _ ↦ 0) n
def finalPreparation (n : Nat) :=
  (SparsePreparationLoop.atSlot (history n) (n * 2)).prepare true .tState 1

theorem loop_constructed (n : Nat) : SparseReplay.Derivation code target.mergedDecls
    [DynamicFileStructure.initialCursor (environment n)]
    (SparsePreparationLoop.source (sourceCtx n) species (fun _ ↦ .lit 0) n)
    (DynamicPreparationMatch.spine
      (GuardedTargetExecution.sequence ((List.range n).map iteration))) [history n] := by
  rw [loop_spine]
  apply SparsePreparationLoop.constructed
  · exact Nat.le_refl 0
  · change 0 < 1; decide
  · intro i
    by_cases h : i = 0 <;> simp [offset, species, h, PreparationExecution.arity]

theorem history_bound (n : Nat) : (history n).reserved ≤ n * 2 := by
  have fits (i : Nat) : offset i + PreparationExecution.arity (species i) ≤ 2 := by
    by_cases h : i = 0 <;> simp [offset, species, h, PreparationExecution.arity]
  simpa only [Nat.zero_add] using! SparsePreparationLoop.history_bound
    (DynamicFileStructure.initialCursor (environment n)) 0 2 offset species (fun _ ↦ 0)
    (Nat.le_refl 0) fits n

theorem history_family (n : Nat) : (history n).family = "LogicalAncilla" :=
  SparsePreparationLoop.history_family _ _ _ _ _ _ _

theorem history_records (n : Nat) : (history n).records = {} := by
  change (SparsePreparationLoop.history {} 0 2 offset species (fun _ ↦ 0) n).records = {}
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem continuation_port (n : Nat) :
    (finalPreparation n).addressing.ancilla 1 = some ("LogicalAncilla", n * 2, 0) := by
  have port := GuardedPreparationCursor.true_port
    (SparsePreparationLoop.atSlot (history n) (n * 2)) .tState 1 0 (by decide)
  simpa only [Nat.add_zero, finalPreparation, SparsePreparationLoop.atSlot, history_family]
    using! port

theorem protocol_checked (n : Nat) :
    ((ctx n).frame.protocol (ctx n).logicalFamily protocol).check code target.mergedDecls
      (environment n) = true := by
  apply (Protocol.check_iff _ _ _ _).mpr
  simp [Protocol.Valid, protocol, target, LoopGap.code, ctx, CheckedExecution.targetContext,
    environment, ValidationTraversal.CallFrame.protocol, ValidationTraversal.CallFrame.target,
    ValidationTraversal.CallFrame.factor, ValidationTraversal.CallFrame.address,
    ValidationTraversal.CallFrame.classical, ValidationTraversal.offsetBand,
    Environment.eval, nexpr_eval, groundTarget, groundFactor,
    Band.at, disjoint, readPrefix, FormalRV.QParamQEC.Syntax.Prog.spine]

theorem continuation_constructed (n : Nat) : SparseReplay.Derivation code target.mergedDecls
    [history n]
    (.leaf (CheckedExecution.sourceContext (environment n)) (.prepMagic .tState (.lit 1)))
    [.atom (.preparation .tState "LogicalAncilla" (n * 2, n * 2 + 1))]
    [finalPreparation n] := by
  simpa only [history_family] using! SparsePreparationLoop.preparation code target.mergedDecls
    (history n) (CheckedExecution.sourceContext (environment n)) .tState (.lit 1)
    (n * 2) (history_bound n) (by change 0 < 1; decide)

theorem measurement_constructed (n : Nat) : SparseReplay.Derivation code target.mergedDecls
    [finalPreparation n]
    (.leaf (CheckedExecution.sourceContext (environment n))
      (.measP [⟨.lit 1, .z, .anc⟩] ⟨.lit 0, .c⟩))
    [.atom (.measurement (environment n) ((ctx n).frame.protocol (ctx n).logicalFamily protocol))]
    [(finalPreparation n).write true .c 0 (0, 2)] := by
  apply SparseReplay.Derivation.leaf
  change List.Forall₂ _ [finalPreparation n] [_]
  refine .cons (.ordinary (.measP (protocol_checked n) ?_ ?_)) .nil
  · change ExecutionMatch.groundSource code (finalPreparation n).addressing
      (CheckedExecution.sourceContext (environment n)) [⟨.lit 1, .z, .anc⟩] = _
    simp [ExecutionMatch.groundSource, ExecutionMatch.groundSourceFactor,
      Instrument.Context.site, Instrument.Context.index, CheckedExecution.sourceContext,
      environment, nexpr_eval, continuation_port,
      LoopGap.code, target, groundTarget, groundFactor, protocol, ctx,
      CheckedExecution.targetContext,
      ValidationTraversal.CallFrame.protocol, ValidationTraversal.CallFrame.target,
      ValidationTraversal.CallFrame.factor, Environment.eval,
      readPrefix, FormalRV.QParamQEC.Syntax.Prog.spine, Except.toOption]
  · change _ ∉ (history n).records.used
    rw [history_records]
    simp

theorem replay_constructed (n : Nat) : SparseReplay.Derivation code target.mergedDecls
    [DynamicFileStructure.initialCursor (environment n)] (expanded n)
    (DynamicPreparationMatch.spine (tree n))
    [(finalPreparation n).write true .c 0 (0, 2)] := by
  rw [source_shape]
  exact .seq (loop_constructed n)
    (.seq (continuation_constructed n) (measurement_constructed n))

theorem replay_accepted (n : Nat) :
    (SparseReplay.certifyAll code target.mergedDecls
      [DynamicFileStructure.initialCursor (environment n)] (expanded n) (tree n)).isSome = true :=
  (replay_constructed n).accepted (List.cons_ne_nil _ _)

#verify_clean derivation
#verify_clean iteration_spine
#verify_clean source_shape
#verify_clean loop_spine
#verify_clean loop_constructed
#verify_clean history_bound
#verify_clean history_family
#verify_clean history_records
#verify_clean continuation_port
#verify_clean protocol_checked
#verify_clean continuation_constructed
#verify_clean measurement_constructed
#verify_clean replay_constructed
#verify_clean replay_accepted

end FormalRV.CompilerExportTests.LoopGapUniform
