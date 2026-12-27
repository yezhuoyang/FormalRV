import FormalRV.Compile.Lowering.Walk.FamilyCompilerContext
import FormalRV.Compile.Lowering.Loops.LoopBodyLowering
import FormalRV.Compile.Lowering.Loops.LoopRecordHistory
import FormalRV.Compile.FileCertificate.DynamicFileStructure
import FormalRV.Examples.CompilerExport.MixedLoopRecordsFixture

/-! Reusable compiler-context and allocation proofs for the actual mixed-record loop. The
finite whole-file quantum regressions remain in MixedLoopRecords, which re-exports this API. -/
namespace FormalRV.CompilerExportTests.MixedLoopRecords

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation MixedLoopRecordsFixture
open FormalRV.QEC.Parametric (IdxExpr)
open GuardedPreparationCursor (Cursor)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def cfg : LocalLowering.Config := { code := target.codes[0] }

def producerBody : QParamPPMAST := match source.progBody with
  | some (.app _ (.app _ (.app (.forRange _ _ _ body) _))) => body
  | _ => .nop

def attempted := LoopBodyLowering.lower cfg {} 0 producerBody "i" (.lit 1)
  (.add (.var "n") (.lit 1))

theorem body_accepted : attempted.isSome = true := by decide +kernel

def compiled := attempted.get body_accepted

def family : RecordFamilies.Family := compiled.family (.lit 4)

theorem family_shape : family = ⟨"i", .lit 1, .add (.var "n") (.lit 1), .lit 2, .lit 4,
    [⟨.c, .add (.mul (.lit 2) (.var "i")) (.lit 1),
      ⟨.sub (.add (.lit 0) (.lit 2)) (.lit 2), .add (.lit 0) (.lit 2)⟩, true⟩]⟩ := by
  rfl

theorem computed_pitches :
    compiled.physical.upper = .lit 3 ∧ compiled.record.upper = .lit 2 ∧
    compiled.syndrome.upper = .lit 0 ∧ compiled.logical.upper = .lit 0 := by decide +kernel

def environment (n : Nat) : Environment := { vars := [("n", n)] }

def oldM : SymbolicRecordLookup.Entry := ⟨.m, .lit 0, ⟨.lit 0, .lit 2⟩, true⟩
def oldC : SymbolicRecordLookup.Entry := ⟨.c, .lit 3, ⟨.lit 2, .lit 4⟩, true⟩
def finalC : SymbolicRecordLookup.Entry :=
  ⟨.c, .lit 3, ⟨.add (.lit 4) (.mul (.var "n") (.lit 2)),
    .add (.add (.lit 4) (.mul (.var "n") (.lit 2))) (.lit 2)⟩, true⟩

def initialState : FamilyCompilerContext.State := {}
def middleState := (initialState.write oldM).write oldC
def loopState := middleState.writeFamily family
def finalState := loopState.write finalC

theorem known (n : Nat) : RecordFamilies.Known (environment n) (.loop family)
    (fun _ _ ↦ true) := by
  change ∀ s ∈ family.sites, (family.entry s).certain = true →
    ∀ i < (family.context (environment n)).count, true = true
  intros; rfl

/-- A family joins the same context as earlier and later scalar writes, for any initial
cursor satisfying the incoming invariant and every parameter value. -/
theorem context_preserved (n : Nat) (ctx : Instrument.Context) (base : IdxExpr) (input : Cursor)
    (valid : FamilyCompilerContext.Invariant (environment n) ctx base initialState input) :
    FamilyCompilerContext.Invariant (environment n) ctx base finalState
      ((FamilyCompilerContext.writeFamily
        ((input.write true .m 0 (0, 2)).write true .c 3 (2, 4))
        (environment n) family (fun _ _ ↦ true)).write true .c 3
        (finalC.band.at (environment n))) :=
  (((valid.write oldM true (by intro; rfl)).write oldC true (by intro; rfl)).writeFamily
    family (fun _ _ ↦ true) (known n)).write finalC true (by intro; rfl)

theorem newest_scalar (n : Nat) :
    RecordFamilies.resolve (environment n) .c (.lit 3) finalState.records =
      .ok (some (4 + n * 2, 4 + n * 2 + 2)) := rfl

/-- Test the unbounded summary against both empty and nonempty loop contexts. -/
theorem mixed_selectors : ∀ n : Fin 4,
    RecordFamilies.resolve (environment n) .m (.lit 0) loopState.records =
      .ok (some (0, 2)) ∧
    RecordFamilies.resolve (environment n) .c (.lit 3) loopState.records =
      .ok (some (if n.val = 0 then (2, 4) else (4, 6))) := by decide +kernel

theorem family_preserves_m (n : Nat) :
    SymbolicLoopRecords.resolve (family.context (environment n)) family.sites family.entry
      .m 0 = .ok none := by
  change (if n = 0 then .ok none else if n = 1 then .ok none else .ok none :
    Except Unit (Option TargetExecution.Pair)) = _
  split
  · rfl
  · split <;> rfl

theorem old_scalar (n : Nat) :
    RecordFamilies.resolve (environment n) .m (.lit 0) loopState.records =
      .ok (some (0, 2)) := by
  change (do
    let selected ← RecordFamilies.readOne (environment n) .m (.lit 0) (.loop family)
    match selected with
    | some pair => .ok (some pair)
    | none => RecordFamilies.resolve (environment n) .m (.lit 0) middleState.records) = _
  have zero : (environment n).eval (.lit 0) = 0 := rfl
  simp only [RecordFamilies.readOne, zero, family_preserves_m, Except.bind, Bind.bind,
    Except.pure, Pure.pure, Option.map_none]
  rfl

#verify_clean family_preserves_m
#verify_clean old_scalar
def uncertain := { family with
  body := family.body.map (fun (e : SymbolicRecordLookup.Entry) ↦ { e with certain := false }) }

theorem uncertain_barrier :
    RecordFamilies.resolve (environment 1) .c (.lit 3)
      ((middleState.writeFamily uncertain).records) = .error () := by decide +kernel

#verify_clean body_accepted
#verify_clean family_shape
#verify_clean computed_pitches
#verify_clean known
#verify_clean context_preserved
#verify_clean newest_scalar
#verify_clean mixed_selectors
#verify_clean uncertain_barrier

def bodyOperation : LocalLowering.Op :=
  (compiled.body.output.items[0]?.getD (⟨{}, .frame []⟩ : LocalLowering.Item)).op

theorem body_single : compiled.body.output.items = [⟨{}, bodyOperation⟩] := rfl

theorem body_exit : compiled.body.after = LocalLowering.next cfg {} bodyOperation := rfl

def bodyInput (n i : Nat) : Cursor :=
  DynamicFileStructure.initialCursor (LoopRecordHistory.iteration (environment n) family i)

def bodyOutput (n i : Nat) : Cursor := LocalLowering.update cfg
  (LoopRecordHistory.iteration (environment n) family i) {} bodyOperation (bodyInput n i)

theorem body_step (n i : Nat) : ContextHistory.Delta
    (LoopRecordHistory.iteration (environment n) family i) {} compiled.body.after
      (bodyInput n i) (bodyOutput n i) := by
  rw [body_exit]
  exact ContextHistory.step cfg _ {} (bodyInput n i) rfl bodyOperation

noncomputable def bodyHistory (n i : Nat) : ContextHistory.History :=
  Classical.choose (body_step n i)

theorem body_history (n i : Nat) : ContextHistory.Relates
    (LoopRecordHistory.iteration (environment n) family i) {} compiled.body.after
      (bodyInput n i) (bodyOutput n i) (bodyHistory n i) :=
  Classical.choose_spec (body_step n i)

/-- The history is obtained from the compiled body's update, rather than supplied outcome
flags. Translating and composing those updates establishes the family for every trip count. -/
theorem compiled_records (n : Nat) (caller : ExecutionSimulation.Records) :
    RecordFamilies.Tracks (environment n) [.loop family]
      (LoopRecordHistory.execute (environment n) family (bodyHistory n) n caller) := by
  exact LoopRecordHistory.compiled_tracked compiled (environment n) (.lit 4)
    (bodyInput n) (bodyOutput n) (bodyHistory n) (fun i _ ↦ body_history n i)
    (RecordFamilies.Tracks.empty _ caller)

theorem caller_record_preserved (n : Nat) (caller : ExecutionSimulation.Records) :
    (LoopRecordHistory.execute (environment n) family (bodyHistory n) n caller).lookup .m 0 =
      caller.lookup .m 0 := by
  have accepted : RecordFamilies.readOne (environment n) .m (.lit 0) (.loop family) = .ok none := by
    have zero : (environment n).eval (.lit 0) = 0 := rfl
    simp only [RecordFamilies.readOne, zero, family_preserves_m, Except.bind, Bind.bind,
      Except.pure, Pure.pure, Option.map_none]
  exact LoopRecordHistory.lookup (environment n) family (bodyHistory n)
    (fun i _ ↦ ChoiceContext.records_prefix (body_history n i).records)
    (fun i _ ↦ (body_history n i).valid.records) .m (.lit 0) none accepted caller

def returnedEntry : SymbolicRecordLookup.Entry :=
  (LoopRecordHistory.exportsAt family (.sub (.var "i") (.lit 1)))[0]?.getD
    LoopRecordHistory.fallback

def producerRecords : FormalRV.QParamQEC.Syntax.Prog → List FormalRV.QParamQEC.Syntax.Band
  | .stmt (.mergeOp _ (some spec)) => [spec.mout]
  | .seq first second => producerRecords first ++ producerRecords second
  | .forRange _ _ _ body | .guard _ body => producerRecords body
  | _ => []

def emittedProducer : FormalRV.QParamQEC.Syntax.Band :=
  (producerRecords target.body)[2]?.getD ⟨.lit 0, .lit 0⟩

theorem relocated_emission (n i : Nat) (inside : 1 ≤ i) :
    returnedEntry.band.at { environment n with vars := [("i", i), ("n", n)] } =
      emittedProducer.at { environment n with vars := [("i", i), ("n", n)] } ∧
    ({ environment n with vars := [("i", i), ("n", n)] } : Environment).eval returnedEntry.index =
      2 * i + 1 := by
  change (4 + (i - 1) * 2 + (0 + 2 - 2), 4 + (i - 1) * 2 + (0 + 2)) =
      (4 + (i - 1) * 2, 4 + (i - 1) * 2 + 2) ∧ 2 * (1 + (i - 1)) + 1 = 2 * i + 1
  constructor
  · simp
  · congr 2; omega

#verify_clean body_single
#verify_clean body_exit
#verify_clean body_step
#verify_clean body_history
#verify_clean compiled_records
#verify_clean caller_record_preserved
#verify_clean relocated_emission
theorem body_row (n i : Nat) :
    LoopRecordHistory.row (environment n) family i (bodyHistory n i) =
      [⟨.c, 2 * (1 + i) + 1, (4 + i * 2, 4 + i * 2 + 2)⟩] := by
  rw [LoopRecordHistory.row_eq _ _ _ _ (ChoiceContext.records_prefix (body_history n i).records)]
  have yes := compiled.records_known (body_history n i) (.lit 4) 0 (by decide +kernel)
    (by decide +kernel)
  have sites : family.sites = [0] := rfl
  simp only [sites, List.flatMap_cons, List.flatMap_nil, SymbolicLoopRecords.cell, yes,
    ite_true, List.append_nil, List.map_cons, List.map_nil]
  simp [RecordLedger.shifted, SymbolicLoopRecords.pairs, RecordFamilies.Family.context,
    RecordFamilies.Family.entry, family_shape, Environment.eval, environment, nexpr_eval,
    ResourcePitch.band, Symbolic.Env.update, Nat.add_assoc]

theorem loop_record_ceiling (n : Nat) (caller : ExecutionSimulation.Records)
    (bounded : ∀ pair ∈ caller.used, pair.2 ≤ 4) :
    ∀ pair ∈ (LoopRecordHistory.execute (environment n) family (bodyHistory n) n caller).used,
      pair.2 ≤ 4 + n * 2 := by
  apply LoopRecordHistory.execute_bounded _ _ _ _ _ bounded
  intro i _ write member
  rw [body_row] at member
  obtain rfl := List.mem_singleton.mp member
  change 4 + i * 2 + 2 ≤ 4 + (i + 1) * 2
  omega

#verify_clean body_row
#verify_clean loop_record_ceiling
end FormalRV.CompilerExportTests.MixedLoopRecords
