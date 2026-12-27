import FormalRV.Compile.Lowering.Records.SymbolicLoopRecords
import FormalRV.Compile.FileCertificate.FileFuel
import FormalRV.Compile.Source.SourceIndex
import FormalRV.Examples.CompilerExport.AffineLoopRecordsFixture

/-! Actual OCaml export of strided producer/consumer loops with a nonzero lower bound.
The symbolic summary theorem is uniform in the trip count; quantum checks use actual files. -/
namespace FormalRV.CompilerExportTests.AffineLoopRecords

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix AffineLoopRecordsFixture
open FormalRV.QEC.Parametric (IdxExpr)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def producer : IdxExpr := match source.progBody with
  | some (.app (.forRange _ _ _ (.measP _ site)) _) =>
      (SourceIndex.lower site.idx).getD (.lit 0)
  | _ => .lit 0

def consumer : IdxExpr := match source.progBody with
  | some (.app _ (.app (.forRange _ _ _ (.cond site _)) _)) =>
      (SourceIndex.lower site.idx).getD (.lit 0)
  | _ => .lit 0

theorem producer_affine : SymbolicLoopAffine.step "i" producer = some 2 := by decide +kernel

theorem consumer_candidate :
    SymbolicLoopAffine.candidate "i" producer consumer (.var "j") = true := by decide +kernel

theorem producer_all_values (vars : String → Nat) (tables : FormalRV.Symbolic.ArrEnv) (i : Nat) :
    producer.eval (Symbolic.Env.update vars "i" i) tables =
      producer.eval (Symbolic.Env.update vars "i" 0) tables + 2 * i :=
  SymbolicLoopAffine.step_sound producer_affine vars tables i

def loopContext (n : Nat) : SymbolicLoopRecords.Context :=
  ⟨"i", 1, n, 2, fun _ ↦ 0, []⟩

def exports : Nat → SymbolicRecordLookup.Entry := fun _ ↦
  ⟨.c, producer, ⟨.lit 0, .lit 2⟩, true⟩

theorem selected (n j : Nat) (inside : j < n) :
    SymbolicLoopRecords.resolve (loopContext n) [0] exports .c (3 + 2 * j) =
      .ok (some (2 * j, 2 * j + 2)) := by
  by_cases one : n = 1
  · subst n
    have zero : j = 0 := by omega
    subst j
    decide +kernel
  have nonempty : (loopContext n).count ≠ 0 := by change n ≠ 0; omega
  have multiple : (loopContext n).count ≠ 1 := one
  have support : SymbolicLoopRecords.supported (loopContext n) [0] exports = true := by
    change SymbolicLoopRecords.supported (loopContext 0) [0] exports = true
    decide +kernel
  have summary : SymbolicLoopRecords.entries (loopContext n) exports =
      (fun _ ↦ ⟨.c, 3, 2⟩) := by funext s; rfl
  have paired : SymbolicLoopRecords.pairs (loopContext n) exports =
      (fun i _ ↦ (2 * i, 2 * i + 2)) := by
    funext i s
    simp [SymbolicLoopRecords.pairs, ResourcePitch.band, loopContext, exports, nexpr_eval,
      Nat.mul_comm]
  rw [SymbolicLoopRecords.resolve, ite_eq_right nonempty, ite_eq_right multiple, ite_eq_left support,
    summary, paired]
  simp [AffineLoopLookup.resolve, AffineLoopSummary.check, AffineLoopSummary.Compatible,
    AffineLoopLookup.readSites, AffineLoopLookup.readEntry, AffineLoopSummary.Entry.index,
    inside, Nat.mul_comm, loopContext, exports, Except.bind, Bind.bind]

theorem caller_lookup (n j base : Nat) (inside : j < n)
    (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply ((LoopRecordSummary.executed (List.range n).reverse [0]
      (SymbolicLoopRecords.cell (loopContext n) exports (fun _ _ ↦ true))).map
        (RecordLedger.shifted base)) caller).lookup .c (3 + 2 * j) =
      some (base + 2 * j, base + (2 * j + 2)) := by
  simpa using! SymbolicLoopRecords.lookup (loopContext n) [0] exports (fun _ _ ↦ true)
    (by intros; rfl) .c (3 + 2 * j) (some (2 * j, 2 * j + 2)) (selected n j inside) base caller

def environment (n : Nat) : Environment := { vars := [("n", n)] }
def inventory : List GroundFactor := [("LogicData", 0, 0, .z)]
def place : Placement := fun _ _ ↦ 0

def actual (n : Fin 4) := FileQuantum.certify source target (environment n) rfl
  1 1 1 place inventory 64 8 64

theorem actual_accepted : ∀ n, (actual n).toOption.isSome = true := by decide +kernel

def certificate (n : Fin 4) := (actual n).toOption.get (actual_accepted n)

theorem actual_correct (n : Fin 4) (budget fuel : Nat) (hb : 64 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate n).inputWidth) :
    let c := certificate n
    let start : GuardedObservation.State (Density 1) :=
      ⟨DynamicFileStructure.initialCursor (environment n),
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (FileExecution.leaf c.structural) start
    GuardedTargetExecution.denote (FileExecution.leaf c.structural) target.gadgets budget fuel
        (CheckedExecution.targetContext (environment n)) target.body start.physical =
      .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 1 1) source.gadgets fuel
        (CheckedExecution.sourceContext (environment n)) (source.progBody.getD .nop)
        ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (FileExecution.observation (dataCapacity := 1) (sourceWidth := 1)
        c.structural initial)) :=
  FileFuel.correct (certificate n) budget fuel hb hf initial outcomes ρ

def selectors : FormalRV.QParamQEC.Syntax.Prog → List FormalRV.QParamQEC.Syntax.Band
  | .stmt (.condFrame [.bits .cRec band _] _) => [band]
  | .seq first second => selectors first ++ selectors second
  | .forRange _ _ _ body | .guard _ body => selectors body
  | _ => []

def emittedSelector := (selectors target.body).headD ⟨.lit 0, .lit 0⟩

theorem emitted_pair (n j : Nat) :
    emittedSelector.at { environment n with vars := [("j", j + 1), ("n", n)] } =
      (2 * j, 2 * j + 2) := by
  change ((j + 1 - 1) * 2, (j + 1 - 1) * 2 + 2) = _
  simp [Nat.mul_comm]

theorem nonlinear_sampling_refused :
    SymbolicLoopAffine.step "i" (.mul (.var "i") (.var "i")) = none := by decide +kernel

def corrupt : FormalRV.QParamQEC.Syntax.Prog → FormalRV.QParamQEC.Syntax.Prog
  | .stmt (.condFrame [.bits .cRec band depth] factors) =>
      .stmt (.condFrame [.bits .cRec
        ⟨.add band.lo (.lit 2), .add band.hi (.lit 2)⟩ depth] factors)
  | .seq first second => .seq (corrupt first) (corrupt second)
  | .forRange name lo hi body => .forRange name lo hi (corrupt body)
  | .guard conditions body => .guard conditions (corrupt body)
  | body => body

def wrong (n : Fin 3) := FileQuantum.certify source {target with body := corrupt target.body}
  (environment (n.val + 1)) rfl 1 1 1 place inventory 64 8 64

theorem wrong_iteration_rejected : ∀ n, (wrong n).toOption.isSome = false := by decide +kernel

theorem empty_nonlinear_summary :
    SymbolicLoopRecords.resolve (loopContext 0) [0]
      (fun s ↦ {exports s with index := .mul (.var "i") (.var "i")}) .c 7 = .ok none := rfl

#verify_clean empty_nonlinear_summary
#verify_clean emitted_pair
#verify_clean nonlinear_sampling_refused
#verify_clean wrong_iteration_rejected
#verify_clean producer_affine
#verify_clean consumer_candidate
#verify_clean producer_all_values
#verify_clean selected
#verify_clean caller_lookup
#verify_clean actual_accepted
#verify_clean actual_correct

end FormalRV.CompilerExportTests.AffineLoopRecords
