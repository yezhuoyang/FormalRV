import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalCoverage
import FormalRV.Compile.FileCertificate.FileFuel
import FormalRV.Examples.CompilerExport.RotationContextFixture

/-! Symbolic rotations inside the accepted compiler-context induction. The fixture comes
from the OCaml compiler and includes nonzero local workspace starts, a runtime guard and a
continuation measurement. The construction is uniform in exponent and interpreter fuel. -/
namespace FormalRV.CompilerExportTests.RotationContext

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix RotationContextFixture
open HierarchicalLowering
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def cfg : LocalLowering.Config := { code := target.codes[0] }
def body := source.progBody.getD .nop
def result := (lower cfg {} body).toOption.getD ⟨{}, .local ⟨{}, []⟩⟩
def environment (e : Nat) : Environment := { vars := [("e", e)] }

theorem lowered : lower cfg {} body = .ok result := rfl

theorem header (e : Nat) : LocalLowering.InputHeader cfg source (environment e) := by
  refine ⟨by decide +kernel, rfl, ?_, by decide, by decide, by decide, ?_, rfl, rfl⟩
  · intro name member
    have same : name = "e" := List.mem_singleton.mp member
    subst name
    rfl
  · change ValidationTraversal.codeSelectionMatches "surface" 1 cfg.code = true
    decide +kernel

theorem entry (e : Nat) : LocalLowering.Invariant cfg (environment e)
    (CheckedExecution.sourceContext (environment e)) {}
    (DynamicFileStructure.initialCursor (environment e)) := by
  refine ⟨⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordComposition.Tracks.empty _ _, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · funext name
    by_cases same : name = "e"
    · simp [CheckedExecution.sourceContext, environment, List.lookup, same]
    · have different : (name == "e") = false := beq_eq_false_iff_ne.mpr same
      simp [CheckedExecution.sourceContext, environment, List.lookup, same, Ne.symm, different]
  · intro wire; rfl
  · intro pair member; simp [DynamicFileStructure.initialCursor] at member
  · intro pair member; simp [environment] at member
  · intro pair member; simp [environment] at member
  · intro pair member; simp [environment] at member
  · intro serial equal
    have length := congrArg String.length equal
    simp [cfg, String.length_append] at length
    change 15 + serial.repr.length = 14 at length
    omega

instance (op : LocalLowering.Op) (env : Environment) :
    Decidable (LocalLowering.OperandConditions cfg env op) :=
  by cases op <;> dsimp [LocalLowering.OperandConditions, LocalLowering.LocalConditions]
     all_goals infer_instance

theorem operands (e : Nat) : ∀ item ∈ result.output.items,
    LocalLowering.OperandConditions cfg (environment e) item.op := by
  have checked : result.output.items.all
      (fun item ↦ decide (LocalLowering.OperandConditions cfg (environment e) item.op)) = true := by
    change result.output.items.all
      (fun item ↦ decide (LocalLowering.OperandConditions cfg (environment 0) item.op)) = true
    decide +kernel
  exact fun item member ↦ of_decide_eq_true (List.all_eq_true.mp checked item member)

theorem data_within (e : Nat) :
    LocalLowering.DataWithin 1 (CheckedExecution.sourceContext (environment e)) body := by
  intro factor member isData
  simp [LocalLowering.operands, body, source] at member
  rcases member with rfl | rfl | rfl
  all_goals first | exact ⟨0, rfl, by decide⟩ | cases isData

def generated := result.file cfg source (.lit 1)

noncomputable def constructed (e fuel : Nat) :
    FileReceipt cfg (environment e) source (.lit 1) result fuel :=
  file_correct cfg (environment e) source body (.lit 1) result fuel (header e) rfl rfl rfl
    lowered (entry e) (operands e) (data_within e) rfl rfl rfl

theorem actual_bands (e : Nat) : (GuardedTargetExecution.expand target.gadgets 32 8
    (CheckedExecution.targetContext (environment e)) target.body.spine).map
      (fun tree ↦ DynamicFileScope.collect (GuardedTargetExecution.atoms tree)) =
        .ok (DynamicFileScope.collect
          (GuardedTargetExecution.atoms (result.output.tree cfg (environment e)))) := rfl

theorem capacities (e : Nat) :
    (environment e).eval (generated.progAnc.getD (.lit 0)) = 12 ∧
    (environment e).eval (generated.progC.getD (.lit 0)) = 13 ∧
    (environment e).eval result.after.bindings.next = 2 := by
  change 12 = 12 ∧ 13 = 13 ∧ 2 = 2
  decide

def place : Placement := fun address _ ↦ if address.1 = "LogicData" then 0 else 1 + address.2
def inventory : List GroundFactor :=
  [("LogicData", 0, 0, .z), ("LogicalAncilla", 0, 0, .z), ("LogicalAncilla", 1, 0, .z)]
def actual (e : Fin 4) := FileQuantum.certify source target (environment e) rfl
  3 1 3 place inventory 32 8 32
theorem actual_accepted : ∀ e, (actual e).toOption.isSome = true := by decide +kernel
def certificate (e : Fin 4) := (actual e).toOption.get (actual_accepted e)

theorem source_requirements (e fuel : Nat) :
    SourceTraversal.All (SourceTraversal.LeafBounds 1 1 3) source.gadgets fuel
      (CheckedExecution.sourceContext (environment e)) body := by
  refine .seq (.atom (by trivial) ?_) (.seq (.atom (by trivial) ?_)
    (.seq (.atom (by trivial) ?_) (.seq
      (.guard (.seq (.atom (by trivial) ?_) (.atom (by trivial) ?_)))
      (.atom (by trivial) ?_))))
  all_goals exact ⟨rfl, rfl⟩

theorem virtual_layout : VirtualLayout.Valid 3 cfg.code.n place inventory := by
  constructor
  · intro a member i inside
    simp [addresses, inventory] at member
    rcases member with rfl | rfl | rfl <;> simp [place, address]
  · intro a ha b hb i hi j hj equal
    simp [addresses, inventory] at ha hb
    change i < 1 at hi
    change j < 1 at hj
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals simp [place, address] at equal ⊢ <;> omega

instance (factors : List GroundFactor) :
    Decidable (PhysicalActionRequirements.Operands cfg.code inventory factors) :=
  decidable_of_iff
    ((∀ f ∈ factors, f.2.2.1 < cfg.code.k) ∧
      (∀ a ∈ addresses factors, a ∈ addresses inventory) ∧ factors.Pairwise factorsCommute)
    ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2⟩, fun h ↦ ⟨h.logical, h.present, h.compatible⟩⟩

instance (a : TargetExecution.Action) :
    Decidable (PhysicalActionRequirements.Leaf cfg.code inventory a) := by
  cases a <;> dsimp [PhysicalActionRequirements.Leaf] <;> infer_instance

instance actionRequirementsDecidable : (t : GuardedTargetExecution.Action) →
    Decidable (PhysicalActionRequirements.All cfg.code inventory t)
  | .skip => by dsimp [PhysicalActionRequirements.All]; infer_instance
  | .atom _ => by dsimp [PhysicalActionRequirements.All]; infer_instance
  | .seq first second =>
      letI := actionRequirementsDecidable first
      letI := actionRequirementsDecidable second
      show Decidable (PhysicalActionRequirements.All cfg.code inventory first ∧
        PhysicalActionRequirements.All cfg.code inventory second) from inferInstance
  | .guard _ inside => actionRequirementsDecidable inside

theorem action_requirements (e : Nat) :
    PhysicalActionRequirements.All cfg.code inventory (result.output.tree cfg (environment e)) := by
  change PhysicalActionRequirements.All cfg.code inventory (result.output.tree cfg (environment 0))
  decide +kernel

theorem quantum_constructed (e fuel loopBudget : Nat) :
    (FileQuantum.certify source generated (environment e) rfl 3 1 3 place inventory
      loopBudget fuel result.output.budget).isOk = true := by
  apply (constructed e fuel).common_quantum_complete (header e) rfl rfl rfl rfl
    3 1 3 place inventory loopBudget
  · decide +kernel
  · exact (certificate 0).structural.rank.2
  · exact (certificate 0).structural.rank.1
  · exact source_requirements e fuel
  · exact virtual_layout
  · exact action_requirements e
  · change 1 ≤ 1; decide
  · decide
  · change "LogicData" ≠ "LogicalAncilla"; decide
  · intro i inside
    have zero : i = 0 := by omega
    subst i
    simp [environment, addresses, inventory, address]

def mutate (wrongWidth : Bool) : FormalRV.QParamQEC.Syntax.Prog → FormalRV.QParamQEC.Syntax.Prog
  | .stmt (.ppmRot spec) => .stmt (.ppmRot
      (if wrongWidth then { spec with ranc := { spec.ranc with hi := .add spec.ranc.hi (.lit 1) } }
       else { spec with rexp := .add spec.rexp (.lit 1) }))
  | .seq first second => .seq (mutate wrongWidth first) (mutate wrongWidth second)
  | .guard selectors inside => .guard selectors (mutate wrongWidth inside)
  | program => program

theorem mutations_refused : ∀ e : Fin 4, ∀ wrongWidth : Bool,
    (FileQuantum.certify source { target with body := mutate wrongWidth target.body }
      (environment e) rfl 3 1 3 place inventory 32 8 32).isOk = false := by decide +kernel

theorem correct (e : Fin 4) (budget fuel : Nat) (hb : 32 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate e).inputWidth) :
    let c := certificate e
    let start : GuardedObservation.State (Density 3) :=
      ⟨DynamicFileStructure.initialCursor (environment e),
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (FileExecution.leaf c.structural) start
    GuardedTargetExecution.denote (FileExecution.leaf c.structural) target.gadgets budget fuel
        (CheckedExecution.targetContext (environment e)) target.body start.physical =
      .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 1 3) source.gadgets fuel
        (CheckedExecution.sourceContext (environment e)) (source.progBody.getD .nop)
        ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (FileExecution.observation (dataCapacity := 1) (sourceWidth := 3)
        c.structural initial)) :=
  FileFuel.correct (certificate e) budget fuel hb hf initial outcomes ρ

#verify_clean lowered
#verify_clean header
#verify_clean entry
#verify_clean operands
#verify_clean data_within
#verify_clean constructed
#verify_clean actual_bands
#verify_clean capacities
#verify_clean actual_accepted
#verify_clean source_requirements
#verify_clean virtual_layout
#verify_clean action_requirements
#verify_clean quantum_constructed
#verify_clean mutations_refused
#verify_clean correct

end FormalRV.CompilerExportTests.RotationContext
