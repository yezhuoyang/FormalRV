import FormalRV.Examples.CompilerExport.NestedPortBoundsPlanFixture

/-! Actual three-scope T/Y+/CCZ allocation, including the third CCZ port. These controls
test bounds independently of agreement between duplicated operands and native metadata. -/
namespace FormalRV.CompilerExportTests.NativePlanPortBoundsControls
open FormalRV.Compile NativeLoweringPlan TranslationValidation
open FormalRV.QParamQEC.Syntax
open NativePlanPortBounds
open NestedPortBoundsPlanFixture (source target plans)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def root : Plan := plans[0].2
def code : CodeBlock := target.codes[0]

noncomputable def site : Frames × State := ((states [] root).find? fun (_, s) ↦
  s.depth == 2 && s.ports.length == 5).getD ([], root.step.before)

noncomputable def measurement : Plan := ((NativePlanCoverage.nodes root).find? fun p ↦
  match p.step.source with | .measP _ _ => true | _ => false).getD root

def movePort : PortExport → PortExport
  | .prepared src patch depth => .prepared src (.add patch (.lit 100)) depth
  | p => p

noncomputable def outOfBounds : Plan :=
  let s := measurement.step
  let actual : Protocol := (read s.target).getD
    (SurgeryEmission.emit code [] "" "" (.lit 0) (.lit 0) (.lit 0) (.lit 0))
  let d : CanonicalProtocolNormalization.Data :=
    { CanonicalProtocolNormalization.data actual with
      factors := actual.target.map (fun (f : LFactor) ↦
        { f with patch := .add f.patch (.lit 100) }) }
  .node { s with
    before := { s.before with ports := s.before.ports.map movePort }
    after := { s.after with ports := s.after.ports.map movePort }
    target := d.protocol.instructions.foldl NativePlanCoverage.sequence .skip } []

theorem actual_bounds : checkFile source target plans = true :=
  NestedPortBoundsPlanFixture.source_port_bounds_checked

theorem three_producer_scopes :
    stateCheck site.1 site.2 = true ∧
    NativePlanOperands.lookup (.lit 0) site.2.ports = some (.lit 0, 0) ∧
    NativePlanOperands.lookup (.lit 1) site.2.ports = some (.lit 0, 1) ∧
    NativePlanOperands.lookup (.lit 4) site.2.ports = some (.lit 2, 2) := by decide +kernel

theorem current_scope_alone_is_insufficient : stateCheck [] site.2 = false := by decide +kernel

theorem local_equations_miss_out_of_bounds :
    NativePlanCoverage.check outOfBounds = true ∧
    NativePlanMeasurements.check code target.mergedDecls outOfBounds = true ∧
    NativePlanOperands.check code "LogicData" "LogicalAncilla" plans outOfBounds = true ∧
    NativePlanAllocation.check outOfBounds = true := by decide +kernel

theorem out_of_bounds_refused :
    stateCheck site.1 outOfBounds.step.before = false := by decide +kernel

def statements : Prog → List Stmt
  | .stmt s => [s]
  | .seq a b => statements a ++ statements b
  | .forRange _ _ _ body | .guard _ body => statements body
  | _ => []

def emitted : LTarget := ((statements target.body).findSome? fun
  | .mergeOp factors _ => some factors | _ => none).getD []

def records : Band := ((statements target.body).findSome? fun
  | .extract _ (some e) => some e.edst | _ => none).getD ⟨.lit 0, .lit 0⟩

theorem addressed_parents_distinct (env : Environment) :
    env.eval (ParentCount.count [] emitted) = 3 := by
  simp [emitted, statements, target, ParentCount.count, ParentCount.first,
    ParentCount.equalIndex, Environment.eval, nexpr_eval]
  omega

theorem extraction_covers_all_three_parents (env : Environment) :
    env.eval records.hi - env.eval records.lo =
      code.d * code.stabs.length * env.eval (ParentCount.count [] emitted) := by
  rw [addressed_parents_distinct]
  simp [records, statements, target, code, Environment.eval,
    nexpr_eval]
  omega

#verify_clean actual_bounds
#verify_clean three_producer_scopes
#verify_clean current_scope_alone_is_insufficient
#verify_clean local_equations_miss_out_of_bounds
#verify_clean out_of_bounds_refused
#verify_clean addressed_parents_distinct
#verify_clean extraction_covers_all_three_parents
end FormalRV.CompilerExportTests.NativePlanPortBoundsControls
