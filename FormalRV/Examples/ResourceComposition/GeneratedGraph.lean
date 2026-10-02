import FormalRV.Compile.NativeResourceGraph
import FormalRV.Examples.ResourceComposition.Recursive
import FormalRV.Examples.ResourceComposition.NestedCalls
import FormalRV.Examples.ResourceComposition.DescendingCalls
import FormalRV.Examples.GlobalCapacity.LookupNativeData
import FormalRV.Examples.GlobalCapacity.OriginalLookupNativeData
import FormalRV.Examples.ResourceComposition.GeneratedRegions

/-! The finite graph and its local contracts are built from actual native plans and QEC.
No example-specific graph edges, body allocation proofs, or rank hypotheses are supplied. -/
namespace FormalRV.Examples.ResourceComposition.GeneratedGraph
open FormalRV.Compile NativeResourceGraph NativeLoweringPlan
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def configuration (source : SourceFile) (target : File)
    (roots : List (Option String × Plan)) (code : CodeBlock) : Config :=
  ⟨source, target, roots, none, "LogicData", "LogicalAncilla", code,
    source.params ++ source.gadgets.flatMap (·.params)⟩

noncomputable def recursive := configuration Recursive.source Recursive.target Recursive.plans
  Recursive.target.codes[0]
noncomputable def nested := configuration NestedCalls.source NestedCalls.target NestedCalls.plans
  NestedCalls.target.codes[0]
noncomputable def lookup := configuration GlobalCapacity.LookupNativeData.source
  GlobalCapacity.LookupNativeData.target GlobalCapacity.LookupNativeData.plans
  (GlobalCapacity.LookupNativeData.target.codes[0]'(by decide +kernel))
noncomputable def descending := configuration DescendingCalls.source DescendingCalls.target
  DescendingCalls.plans DescendingCalls.target.codes[0]
noncomputable def originalLookup := configuration GlobalCapacity.OriginalLookupNativeData.source
  GlobalCapacity.OriginalLookupNativeData.target GlobalCapacity.OriginalLookupNativeData.plans
  (GlobalCapacity.OriginalLookupNativeData.target.codes[0]'(by decide +kernel))

theorem recursive_generated : (certify recursive).isSome = true := by decide +kernel
theorem nested_generated : (certify nested).isSome = true := by decide +kernel
theorem lookup_generated : (certify lookup).isSome = true := by decide +kernel
theorem descending_generated : (certify descending).isSome = true := by decide +kernel

theorem files_generated :
    (certifyFile recursive).isSome = true ∧ (certifyFile nested).isSome = true ∧
    (certifyFile descending).isSome = true ∧ (certifyFile lookup).isSome = true := by
  decide +kernel

noncomputable def lookupCertificate : FileCertificate lookup :=
  (certifyFile lookup).get files_generated.2.2.2

theorem original_lookup_generated : (certifyFile originalLookup).isSome = true := by decide +kernel

noncomputable def originalLookupCertificate : FileCertificate originalLookup :=
  (certifyFile originalLookup).get original_lookup_generated

def capturedCalls : Prog → Prog
  | .call name args => .call name (args.mapIdx fun i a ↦
      if i = args.length - 6 then .var "rv_ancillabase" else a)
  | .seq a b => .seq (capturedCalls a) (capturedCalls b)
  | .forRange v lo hi body => .forRange v lo hi (capturedCalls body)
  | .guard selectors body => .guard selectors (capturedCalls body)
  | other => other

theorem hidden_base_capture_rejected :
    (certifyFile { nested with target :=
      { nested.target with body := capturedCalls nested.target.body } }).isSome = false := by
  decide +kernel

noncomputable def shrinkRecursion : Plan → Plan :=
  Plan.rec (motive_1 := fun _ ↦ Plan) (motive_2 := fun _ ↦ List Plan)
    (fun s _ children ↦ .node
      { s with callee := s.callee.map fun c ↦ if c.selfRank.isSome then
          { c with widths := { c.widths with physical := .sub c.widths.physical (.lit 1) } }
        else c } children)
    [] (fun _ _ child children ↦ child :: children)

theorem recursive_width_rejected :
    (certifyFile { recursive with roots :=
      (recursive.roots.map fun (owner, p) ↦ (owner, shrinkRecursion p)) }).isSome = false := by
  decide +kernel

noncomputable def table := configuration Table.source Table.target Table.plans Table.target.codes[0]

theorem arbitrary_table_generated : (certifyFile table).isSome = true := by decide +kernel

theorem wrong_pitch_rejected :
    (certifyFile { table with roots := table.roots.map fun (owner, p) ↦
      (owner, GeneratedRegions.replacePitch p NativePlanReservations.zero) }).isSome = false := by
  decide +kernel

theorem nonmonotone_table_bound_rejected :
    (certifyFile { table with roots := table.roots.map fun (owner, p) ↦
      (owner, GeneratedRegions.replacePitch p GeneratedRegions.finalTableEntryPitch) }).isSome =
      false := by decide +kernel

#verify_clean recursive_generated
#verify_clean nested_generated
#verify_clean lookup_generated
#verify_clean descending_generated
#verify_clean files_generated
#verify_clean lookupCertificate
#verify_clean original_lookup_generated
#verify_clean originalLookupCertificate
#verify_clean hidden_base_capture_rejected
#verify_clean recursive_width_rejected
#verify_clean arbitrary_table_generated
#verify_clean wrong_pitch_rejected
#verify_clean nonmonotone_table_bound_rejected
end FormalRV.Examples.ResourceComposition.GeneratedGraph
