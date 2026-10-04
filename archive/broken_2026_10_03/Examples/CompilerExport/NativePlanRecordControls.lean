import FormalRV.Compile.NativePlanRecords
import FormalRV.Examples.CompilerExport.RecordSelectionPlanFixture

/-! Actual native record publication, call returns and guarded rewrites, with mutations
that preserve the earlier operand/resource checks. -/
namespace FormalRV.CompilerExportTests.NativePlanRecordControls
open FormalRV.Compile NativeLoweringPlan
open FormalRV.QParamQEC.Syntax
open RecordSelectionPlanFixture (source target plans)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def code : CodeBlock := target.codes[0]
def root : Plan := (plans.find? (fun p ↦ p.1.isNone)).getD plans[0] |>.2

noncomputable def guardPlan : Plan := ((NativePlanCoverage.nodes root).find? fun p ↦
  match p.step.source with | .cond _ _ => true | _ => false).getD root

noncomputable def changeSelector (f : CSel → CSel) : Plan :=
  let body := match guardPlan.step.target with
    | .guard selectors body => .guard (selectors.map f) body
    | .stmt (.condFrame selectors axis) => .stmt (.condFrame (selectors.map f) axis)
    | body => body
  .node { guardPlan.step with target := body } guardPlan.children

noncomputable def changeBits (f : CReg → Band → Nat → CSel) : Plan :=
  changeSelector (fun s ↦ match s with | .bits reg b d => f reg b d | .seam => .seam)

noncomputable def producer : Plan := ((NativePlanCoverage.nodes root).find? fun p ↦
  match p.step.source with | .measP _ _ | .meas _ _ => true | _ => false).getD root

noncomputable def changeExport (f : RecordExport → RecordExport) : Plan :=
  let exports := match producer.step.after.recordExports with
    | e :: rest => f e :: rest
    | [] => []
  .node { producer.step with after := { producer.step.after with recordExports := exports } } []

noncomputable def lateGuard : Plan := ((NativePlanCoverage.nodes root).find? fun p ↦
  match p.step.source with | .cond _ (.app _ _) => true | _ => false).getD root

noncomputable def afterBodySelector : Plan :=
  let body := match lateGuard.step.target, lateGuard.step.after.recordExports with
    | .guard _ body, e :: _ => .guard [.bits .cRec e.band e.depth] body
    | body, _ => body
  .node { lateGuard.step with target := body } lateGuard.children

noncomputable def mutations : List Plan :=
  [changeBits (fun reg b d ↦ .bits reg { b with lo := .lit 0 } d),
   changeBits (fun reg b d ↦ .bits reg { b with hi := .add b.hi (.lit 1) } d),
   changeBits (fun reg b d ↦ .bits reg b (d + 1)),
   changeBits (fun _ b d ↦ .bits .cSyn b d),
   changeSelector (fun _ ↦ .bits .cRec ⟨.lit 10, .lit 12⟩ 0),
   changeExport (fun e ↦ { e with source := .add e.source (.lit 1) }),
   changeExport (fun e ↦ { e with register := .m }),
   changeExport (fun e ↦ { e with band := { e.band with lo := .lit 0 } }),
   changeExport (fun e ↦ { e with depth := e.depth + 1 }), afterBodySelector]

theorem actual_records :
    NativePlanRecords.checkFile source target plans = true := by decide +kernel

theorem previous_checks_miss_records :
    ∀ p ∈ mutations, NativePlanCoverage.check p = true ∧
      NativePlanReservations.check p = true ∧
      NativePlanMeasurements.check code target.mergedDecls p = true ∧
      NativePlanOperands.check code "LogicData" "LogicalAncilla" plans p = true := by
  decide +kernel

theorem record_errors_refused :
    ∀ p ∈ mutations, NativePlanRecords.check plans p = false := by decide +kernel

def entry : RecordExport := ⟨.lit 0, .c, false, false, none, none, ⟨.lit 4, .lit 6⟩, 0⟩

theorem optional_writer_blocks_old_record :
    NativePlanRecords.resolve .c (.lit 0)
      [{ entry with maybeWritten := true }, entry] = none := by decide +kernel

theorem different_register_preserves_record :
    NativePlanRecords.resolve .c (.lit 0)
      [{ entry with register := .m, isOpaque := true }, entry] =
        some (.bits .cRec ⟨.lit 4, .lit 6⟩ 0) := by decide +kernel

theorem loop_summary_requires_separate_inversion :
    NativePlanRecords.resolve .c (.lit 0)
      [{ entry with binder := some ("i", .lit 0, .lit 3) }, entry] = none := by decide +kernel

#verify_clean actual_records
#verify_clean previous_checks_miss_records
#verify_clean record_errors_refused
#verify_clean optional_writer_blocks_old_record
#verify_clean different_register_preserves_record
#verify_clean loop_summary_requires_separate_inversion
end FormalRV.CompilerExportTests.NativePlanRecordControls
