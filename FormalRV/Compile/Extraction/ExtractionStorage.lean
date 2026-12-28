import FormalRV.Compile.Extraction.DirectExtraction
import FormalRV.Compile.System.Protocol.SystemSurgery

/-!
# Linear source-band validation of extraction output

This module validates extraction output against the source's exact bands with a linear check
(`check`) that replaces pairwise duplicate searches. The entire operation list, including its
decoder, is checked: `range_unique`, `allocation_ssa`, `record_ssa` and `exact_counts` follow. These
theorems quantify over all code sizes, round counts, bases and instruction lists.
-/

namespace FormalRV.Compile.ExtractionStorage
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open FormalRV.QParamQEC.Syntax (CodeBlock)
set_option autoImplicit false

def check (code : CodeBlock) (env : String → Nat) (request : DirectExtraction.Request)
    (ops : List SysOp) : Bool :=
  decide (ops.flatMap (Lifetimes.allocationKeys env) = SystemSurgery.ancillaRange
    ((request.site.eanc.map (fun band ↦ band.lo.eval env)).getD 0)
    (request.rounds.eval env * code.stabs.length)) &&
  decide (ops.flatMap (fun op ↦ Protocol.recordKeys env op.writes) =
    SystemSurgery.recordRange .syndrome (request.site.edst.lo.eval env)
      (request.rounds.eval env * code.stabs.length))

theorem range_unique {α : Type} (reg : α) (base count : Nat) :
    ((List.range count).map (fun i ↦ (reg, base + i))).Nodup := by
  apply List.nodup_range.map
  intro i j same
  have equal := congrArg Prod.snd same
  exact Nat.add_left_cancel equal

theorem allocation_ssa {code : CodeBlock} {env : String → Nat}
    {request : DirectExtraction.Request} {ops : List SysOp}
    (accepted : check code env request ops = true) :
    (ops.flatMap (Lifetimes.allocationKeys env)).Nodup := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  rw [accepted.1]
  exact range_unique _ _ _

theorem record_ssa {code : CodeBlock} {env : String → Nat}
    {request : DirectExtraction.Request} {ops : List SysOp}
    (accepted : check code env request ops = true) :
    (ops.flatMap (fun op ↦ Protocol.recordKeys env op.writes)).Nodup := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  rw [accepted.2]
  exact range_unique _ _ _

theorem exact_counts {code : CodeBlock} {env : String → Nat}
    {request : DirectExtraction.Request} {ops : List SysOp}
    (accepted : check code env request ops = true) :
    (ops.flatMap (Lifetimes.allocationKeys env)).length =
        request.rounds.eval env * code.stabs.length ∧
      (ops.flatMap (fun op ↦ Protocol.recordKeys env op.writes)).length =
        request.rounds.eval env * code.stabs.length := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  rw [accepted.1, accepted.2]
  simp [SystemSurgery.ancillaRange, SystemSurgery.recordRange]

#verify_clean range_unique
#verify_clean allocation_ssa
#verify_clean record_ssa
#verify_clean exact_counts
end FormalRV.Compile.ExtractionStorage
