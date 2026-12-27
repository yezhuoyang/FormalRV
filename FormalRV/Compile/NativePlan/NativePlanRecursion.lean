import FormalRV.Compile.NativePlan.NativePlanPortBounds
import FormalRV.Compile.Admission.ReportedSourceConstruction
import FormalRV.Compile.Admission.ReportedSourceMultiplicity

/-!
# Native recurrences tied to their source bodies

This module connects each exported recurrence to its source body. `selfBody` keeps all control and self edges
of a body (`selfBody_expand`), and a `Certificate`, built by `generate`, bounds the immediate self-call visits
by the reported child count (`Certificate.immediate`) and shows that the body is ready when decreasing self
edges are handled and ordinary calls are delegated to their separate pass (`Certificate.body_ready`).
`callCheck` and `checkFile` check the reports of a file (`every_call`, `ordinary_decreases`,
`self_classified`). Other gadget calls are leaves of this self-recursion analysis; their resource summaries
are checked by `NativePlanCalls`. No quantum history or witness expansion is required.
-/

namespace FormalRV.Compile.NativePlanRecursion
open FormalRV.QParamQEC.Syntax NativeLoweringPlan
open FormalRV.QParamPPM Instrument
open RecursiveResourceCheck (Report)

/-- Keep all control and self edges; ordinary calls belong to the separate call-summary pass. -/
def selfBody (name : String) : QParamPPMAST → QParamPPMAST
  | .call callee args placement => if callee = name then .call callee args placement else .nop
  | .app a b => .app (selfBody name a) (selfBody name b)
  | .ite p a b => .ite p (selfBody name a) (selfBody name b)
  | .cond s b => .cond s (selfBody name b)
  | .condNot s b => .condNot s (selfBody name b)
  | .embed o b => .embed o (selfBody name b)
  | .forRange v lo hi b => .forRange v lo hi (selfBody name b)
  | .forRangeH v lo hi b => .forRangeH v lo hi (selfBody name b)
  | .forRangeDown v hi b => .forRangeDown v hi (selfBody name b)
  | other => other

theorem selfBody_expand (name : String) (body : QParamPPMAST)
    (calls : SourceExecution.CallExpansion) (ctx : Context) :
    SourceExecution.expandBody calls ctx (selfBody name body) =
      SourceExecution.expandBody
        (fun env callee args placement ↦ if callee = name then calls env callee args placement
          else .skip) ctx body := by
  induction body generalizing ctx <;>
    simp_all [selfBody, SourceExecution.expandBody]
  split <;> simp_all [SourceExecution.expandBody]

structure Certificate (source : SourceFile) (report : Report) where
  multiplicity : ReportedSourceMultiplicity.Certificate source.gadgets report
  admitted : ReportedSourceConstruction.Admitted report false
    (selfBody report.name multiplicity.gadget.body)

def generate (source : SourceFile) (report : Report) : Option (Certificate source report) := do
  let multiplicity ← ReportedSourceMultiplicity.check source.gadgets report
  let admitted ← ReportedSourceConstruction.read report false
    (selfBody report.name multiplicity.gadget.body)
  return ⟨multiplicity, admitted⟩

theorem Certificate.immediate (c : Certificate source report) (ctx : Context) :
    SelfCallMultiplicity.visits report.name ctx c.multiplicity.gadget.body ≤ report.children :=
  c.multiplicity.immediate ctx

/-- The original body is ready when decreasing self edges are handled and ordinary calls
are delegated to their separate pass. In particular no rank-zero self edge can be executed. -/
theorem Certificate.body_ready (c : Certificate source report)
    (calls : SourceExecution.CallExpansion) (limit : Nat)
    (handled : ∀ ctx args placement, 0 < ctx.index (.var report.rank) →
      ctx.index (.var report.rank) ≤ limit → ReportedSourceConstruction.Edge report args →
      SourceFuel.ready (calls ctx report.name args placement) = true)
    (ctx : Context) (bounded : ctx.index (.var report.rank) ≤ limit) :
    SourceFuel.ready (SourceExecution.expandBody
      (fun env callee args placement ↦ if callee = report.name then calls env callee args placement
        else .skip) ctx c.multiplicity.gadget.body) = true := by
  rw [← selfBody_expand]
  exact ReportedSourceConstruction.body_ready c.admitted calls limit handled ctx (by simp) bounded

noncomputable def reports (roots : List (Option String × Plan)) : List Report :=
  roots.flatMap fun entry ↦ (NativePlanCoverage.nodes entry.2).filterMap fun p ↦
    p.step.callee.bind (·.recursion)

def callCheck (owners : List (Option String)) (owner : Option String) (p : Plan) : Bool :=
  match p.step.source, p.step.callee with
  | .call name _ _, some callee =>
    if owner == some name then callee.selfRank.isSome && callee.recursion.isSome
    else callee.selfRank.isNone && owners.contains (some name) &&
      decide (owners.idxOf (some name) < owners.idxOf owner)
  | .call _ _ _, none => false
  | _, _ => true

noncomputable def checkFile (source : SourceFile) (roots : List (Option String × Plan)) : Bool :=
  (reports roots).all (fun report ↦ (generate source report).isSome) &&
    roots.all fun entry ↦ (NativePlanCoverage.nodes entry.2).all
      (callCheck (roots.map Prod.fst) entry.1)

def ofAccepted (accepted : checkFile source roots = true) (member : report ∈ reports roots) :
    Certificate source report := by
  simp only [checkFile, Bool.and_eq_true] at accepted
  exact (generate source report).get (List.all_eq_true.mp accepted.1 report member)

theorem every_call (accepted : checkFile source roots = true) (root : entry ∈ roots)
    (node : p ∈ NativePlanCoverage.nodes entry.2) :
    callCheck (roots.map Prod.fst) entry.1 p = true := by
  simp only [checkFile, Bool.and_eq_true] at accepted
  exact List.all_eq_true.mp (List.all_eq_true.mp accepted.2 entry root) p node

theorem ordinary_decreases (accepted : callCheck owners owner p = true)
    (called : p.step.source = .call name args placement) (callee : p.step.callee = some c)
    (ordinary : owner ≠ some name) : owners.idxOf (some name) < owners.idxOf owner := by
  simp only [callCheck, called, callee, beq_iff_eq, ordinary, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at accepted
  exact accepted.2

theorem self_classified (accepted : callCheck owners (some name) p = true)
    (called : p.step.source = .call name args placement) (callee : p.step.callee = some c) :
    c.selfRank.isSome = true ∧ c.recursion.isSome = true := by
  simpa [callCheck, called, callee] using! accepted

#verify_clean selfBody_expand
#verify_clean Certificate.immediate
#verify_clean Certificate.body_ready
#verify_clean ofAccepted
#verify_clean every_call
#verify_clean ordinary_decreases
#verify_clean self_classified
end FormalRV.Compile.NativePlanRecursion
