import FormalRV.Compile.SyntaxComparison.ResourceContract
import FormalRV.Compile.NativePlan.Resource.NativeResourceCalls
import FormalRV.Compile.Target.TargetDerivationProducer

/-!
# Native contracts for the finite call-graph rule

This module gives native contracts for the finite call-graph rule. Protocol resources and call frames come
from native admission (`measurement`, `call`). A call refers to a body contract in the graph, a finite graph
edge; it never receives an expanded child-body allocation certificate. The decoder producer supplies actual
syntax derivations at the public instance boundary (`produced`, `file_checked`).
-/

namespace FormalRV.Compile.NativeResourceContract

open FormalRV.QParamQEC.Syntax TranslationValidation NativeLoweringPlan
open NativePlanWindows NativePlanReservations
open ResourceContract (Body Calls Closed)
open ReservationTraversal (Bases Ordered)

theorem measurement {code : CodeBlock}
    (accepted : NativePlanMeasurements.bodyCheck code decls s body = true)
    (tail : Body calls gadgets ctx rest
      (bases ctx.environment ctx.frame s.after.resources) finish) :
    Body calls gadgets ctx (body.spine ++ rest)
      (bases ctx.environment ctx.frame s.before.resources) finish := by
  obtain ⟨p, parsed, ⟨certificate⟩⟩ := NativePlanMeasurements.body_certificate accepted
  rw [read_sound body p parsed]
  exact .protocol p (measurement_windows certificate ctx.environment ctx.frame ctx.logicalFamily)
    tail

/-- The body reference is a finite graph edge, not the expanded child induction hypothesis.
Native admission derives both endpoints of that edge, including solved recursive widths. -/
theorem call {code : String}
    (accepted : NativePlanCalls.localCheck source target roots owner p = true)
    (sourceCall : p.step.source = .call name sourceArgs placement)
    (targetCall : p.step.target = .call emitted args) (selected : p.step.callee = some c)
    (sourceFound : source.gadgets.find? (fun g ↦ g.name == name) = some sg)
    (targetFound : target.gadgets.find? (fun g ↦ g.gname == name) = some tg)
    (families : target.progFormals = [.fam code dw df, .fam code' lw lf])
    (dataFamily : ctx.environment.dataFamily = df) (logicalFamily : ctx.logicalFamily = lf)
    (summary : NativePlanCalls.SummaryRoot roots c)
    (active : c.selfRank.any (fun name ↦ ctx.environment.eval (.var name) == 0) = false)
    (reference :
      let inside := CallConvention.enter ctx sg.params (args.take sg.params.length)
        (callBases p.step.before.wireOffset p.step.before.resources)
      calls inside tg (bases inside.environment inside.frame summary.root.step.before.resources)
        (bases inside.environment inside.frame summary.root.step.after.resources))
    (tail : Body calls target.gadgets ctx rest
      (bases ctx.environment ctx.frame p.step.after.resources) finish) :
    Body calls target.gadgets ctx (p.step.target.spine ++ rest)
      (bases ctx.environment ctx.frame p.step.before.resources) finish := by
  have start := call_start ctx sg.params (args.take sg.params.length)
    p.step.before.wireOffset p.step.before.resources
  have stop := call_finish_active ctx sg.params (args.take sg.params.length)
    p.step.before.wireOffset p.step.before.resources c.widths p.step.after.resources
    (NativePlanCalls.checked_widths accepted sourceCall targetCall selected sourceFound
      targetFound families) c.selfRank active
    (NativePlanCalls.checked_cursor accepted sourceCall targetCall selected sourceFound
      targetFound families)
  dsimp only at reference start stop
  rw [same_bases summary.initial, ← NativeResourceCalls.summary_bases summary, start, stop]
    at reference
  rw [targetCall]
  exact .call (NativeResourceCalls.resolved accepted sourceCall targetCall selected sourceFound
    targetFound families ctx dataFamily logicalFamily) reference tail

/-- Consume a producer-returned target derivation, instead of a caller-supplied trace or
child resource proof. This is uniform in the environment and both decoder budgets. -/
theorem produced (closed : Closed calls gadgets)
    (contract : Body calls gadgets ctx input start finish)
    (result : TargetDerivationProducer.Certificate gadgets budget fuel ctx input) :
    ReservationTraversal.Derivation start result.tree finish :=
  ResourceContract.sound closed contract result.derivation

theorem file_checked (closed : Closed calls target.gadgets)
    (contract : Body calls target.gadgets { environment := env } target.body.spine {} finish)
    (decoded : (TargetDerivationProducer.certify target.gadgets budget fuel
      { environment := env } target.body.spine).isSome = true)
    (headerChecked : ValidationTraversal.validateHeader source target env = .ok header)
    (physicalDeclared : target.progAnc = some physical)
    (classicalDeclared : target.progC = some classical)
    (capacity : Ordered finish
      ⟨env.eval physical, env.eval classical, env.eval classical, header.logicalAncillas⟩) :
    (NativeResourceAudit.certify source target env budget fuel).isOk = true := by
  let result := (TargetDerivationProducer.certify target.gadgets budget fuel
    { environment := env } target.body.spine).get decoded
  exact NativeResourceAudit.complete headerChecked physicalDeclared classicalDeclared
    result.expands (produced closed contract result) capacity

#verify_clean measurement
#verify_clean FormalRV.Compile.NativeResourceContract.call
#verify_clean produced
#verify_clean file_checked
end FormalRV.Compile.NativeResourceContract
