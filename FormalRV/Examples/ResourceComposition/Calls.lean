import FormalRV.Compile.NativeResourceCalls
import FormalRV.Compile.NativeResourceContract
import FormalRV.Compile.TargetComposition
import FormalRV.Examples.ResourceComposition.Recursive

/-! The actual helper call in the recursive Example, for arbitrary parameter environments
and incoming allocation frames. Both its decoded syntax and its allocation window are checked.
This is the ordinary call fragment, not yet the entire recursive file. -/
namespace FormalRV.Examples.ResourceComposition.Calls
open FormalRV.Compile NativeLoweringPlan NativePlanReservations NativePlanWindows
open TranslationValidation FormalRV.QParamQEC.Syntax
open ReservationTraversal (Derivation)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

noncomputable def helper : Plan :=
  ((Recursive.plans.find? fun entry ↦ entry.1 == some "helper").get (by decide +kernel)).2
noncomputable def walk : Plan :=
  ((Recursive.plans.find? fun entry ↦ entry.1 == some "walk").get (by decide +kernel)).2
noncomputable def invocation : Plan :=
  ((NativePlanCoverage.nodes walk).find? fun p ↦
    match p.step.source with | .call "helper" _ _ => true | _ => false).get (by decide +kernel)
noncomputable def gadget : Gadget :=
  (Recursive.target.gadgets.find? fun g ↦ g.gname == "helper").get (by decide +kernel)
noncomputable def protocol : Protocol := (read helper.step.target).get (by decide +kernel)
def code : CodeBlock := Recursive.target.codes[0]'(by decide +kernel)
noncomputable def certificate : NativePlanMeasurements.Certificate code
    Recursive.target.mergedDecls zero helper.step.after.resources protocol :=
  (NativePlanMeasurements.generate code Recursive.target.mergedDecls zero
    helper.step.after.resources protocol).get (by decide +kernel)

noncomputable def tree (ctx : TargetExecution.Context) : GuardedTargetExecution.Action :=
  .seq (.atom (.measurement ctx.environment (ctx.frame.protocol ctx.logicalFamily protocol))) .skip
noncomputable def placement : CallConvention.Bases :=
  callBases invocation.step.before.wireOffset invocation.step.before.resources
noncomputable def inside (ctx : TargetExecution.Context) : TargetExecution.Context :=
  CallConvention.enter ctx [] [] placement

theorem callee_resources (ctx : TargetExecution.Context) :
    Derivation (bases ctx.environment ctx.frame zero) (tree ctx)
      (bases ctx.environment ctx.frame helper.step.after.resources) :=
  .seq (measurement_derivation certificate ctx.environment ctx.frame ctx.logicalFamily)
    (.skip _)

theorem call_resources (ctx : TargetExecution.Context) :
    Derivation (bases ctx.environment ctx.frame invocation.step.before.resources)
      (tree (inside ctx)) (bases ctx.environment ctx.frame invocation.step.after.resources) :=
  call_derivation ctx [] [] invocation.step.before.wireOffset invocation.step.before.resources
    helper.step.after.resources invocation.step.after.resources (by decide +kernel)
    (by decide +kernel) (callee_resources (inside ctx))

theorem callee_spine : gadget.gbody.spine = protocol.instructions := by decide +kernel

noncomputable def callee_decoding (ctx : TargetExecution.Context) (fuel : Nat) :
    TargetComposition.Derivation Recursive.target.gadgets 2 fuel ctx
      gadget.gbody.spine (tree ctx) := by
  rw [callee_spine]
  simpa using TargetComposition.Derivation.protocol (gadgets := Recursive.target.gadgets)
    (ctx := ctx) (fuel := fuel) protocol (TargetComposition.Derivation.nil (budget := 0))

theorem emitted_call : invocation.step.target.spine =
    [.call "helper" (CallConvention.actuals [] placement "LogicData" "LogicalAncilla")] := by
  decide +kernel

noncomputable def call_decoding (ctx : TargetExecution.Context) (fuel : Nat)
    (dataFamily : ctx.environment.dataFamily = "LogicData")
    (logicalFamily : ctx.logicalFamily = "LogicalAncilla") :
    TargetComposition.Derivation Recursive.target.gadgets 3 (fuel + 1) ctx
      invocation.step.target.spine (.seq (tree (inside ctx)) .skip) := by
  have found : Recursive.target.gadgets.find? (fun g ↦ g.gname == "helper") = some gadget := by
    decide +kernel
  have shape : gadget.gformals = CallConvention.formals [] "Surface"
      ctx.environment.dataFamily ctx.logicalFamily (.lit 1) (.lit 0) := by
    rw [dataFamily, logicalFamily]
    decide +kernel
  have resolved := CallConvention.resolved Recursive.target.gadgets ctx "helper" gadget
    [] [] placement "Surface" (.lit 1) (.lit 0) found shape rfl
  rw [dataFamily, logicalFamily] at resolved
  rw [emitted_call]
  exact TargetComposition.Derivation.call resolved (callee_decoding (inside ctx) fuel)
    (TargetComposition.Derivation.nil (budget := 1))

theorem call_decoded (ctx : TargetExecution.Context) (fuel : Nat)
    (dataFamily : ctx.environment.dataFamily = "LogicData")
    (logicalFamily : ctx.logicalFamily = "LogicalAncilla") :
    GuardedTargetExecution.expand Recursive.target.gadgets 3 (fuel + 1) ctx
      invocation.step.target.spine = .ok (.seq (tree (inside ctx)) .skip) :=
  (call_decoding ctx fuel dataFamily logicalFamily).expands

def helperGraph : ResourceContract.Calls := fun ctx g start finish ↦
  g = gadget ∧ start = bases ctx.environment ctx.frame helper.step.before.resources ∧
    finish = bases ctx.environment ctx.frame helper.step.after.resources

theorem helperGraph_closed : ResourceContract.Closed helperGraph Recursive.target.gadgets := by
  intro ctx g start finish reference
  obtain ⟨rfl, rfl, rfl⟩ := reference
  have actual : gadget.gbody = helper.step.target := by decide +kernel
  rw [actual]
  simpa only [List.append_nil] using NativeResourceContract.measurement
    (code := code) (decls := Recursive.target.mergedDecls) (s := helper.step)
    (body := helper.step.target) (by decide +kernel)
    (ResourceContract.Body.nil (calls := helperGraph) (gadgets := Recursive.target.gadgets)
      (ctx := ctx) (base := bases ctx.environment ctx.frame helper.step.after.resources))

theorem emitted_resources (ctx : TargetExecution.Context) (fuel : Nat)
    (dataFamily : ctx.environment.dataFamily = "LogicData")
    (logicalFamily : ctx.logicalFamily = "LogicalAncilla") :
    ∃ result, GuardedTargetExecution.expand Recursive.target.gadgets 3 (fuel + 1) ctx
        invocation.step.target.spine = .ok result ∧
      Derivation (bases ctx.environment ctx.frame invocation.step.before.resources) result
        (bases ctx.environment ctx.frame invocation.step.after.resources) := by
  let sg := (Recursive.source.gadgets.find? fun g ↦ g.name == "helper").get (by decide +kernel)
  let c := invocation.step.callee.get (by decide +kernel)
  let args := CallConvention.actuals [] placement "LogicData" "LogicalAncilla"
  let summary : NativePlanCalls.SummaryRoot Recursive.plans c := NativePlanCalls.summaryRoot
    (owner := some "walk") (params := sg.params) (args := args.take sg.params.length)
    (by decide +kernel)
  have root : summary.root = helper := by rfl
  have noRank : c.selfRank = none := by decide +kernel
  have reference :
      let entered := CallConvention.enter ctx sg.params (args.take sg.params.length)
        (callBases invocation.step.before.wireOffset invocation.step.before.resources)
      helperGraph entered gadget
        (bases entered.environment entered.frame summary.root.step.before.resources)
        (bases entered.environment entered.frame summary.root.step.after.resources) := by
    simp only [helperGraph, root, and_self]
  have contract := NativeResourceContract.call (source := Recursive.source)
    (target := Recursive.target) (roots := Recursive.plans)
    (owner := some "walk") (p := invocation) (c := c) (sg := sg) (tg := gadget)
    (args := args) (name := "helper") (emitted := "helper") (sourceArgs := [])
    (placement := .gen (.var "#i")) (code := "Surface") (code' := "Surface")
    (dw := .lit 1) (lw := .lit 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    dataFamily logicalFamily summary (by simp [noRank]) reference
    (ResourceContract.Body.nil (base := bases ctx.environment ctx.frame
      invocation.step.after.resources))
  have decoded := call_decoding ctx fuel dataFamily logicalFamily
  exact ⟨_, decoded.expands, ResourceContract.sound helperGraph_closed
    (by simpa only [List.append_nil] using contract) decoded⟩

#verify_clean callee_resources
#verify_clean call_resources
#verify_clean callee_spine
#verify_clean emitted_call
#verify_clean call_decoded
#verify_clean call_decoding
#verify_clean helperGraph_closed
#verify_clean emitted_resources
end FormalRV.Examples.ResourceComposition.Calls
