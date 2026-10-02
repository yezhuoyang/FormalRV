import FormalRV.Examples.ResourceComposition.Calls
import FormalRV.Compile.TargetBodyProduction
import FormalRV.Compile.NativeResourceAudit

/-! Whole-file resource admission for the actual retained recursive helper program.
The induction ranges over every natural recursion depth and arbitrary incoming frames;
the syntax and capacities below are recovered from the emitted artifact. -/
namespace FormalRV.Examples.ResourceComposition.RecursiveFile
open FormalRV.Compile TranslationValidation FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open GuardedTargetExecution (Action)
open ReservationTraversal (Bases Derivation Ordered)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

noncomputable def walk : Gadget := (Recursive.target.gadgets.find? fun g ↦
  g.gname == "walk").get (by decide +kernel)

def origin (ctx : TargetExecution.Context) : Bases :=
  ⟨ctx.frame.physical, ctx.frame.record, ctx.frame.syndrome, ctx.frame.logical⟩

def finish (ctx : TargetExecution.Context) (steps : Nat) : Bases :=
  ⟨ctx.frame.physical + 3 * steps, ctx.frame.record + 2 * steps,
    ctx.frame.syndrome, ctx.frame.logical⟩

def nextBases : CallConvention.Bases :=
  ⟨.var "rv_database", .lit 3, .lit 0, .lit 0, .lit 2⟩

def next (ctx : TargetExecution.Context) : TargetExecution.Context :=
  CallConvention.enter (TargetBodyProduction.bind ctx "rv_g1" 0)
    ["d"] [.sub (.var "d") (.lit 1)] nextBases

def recursiveCall : Prog := .call "walk"
  (CallConvention.actuals [.sub (.var "d") (.lit 1)] nextBases "LogicData" "LogicalAncilla")

def positive : IdxExpr := .sub (.lit 1) (.sub (.lit 1) (.var "d"))
def negative : IdxExpr := .sub (.lit 1) positive

theorem walk_spine : walk.gbody.spine =
    [.call "helper" (CallConvention.actuals [] Calls.placement "LogicData" "LogicalAncilla"),
      .forRange "rv_g1" (.lit 0) positive recursiveCall,
      .forRange "rv_e1" (.lit 0) negative .skip] := by decide +kernel

theorem helper_resolved (ctx : TargetExecution.Context)
    (dataFamily : ctx.environment.dataFamily = "LogicData")
    (logicalFamily : ctx.logicalFamily = "LogicalAncilla") :
    TargetExecution.called Recursive.target.gadgets ctx "helper"
      (CallConvention.actuals [] Calls.placement "LogicData" "LogicalAncilla") =
        .ok (Calls.inside ctx, Calls.gadget) := by
  have found : Recursive.target.gadgets.find? (fun g ↦ g.gname == "helper") =
      some Calls.gadget := by decide +kernel
  have shape : Calls.gadget.gformals = CallConvention.formals [] "Surface"
      ctx.environment.dataFamily ctx.logicalFamily (.lit 1) (.lit 0) := by
    rw [dataFamily, logicalFamily]
    decide +kernel
  simpa only [dataFamily, logicalFamily, Calls.inside] using
    CallConvention.resolved Recursive.target.gadgets ctx "helper" Calls.gadget [] []
      Calls.placement "Surface" (.lit 1) (.lit 0) found shape rfl

theorem helper_resources (ctx : TargetExecution.Context) :
    Derivation (origin ctx) (Calls.tree (Calls.inside ctx)) (finish ctx 1) := by
  simpa [origin, finish, NativePlanWindows.bases, Calls.invocation, Calls.walk,
    Recursive.plans, NativePlanCoverage.nodes, NativeLoweringPlan.Plan.step,
    Environment.eval, nexpr_eval] using Calls.call_resources ctx

theorem recursive_resolved (ctx : TargetExecution.Context)
    (dataFamily : ctx.environment.dataFamily = "LogicData")
    (logicalFamily : ctx.logicalFamily = "LogicalAncilla") :
    TargetExecution.called Recursive.target.gadgets
      (TargetBodyProduction.bind ctx "rv_g1" 0) "walk"
      (CallConvention.actuals [.sub (.var "d") (.lit 1)] nextBases
        "LogicData" "LogicalAncilla") = .ok (next ctx, walk) := by
  let p := ((NativePlanCoverage.nodes Calls.walk).find? fun p ↦
    match p.step.source with | .call "walk" _ _ => true | _ => false).get (by decide +kernel)
  let sg := (Recursive.source.gadgets.find? fun g ↦ g.name == "walk").get (by decide +kernel)
  let c := p.step.callee.get (by decide +kernel)
  let args := CallConvention.actuals [.sub (.var "d") (.lit 1)] nextBases
    "LogicData" "LogicalAncilla"
  have params : sg.params = ["d"] := by decide +kernel
  have actuals : args.take 1 = [.sub (.var "d") (.lit 1)] := by decide +kernel
  have placement : NativePlanWindows.callBases p.step.before.wireOffset
      p.step.before.resources = nextBases := by rfl
  have checked := NativeResourceCalls.resolved (source := Recursive.source)
    (target := Recursive.target) (roots := Recursive.plans) (owner := some "walk")
    (p := p) (c := c) (sg := sg) (tg := walk) (args := args)
    (name := "walk") (emitted := "walk") (sourceArgs := [.sub (.var "d") (.lit 1)])
    (placement := .gen (.var "#i")) (code := "Surface") (code' := "Surface")
    (dw := .lit 1) (lw := .lit 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (TargetBodyProduction.bind ctx "rv_g1" 0) dataFamily logicalFamily
  simpa only [params, List.length_cons, List.length_nil, actuals, placement, next] using checked

theorem next_rank (ctx : TargetExecution.Context) :
    (next ctx).environment.eval (.var "d") = ctx.environment.eval (.var "d") - 1 := by
  simp [next, CallConvention.enter, CallConvention.environment, nextBases,
    TargetBodyProduction.bind, Environment.eval, nexpr_eval, List.lookup]

theorem next_origin (ctx : TargetExecution.Context) : origin (next ctx) = finish ctx 1 := by
  simp [origin, finish, next, CallConvention.enter, nextBases, TargetBodyProduction.bind,
    Environment.eval, nexpr_eval]

theorem next_finish (ctx : TargetExecution.Context) (steps : Nat) :
    finish (next ctx) steps = finish ctx (steps + 1) := by
  simp [finish, next, CallConvention.enter, nextBases, TargetBodyProduction.bind,
    Environment.eval, nexpr_eval, Nat.mul_add, Nat.add_assoc, Nat.add_comm]

def emptyLoop (ctx : TargetExecution.Context) (hi : IdxExpr) : Action :=
  .seq (GuardedTargetExecution.sequence
    ((List.range (ctx.environment.eval hi)).map fun _ ↦ .skip)) .skip

def empty_decoding (ctx : TargetExecution.Context) (name : String) (hi : IdxExpr)
    (extra fuel : Nat) : TargetComposition.Derivation Recursive.target.gadgets (extra + 2) fuel
      ctx [.forRange name (.lit 0) hi .skip] (emptyLoop ctx hi) := by
  simpa only [emptyLoop, Environment.eval, nexpr_eval, Nat.sub_zero] using
    TargetComposition.Derivation.range (gadgets := Recursive.target.gadgets)
      (ctx := ctx) (fuel := fuel) (budget := extra + 1) (name := name)
      (lo := .lit 0) (hi := hi) (body := .skip) (fun _ ↦ .skip)
      (fun _ _ ↦ .nil) .nil

theorem empty_resources (ctx : TargetExecution.Context) (hi : IdxExpr) (base : Bases) :
    Derivation base (emptyLoop ctx hi) base :=
  .seq (ReservationTraversal.sequence (fun _ ↦ base) (fun _ ↦ .skip)
    (ctx.environment.eval hi) (fun _ _ ↦ .skip base)) (.skip base)

/-- The entire retained recursive body decodes and stays in its solved frame at every rank. -/
theorem body_composition (depth : Nat) (ctx : TargetExecution.Context)
    (dataFamily : ctx.environment.dataFamily = "LogicData")
    (logicalFamily : ctx.logicalFamily = "LogicalAncilla")
    (rank : ctx.environment.eval (.var "d") = depth) :
    ∃ tree, Nonempty (TargetComposition.Derivation Recursive.target.gadgets
        (4 * depth + 6) (depth + 1) ctx walk.gbody.spine tree) ∧
      Derivation (origin ctx) tree (finish ctx (depth + 1)) := by
  induction depth generalizing ctx with
  | zero =>
    have active : ctx.environment.eval positive - ctx.environment.eval (.lit 0) = 0 := by
      simp [positive, Environment.eval, nexpr_eval] at rank ⊢
      omega
    let tree := Action.seq (Calls.tree (Calls.inside ctx))
      (.seq .skip (emptyLoop ctx negative))
    refine ⟨tree, ⟨?_⟩, .seq (helper_resources ctx) (.seq (.skip _) (empty_resources _ _ _))⟩
    rw [walk_spine]
    refine TargetComposition.Derivation.call (helper_resolved ctx dataFamily logicalFamily)
      (TargetBodyProduction.Result.at ⟨2, _, Calls.callee_decoding (Calls.inside ctx) 0⟩ 5
        (by change 2 ≤ 5; omega)) ?_
    simpa only [active, List.range_zero, List.map_nil, GuardedTargetExecution.sequence] using
      TargetComposition.Derivation.range (gadgets := Recursive.target.gadgets)
        (ctx := ctx) (fuel := 1) (budget := 4) (name := "rv_g1")
        (lo := .lit 0) (hi := positive) (body := recursiveCall) (fun _ ↦ .skip)
        (fun i inside ↦ False.elim (by omega)) (empty_decoding ctx "rv_e1" negative 2 1)
  | succ depth ih =>
    have active : ctx.environment.eval positive - ctx.environment.eval (.lit 0) = 1 := by
      simp [positive, Environment.eval, nexpr_eval] at rank ⊢
      omega
    have nextRank : (next ctx).environment.eval (.var "d") = depth := by
      rw [next_rank, rank]
      omega
    obtain ⟨child, ⟨decoded⟩, resources⟩ := ih (next ctx) dataFamily logicalFamily nextRank
    have steps (i : Nat) (inside : i <
        ctx.environment.eval positive - ctx.environment.eval (.lit 0)) :
        TargetComposition.Derivation Recursive.target.gadgets (4 * depth + 8) (depth + 2)
          (TargetBodyProduction.bind ctx "rv_g1" (ctx.environment.eval (.lit 0) + i))
          recursiveCall.spine (.seq child .skip) := by
      have zero : i = 0 := by omega
      subst i
      change TargetComposition.Derivation _ _ _ (TargetBodyProduction.bind ctx "rv_g1" 0)
        [.call "walk" _] _
      exact .call (recursive_resolved ctx dataFamily logicalFamily)
        (TargetContinuation.budget decoded 1) .nil
    let tree := Action.seq (Calls.tree (Calls.inside ctx))
      (.seq (GuardedTargetExecution.sequence [.seq child .skip]) (emptyLoop ctx negative))
    refine ⟨tree, ⟨?_⟩, ?_⟩
    · rw [walk_spine]
      have rest := TargetComposition.Derivation.range (gadgets := Recursive.target.gadgets)
        (ctx := ctx) (fuel := depth + 2) (budget := 4 * depth + 8) (name := "rv_g1")
        (lo := .lit 0) (hi := positive) (body := recursiveCall) (fun _ ↦ .seq child .skip)
        steps (empty_decoding ctx "rv_e1" negative (4 * depth + 6) (depth + 2))
      have head := TargetComposition.Derivation.call (helper_resolved ctx dataFamily logicalFamily)
        (TargetBodyProduction.Result.at
          ⟨2, _, Calls.callee_decoding (Calls.inside ctx) (depth + 1)⟩ (4 * depth + 9)
          (by change 2 ≤ 4 * depth + 9; omega)) rest
      simpa only [active, List.range_succ, List.range_zero, List.map_append, List.map_nil,
        List.map_cons, List.nil_append, Nat.mul_succ, Nat.add_assoc] using head
    · rw [next_origin, next_finish] at resources
      exact .seq (helper_resources ctx)
        (.seq (.seq (.seq resources (.skip _)) (.skip _)) (empty_resources _ _ _))

def parameters (depth : Nat) (tables : IdxExpr.IdxArrEnv) : Environment :=
  { vars := [("n", depth)], arrays := tables }

def rootBases : CallConvention.Bases :=
  ⟨.lit 0, .lit 0, .lit 0, .lit 0, .lit 0⟩

def entry (env : Environment) : TargetExecution.Context :=
  CallConvention.enter { environment := env } ["d"] [.var "n"] rootBases

theorem file_spine : Recursive.target.body.spine =
    [.call "walk" (CallConvention.actuals [.var "n"] rootBases
      "LogicData" "LogicalAncilla")] := by decide +kernel

theorem root_resolved (depth : Nat) (tables : IdxExpr.IdxArrEnv) :
    TargetExecution.called Recursive.target.gadgets { environment := parameters depth tables }
      "walk" (CallConvention.actuals [.var "n"] rootBases "LogicData" "LogicalAncilla") =
        .ok (entry (parameters depth tables), walk) :=
  CallConvention.resolved Recursive.target.gadgets { environment := parameters depth tables }
    "walk" walk ["d"] [.var "n"] rootBases "Surface" (.lit 1) (.lit 0)
    (by decide +kernel)
    (by change walk.gformals = CallConvention.formals ["d"] "Surface" "LogicData"
          "LogicalAncilla" (.lit 1) (.lit 0)
        decide +kernel) rfl

theorem file_composition (depth : Nat) (tables : IdxExpr.IdxArrEnv) :
    ∃ tree, GuardedTargetExecution.expand Recursive.target.gadgets (4 * depth + 7) (depth + 2)
        { environment := parameters depth tables } Recursive.target.body.spine = .ok tree ∧
      Derivation {} tree ⟨3 * (depth + 1), 2 * (depth + 1), 0, 0⟩ := by
  have rank : (entry (parameters depth tables)).environment.eval (.var "d") = depth := by
    simp [entry, parameters, CallConvention.enter, CallConvention.environment, Environment.eval,
      nexpr_eval, List.lookup]
  obtain ⟨tree, ⟨decoded⟩, resources⟩ :=
    body_composition depth (entry (parameters depth tables)) rfl rfl rank
  refine ⟨.seq tree .skip, ?_, ?_⟩
  · rw [file_spine]
    exact (TargetComposition.Derivation.call (root_resolved depth tables) decoded
      (TargetComposition.Derivation.nil (budget := 4 * depth + 5))).expands
  · have windows : Derivation {} tree ⟨3 * (depth + 1), 2 * (depth + 1), 0, 0⟩ := by
      simpa [origin, finish, entry, rootBases, CallConvention.enter, Environment.eval,
        nexpr_eval] using resources
    exact .seq windows (.skip _)

theorem header_checked (depth : Nat) (tables : IdxExpr.IdxArrEnv) :
    ValidationTraversal.validateHeader Recursive.source Recursive.target (parameters depth tables) =
      .ok ⟨Calls.code, Recursive.source.progBody.get (by decide +kernel), 1, 0⟩ := by
  have namespaceChecked : ValidationTraversal.sourceNamespaceValid Recursive.source = true := by
    decide +kernel
  have selectionChecked : ValidationTraversal.codeSelectionMatches "surface" 1 Calls.code = true :=
    by decide +kernel
  simp only [ValidationTraversal.validateHeader, namespaceChecked]
  simp [parameters, Recursive.source, Recursive.target, Calls.code, Environment.eval,
    selectionChecked, nexpr_eval,
    List.lookup, Except.bind, Bind.bind, Except.pure, Pure.pure] at *
  rfl

noncomputable def declared (env : Environment) : Bases :=
  ⟨env.eval (Recursive.target.progAnc.get (by decide +kernel)),
    env.eval (Recursive.target.progC.get (by decide +kernel)),
    env.eval (Recursive.target.progC.get (by decide +kernel)), 0⟩

theorem capacity (depth : Nat) (tables : IdxExpr.IdxArrEnv) :
    Ordered ⟨3 * (depth + 1), 2 * (depth + 1), 0, 0⟩ (declared (parameters depth tables)) := by
  cases depth <;> simp [Ordered, declared, parameters, Recursive.target, Environment.eval,
    nexpr_eval, List.lookup, Nat.mul_add, Nat.add_mul] <;> omega

/-- The public whole-file resource checker accepts every natural recursion depth. -/
theorem accepted (depth : Nat) (tables : IdxExpr.IdxArrEnv) :
    (NativeResourceAudit.certify Recursive.source Recursive.target (parameters depth tables)
      (4 * depth + 7) (depth + 2)).isOk = true := by
  obtain ⟨tree, expanded, resources⟩ := file_composition depth tables
  exact NativeResourceAudit.complete (header_checked depth tables) rfl rfl expanded resources
    (capacity depth tables)

noncomputable def certificate (depth : Nat) (tables : IdxExpr.IdxArrEnv) :
    NativeResourceAudit.ArtifactCertificate Recursive.actualSource Recursive.actualTarget
      Recursive.source Recursive.target Recursive.plans (parameters depth tables)
      (4 * depth + 7) (depth + 2) :=
  ⟨Recursive.data_files_checked, NativeResourceAudit.ofAccepted (accepted depth tables)⟩

theorem reduced_ancilla_refused :
    (NativeResourceAudit.certify Recursive.source
      { Recursive.target with progAnc := some (.lit 8) } (parameters 2 []) 15 4).isOk =
        false := by decide +kernel

theorem reduced_records_refused :
    (NativeResourceAudit.certify Recursive.source
      { Recursive.target with progC := some (.lit 5) } (parameters 2 []) 15 4).isOk =
        false := by decide +kernel

#verify_clean walk_spine
#verify_clean helper_resolved
#verify_clean helper_resources
#verify_clean recursive_resolved
#verify_clean next_rank
#verify_clean next_origin
#verify_clean next_finish
#verify_clean empty_decoding
#verify_clean empty_resources
#verify_clean body_composition
#verify_clean file_spine
#verify_clean root_resolved
#verify_clean file_composition
#verify_clean header_checked
#verify_clean capacity
#verify_clean accepted
#verify_clean certificate
#verify_clean reduced_ancilla_refused
#verify_clean reduced_records_refused
end FormalRV.Examples.ResourceComposition.RecursiveFile
