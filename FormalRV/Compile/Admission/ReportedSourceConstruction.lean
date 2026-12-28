import FormalRV.Compile.Admission.RecursiveResourceCheck
import FormalRV.Compile.Source.SourceScope
import FormalRV.Compile.Source.SourceFuel

/-!
# Source recursion admission against the native report

This module admits source recursion against the actual native report. Argument normalization
(`Argument`, `Arguments`) uses the existing source-index correctness theorem; full caller evaluation
precedes formal binding, and the rank may occupy any formal position (`Edge`, `Edge.decreases`). A
`Certificate` (`generate`) gives `Certificate.ready`, `Certificate.call_ready` and
`Certificate.call_stable`, built on `body_ready`. This establishes expansion readiness, not leaf
laws.
-/

namespace FormalRV.Compile.ReportedSourceConstruction

open FormalRV.QParamPPM Instrument SourceExecution
open FormalRV.Shor.Program.GateLang (GExpr GPred MapExpr)
open FormalRV.QEC.Parametric (IdxExpr)
open RecursiveResourceCheck (Report)
open FramedOperandNormalization (index)

def environment (ctx : Context) : TranslationValidation.Environment :=
  { vars := ctx.env, arrays := ctx.aenv }

structure Argument (source : GExpr) (target : IdxExpr) where
  lowered : IdxExpr
  accepted : SourceIndex.lower source = some lowered
  normalized : index lowered = index target

def argument (source : GExpr) (target : IdxExpr) : Option (Argument source target) := do
  match accepted : SourceIndex.lower source with
  | none => none
  | some lowered =>
      if normalized : index lowered = index target then return ⟨lowered, accepted, normalized⟩
      else none

theorem Argument.value (c : Argument source target) (ctx : Context) :
    ctx.index source = (environment ctx).eval target := by
  have lowered := SourceScope.index (environment ctx) ctx source c.lowered
    (by intro _ _; rfl) rfl c.accepted
  exact lowered.trans (RecursiveResourceCheck.normalized_equal c.normalized (environment ctx))

inductive Arguments : List GExpr → List IdxExpr → Type where
  | nil : Arguments [] []
  | cons (head : Argument source target) (tail : Arguments sources targets) :
      Arguments (source :: sources) (target :: targets)

def arguments : (sources : List GExpr) → (targets : List IdxExpr) →
    Option (Arguments sources targets)
  | [], [] => some .nil
  | source :: sources, target :: targets => do
      return .cons (← argument source target) (← arguments sources targets)
  | _, _ => none

theorem Arguments.length (c : Arguments sources targets) : sources.length = targets.length := by
  induction c <;> simp_all

theorem Arguments.values (c : Arguments sources targets) (ctx : Context) :
    sources.map ctx.index = targets.map (environment ctx).eval := by
  induction c with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons, head.value ctx, ih]

theorem Arguments.called (c : Arguments sources targets) (ctx : Context)
    (gadget : PPMGadget) (placement : MapExpr) (rank : String) :
    (ctx.called gadget sources placement).index (.var rank) =
      (CallSubstitution.bind (environment ctx) (gadget.params.zip targets)).eval (.var rank) := by
  have zipped : (gadget.params.zip targets).map (fun p ↦ (p.1, (environment ctx).eval p.2)) =
      gadget.params.zip (targets.map (environment ctx).eval) := by
    clear c
    generalize gadget.params = params
    induction params generalizing targets with
    | nil => rfl
    | cons p ps ih => cases targets <;> simp [ih]
  change SourceScope.scalar (gadget.params.zip (sources.map ctx.index) ++ ctx.env) rank = _
  rw [c.values ctx, SourceScope.scalar_lookup]
  change ((gadget.params.zip (targets.map (environment ctx).eval) ++ ctx.env).lookup rank).getD 0 =
    (((gadget.params.zip targets).map (fun p ↦ (p.1, (environment ctx).eval p.2)) ++
      ctx.env).lookup rank).getD 0
  rw [zipped]

structure Edge (report : Report) (sources : List GExpr) where
  targets : List IdxExpr
  member : targets ∈ report.actuals
  matched : Arguments sources targets

def edge (report : Report) (sources : List GExpr) : Option (Edge report sources) := do
  let found ← report.actuals.attach.findSome? fun target ↦
    (arguments sources target.val).map fun matched ↦
      (⟨target.val, target.property, matched⟩ : Edge report sources)
  return found

theorem Edge.decreases (c : Edge report sources)
    (checked : RecursiveResourceCheck.Certificate report)
    (ctx : Context) (gadget : PPMGadget) (formals : gadget.params = report.formals)
    (placement : MapExpr) :
    (ctx.called gadget sources placement).index (.var report.rank) =
      ctx.index (.var report.rank) - 1 := by
  rw [c.matched.called, formals]
  have lowered := RecursiveResourceCheck.normalized_equal
    ((checked.edges c.targets c.member).2.1) (environment ctx)
  rw [CallSubstitution.raw_eval] at lowered
  have parent := (Argument.value
    (⟨.var report.rank, rfl, rfl⟩ : Argument (.var report.rank) (.var report.rank)) ctx)
  change _ = (environment ctx).eval (.var report.rank) - 1 at lowered
  exact lowered.trans (congrArg (· - 1) parent.symm)

inductive Admitted (report : Report) : Bool → QParamPPMAST → Type where
  | nop : Admitted report active .nop
  | leaf (leaf : IsLeaf program) : Admitted report active program
  | seq (left : Admitted report active a) (right : Admitted report active b) :
      Admitted report active (.app a b)
  | guard (inside : Admitted report active body) : Admitted report active (.cond site body)
  | guardNot (inside : Admitted report active body) : Admitted report active (.condNot site body)
  | embed (inside : Admitted report active body) : Admitted report active (.embed offset body)
  | choice (left : Admitted report active a) (right : Admitted report active b) :
      Admitted report active (.ite pred a b)
  | nonzero (test : Argument expression (.var report.rank))
      (left : Admitted report true a) (right : Admitted report active b) :
      Admitted report active (.ite (.nonzero expression) a b)
  | zero (test : Argument expression (.var report.rank))
      (left : Admitted report active a) (right : Admitted report true b) :
      Admitted report active (.ite (.isZero expression) a b)
  | range (fresh : binder ≠ report.rank) (inside : Admitted report active body) :
      Admitted report active (.forRange binder lo hi body)
  | headFirst (fresh : binder ≠ report.rank) (inside : Admitted report active body) :
      Admitted report active (.forRangeH binder lo hi body)
  | descending (fresh : binder ≠ report.rank) (inside : Admitted report active body) :
      Admitted report active (.forRangeDown binder hi body)
  | call (edge : Edge report args) : Admitted report true (.call report.name args placement)

local instance (program : QParamPPMAST) : Decidable (IsLeaf program) := by
  cases program <;> unfold IsLeaf <;> infer_instance

def read (report : Report) (active : Bool) (program : QParamPPMAST) :
    Option (Admitted report active program) :=
  match program with
  | .nop => some .nop
  | .app a b => do return .seq (← read report active a) (← read report active b)
  | .cond _ body => do return .guard (← read report active body)
  | .condNot _ body => do return .guardNot (← read report active body)
  | .embed _ body => do return .embed (← read report active body)
  | .ite pred a b =>
      match pred with
      | .nonzero expression =>
          if let some test := argument expression (.var report.rank) then do
            return .nonzero test (← read report true a) (← read report active b)
          else do return .choice (← read report active a) (← read report active b)
      | .isZero expression =>
          if let some test := argument expression (.var report.rank) then do
            return .zero test (← read report active a) (← read report true b)
          else do return .choice (← read report active a) (← read report active b)
      | _ => do return .choice (← read report active a) (← read report active b)
  | .forRange binder _ _ body =>
      if fresh : binder ≠ report.rank then do return .range fresh (← read report active body)
      else none
  | .forRangeH binder _ _ body =>
      if fresh : binder ≠ report.rank then do return .headFirst fresh (← read report active body)
      else none
  | .forRangeDown binder _ body =>
      if fresh : binder ≠ report.rank then do return .descending fresh (← read report active body)
      else none
  | .call callee args _placement =>
      if same : callee = report.name then
        if positive : active = true then do
          let matched ← edge report args
          return (same ▸ positive ▸ .call matched)
        else none
      else none
  | other => if leaf : IsLeaf other then some (.leaf leaf) else none

theorem test_value {report : Report} (test : Argument expression (.var report.rank))
    (ctx : Context) : ctx.index expression = ctx.index (.var report.rank) :=
  (test.value ctx).trans (Argument.value
    (⟨.var report.rank, rfl, rfl⟩ : Argument (.var report.rank) (.var report.rank)) ctx).symm

theorem body_ready (admitted : Admitted report active program) (calls : CallExpansion)
    (limit : Nat) (handled : ∀ ctx args placement, 0 < ctx.index (.var report.rank) →
      ctx.index (.var report.rank) ≤ limit → Edge report args →
      SourceFuel.ready (calls ctx report.name args placement) = true)
    (ctx : Context) (positive : active = true → 0 < ctx.index (.var report.rank))
    (bounded : ctx.index (.var report.rank) ≤ limit) :
    SourceFuel.ready (expandBody calls ctx program) = true := by
  induction admitted generalizing ctx with
  | nop => rfl
  | leaf leaf =>
      rename_i body enabled
      cases body <;> simp_all [IsLeaf, expandBody, SourceFuel.ready]
  | seq left right ihLeft ihRight =>
      simp only [expandBody, SourceFuel.ready, ihLeft ctx positive bounded,
        ihRight ctx positive bounded, Bool.and_self]
  | guard inside ih | guardNot inside ih => exact ih ctx positive bounded
  | embed inside ih => exact ih _ positive bounded
  | choice left right ihLeft ihRight =>
      simp only [expandBody]
      split
      · exact ihLeft ctx positive bounded
      · exact ihRight ctx positive bounded
  | nonzero test left right ihLeft ihRight =>
      simp only [expandBody]
      split
      · rename_i selected
        have nz : ctx.index (.var report.rank) ≠ 0 := by
          simp only [GPred.eval, bne_iff_ne] at selected
          change ctx.index _ ≠ 0 at selected
          rwa [test_value test ctx] at selected
        exact ihLeft ctx (by intro _; omega) bounded
      · exact ihRight ctx positive bounded
  | zero test left right ihLeft ihRight =>
      simp only [expandBody]
      split
      · exact ihLeft ctx positive bounded
      · rename_i selected
        have nz : ctx.index (.var report.rank) ≠ 0 := by
          simp only [GPred.eval, beq_iff_eq] at selected
          change ctx.index _ ≠ 0 at selected
          rwa [test_value test ctx] at selected
        exact ihRight ctx (by intro _; omega) bounded
  | range fresh inside ih | headFirst fresh inside ih | descending fresh inside ih =>
      apply (SourceFuel.ready_sequence _).mpr
      intro action member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      apply ih
      · simpa [Context.index, nexpr_eval, fresh] using positive
      · simpa [Context.index, nexpr_eval, fresh] using bounded
  | call edge => exact handled ctx _ _ (positive rfl) bounded edge

structure Certificate (gadgets : PPMGadgetEnv) (report : Report) where
  checked : RecursiveResourceCheck.Certificate report
  gadget : PPMGadget
  found : gadgets.find? (fun g ↦ g.name == report.name) = some gadget
  formals : gadget.params = report.formals
  admitted : Admitted report false gadget.body

def generate (gadgets : PPMGadgetEnv) (report : Report) :
    Option (Certificate gadgets report) := do
  let checked ← RecursiveResourceCheck.generate report
  match found : gadgets.find? (fun g ↦ g.name == report.name) with
  | none => none
  | some gadget =>
      if formals : gadget.params = report.formals then
        return ⟨checked, gadget, found, formals, ← read report false gadget.body⟩
      else none

theorem Certificate.ready (c : Certificate gadgets report) (fuel : Nat) (ctx : Context)
    (bounded : ctx.index (.var report.rank) ≤ fuel) :
    SourceFuel.ready (expand gadgets fuel ctx c.gadget.body) = true := by
  induction fuel generalizing ctx with
  | zero =>
      apply body_ready c.admitted _ 0 ?_ ctx (by simp) bounded
      intro caller args placement positive small edge
      omega
  | succ fuel ih =>
      apply body_ready c.admitted _ (fuel + 1) ?_ ctx (by simp) bounded
      intro caller args placement positive small edge
      have arity : c.gadget.params.length = args.length :=
        c.formals ▸ ((c.checked.edges edge.targets edge.member).1.trans edge.matched.length.symm)
      simp only [c.found, arity, ↓reduceIte]
      apply ih
      rw [edge.decreases c.checked caller c.gadget c.formals placement]
      omega

theorem Certificate.call_ready (c : Certificate gadgets report) (ctx : Context)
    (args : List GExpr) (placement : MapExpr) (arity : c.gadget.params.length = args.length) :
    SourceFuel.ready (expand gadgets
      ((ctx.called c.gadget args placement).index (.var report.rank) + 1) ctx
      (.call report.name args placement)) = true := by
  simp only [expand, expandBody, c.found, arity, ↓reduceIte]
  exact c.ready _ _ (Nat.le_refl _)

theorem Certificate.call_stable (c : Certificate gadgets report) (ctx : Context)
    (args : List GExpr) (placement : MapExpr) (arity : c.gadget.params.length = args.length)
    (extra : Nat) :
    expand gadgets ((ctx.called c.gadget args placement).index (.var report.rank) + 1 + extra)
      ctx (.call report.name args placement) =
    expand gadgets ((ctx.called c.gadget args placement).index (.var report.rank) + 1)
      ctx (.call report.name args placement) :=
  SourceFuel.expand_add gadgets _ extra ctx _ (c.call_ready ctx args placement arity)

#verify_clean argument
#verify_clean Argument.value
#verify_clean Arguments.length
#verify_clean Arguments.values
#verify_clean Arguments.called
#verify_clean edge
#verify_clean Edge.decreases
#verify_clean read
#verify_clean test_value
#verify_clean body_ready
#verify_clean generate
#verify_clean Certificate.ready
#verify_clean Certificate.call_ready
#verify_clean Certificate.call_stable

end FormalRV.Compile.ReportedSourceConstruction
