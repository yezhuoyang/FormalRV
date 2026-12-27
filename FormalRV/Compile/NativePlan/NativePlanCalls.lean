import FormalRV.Compile.NativePlan.NativePlanMeasurements
import FormalRV.Compile.Admission.QecRecursiveScope

/-!
# Resource checks for the native call arm

This module checks resources for the actual native call arm. Numeric hidden arguments must be the caller's
entry cursors (`hiddenCheck`, `hidden_values`), and cursor advances use simultaneous substitution of the
selected callee's widths (`finish`, `demand`, `cursor_values`, `widthsCheck`). Ordinary summaries are linked
to their checked root body, and self-call widths to the checked recursive layout report carried by that finite
self-call summary (`summaryCheck`, `summary_recursive_scope`); `reached_demand` gives the full instantiated
reservation at every reached recursive call. `localCheck`, `check` and `checkFile` are the gate. It does not
prove recursive source admission, port and record export resolution, or global allocation freshness.
-/

namespace FormalRV.Compile.NativePlanCalls

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open NativeLoweringPlan NativePlanReservations TranslationValidation

def coordinates (r : Resources) : List IdxExpr :=
  [r.syndrome, r.physical, r.logical, r.records]

def widthsCheck (r : Resources) : Bool :=
  (coordinates r).all fun e ↦
    decide (OperandEnvironmentAgreement.Free ValidationTraversal.hiddenScalarFormals e)

theorem widths_independent (accepted : widthsCheck r = true) (member : e ∈ coordinates r)
    (env : Environment) (params : List String) (args : List IdxExpr)
    (b : CallConvention.Bases) :
    (CallConvention.environment env params args b).eval e =
      env.eval (CallSubstitution.index (params.zip args) e) := by
  rw [CallSubstitution.index_eval]
  exact RecursiveResourceCheck.user_binding env params args b e
    (of_decide_eq_true (List.all_eq_true.mp accepted e member))

def demand (bindings : List (String × IdxExpr)) (rank : Option String) (width : IdxExpr) :
    IdxExpr :=
  let instantiated := CallSubstitution.index bindings width
  match rank with
  | none => instantiated
  | some name => RecursiveResourceCheck.reserve (.var name) instantiated

def finish (start widths : Resources) (bindings : List (String × IdxExpr))
    (rank : Option String) : Resources :=
  ⟨.add start.syndrome (demand bindings rank widths.syndrome),
   .add start.physical (demand bindings rank widths.physical),
   .add start.logical (demand bindings rank widths.logical),
   .add start.records (demand bindings rank widths.records)⟩

theorem demand_eval (env : Environment) (bindings : List (String × IdxExpr))
    (rank : Option String) (width : IdxExpr) :
    env.eval (demand bindings rank width) =
      if rank.any (fun name ↦ env.eval (.var name) == 0) then 0
      else (CallSubstitution.bind env bindings).eval width := by
  cases rank with
  | none => exact CallSubstitution.index_eval env bindings width
  | some name =>
    simp [demand, RecursiveResourceCheck.reserve_eval, CallSubstitution.index_eval]

theorem cursor_values (accepted : sameResources stop (finish start widths bindings rank) = true)
    (env : Environment) :
    env.eval stop.syndrome =
      env.eval start.syndrome + env.eval (demand bindings rank widths.syndrome) ∧
    env.eval stop.physical =
      env.eval start.physical + env.eval (demand bindings rank widths.physical) ∧
    env.eval stop.logical =
      env.eval start.logical + env.eval (demand bindings rank widths.logical) ∧
    env.eval stop.records =
      env.eval start.records + env.eval (demand bindings rank widths.records) :=
  NativePlanMeasurements.resources_eval accepted env

def hiddenCheck (s : Step) (args : List IdxExpr) (dataFamily logicalFamily : String) : Bool :=
  match args with
  | [dataBase, physical, logical, syndrome, records, .var df, .var lf] =>
    equalIndex dataBase s.before.wireOffset &&
    sameResources ⟨syndrome, physical, logical, records⟩ s.before.resources &&
    df == dataFamily && lf == logicalFamily
  | _ => false

theorem hidden_values (accepted : hiddenCheck s
    [db, pa, la, sy, re, .var df, .var lf] dataFamily logicalFamily = true) (env : Environment) :
    env.eval db = env.eval s.before.wireOffset ∧
    env.eval sy = env.eval s.before.resources.syndrome ∧
    env.eval pa = env.eval s.before.resources.physical ∧
    env.eval la = env.eval s.before.resources.logical ∧
    env.eval re = env.eval s.before.resources.records := by
  simp only [hiddenCheck, Bool.and_eq_true] at accepted
  exact ⟨equalIndex_eval accepted.1.1.1 _ _,
    NativePlanMeasurements.resources_eval accepted.1.1.2 env⟩

noncomputable def summaryCheck (roots : List (Option String × Plan))
    (owner : Option String) (params : List String) (args : List IdxExpr) (c : Callee) : Bool :=
  match roots.find? (fun entry ↦ entry.1 == some c.name) with
  | none => false
  | some (_, root) =>
    sameResources root.step.before.resources zero && match c.selfRank with
    | none => decide (c.body = root.step.target) &&
      sameResources c.widths root.step.after.resources
    | some rank => owner == some c.name && c.body == .skip &&
      c.recursion.any fun r ↦
        r.name == c.name && r.formals == params && r.rank == rank &&
        decide (rank ∈ params) && r.actuals.contains args &&
        (coordinates c.widths == r.rows.map (·.solved)) &&
        (RecursiveResourceCheck.checkLayout ⟨r, coordinates root.step.after.resources⟩).isSome &&
        QecRecursiveScope.check c.name rank false root.step.target

theorem summary_recursive_scope
    (accepted : summaryCheck roots owner params args c = true)
    (recursive : c.selfRank = some rank)
    (found : roots.find? (fun entry ↦ entry.1 == some c.name) = some (rootOwner, root)) :
    QecRecursiveScope.check c.name rank false root.step.target = true := by
  simp only [summaryCheck, found, recursive, Bool.and_eq_true] at accepted
  obtain ⟨_, _, report, _, checked⟩ :=
    (show _ ∧ _ ∧ ∃ report, c.recursion = some report ∧
      (report.name == c.name && report.formals == params && report.rank == rank &&
        decide (rank ∈ params) && report.actuals.contains args &&
        (coordinates c.widths == report.rows.map (·.solved)) &&
        (RecursiveResourceCheck.checkLayout
          ⟨report, coordinates root.step.after.resources⟩).isSome &&
        QecRecursiveScope.check c.name rank false root.step.target) = true from
      by simpa only [Option.any_eq_true, and_assoc] using! accepted.2)
  exact (Bool.and_eq_true_iff.mp checked).2

/-- At every reached recursive call, the conditional reservation is the full instantiated
callee width. Positivity comes from the checked emitted body, not an extra rank hypothesis. -/
theorem reached_demand
    (accepted : summaryCheck roots owner params args c = true)
    (recursive : c.selfRank = some rank)
    (found : roots.find? (fun entry ↦ entry.1 == some c.name) = some (rootOwner, root))
    (reached : QecRecursiveScope.Reaches c.name actuals siteEnv env root.step.target)
    (bindings : List (String × IdxExpr)) (width : IdxExpr) :
    siteEnv.eval (demand bindings c.selfRank width) =
      (CallSubstitution.bind siteEnv bindings).eval width := by
  rw [demand_eval, recursive,
    QecRecursiveScope.recursive_call_active
      (summary_recursive_scope accepted recursive found) reached]
  rfl

noncomputable def localCheck (source : SourceFile) (target : File)
    (roots : List (Option String × Plan)) (owner : Option String) (p : Plan) : Bool :=
  match p.step.source with
  | .call name sourceArgs _ =>
    match p.step.target, p.step.callee,
        source.gadgets.find? (fun g ↦ g.name == name),
        target.gadgets.find? (fun g ↦ g.gname == name), target.progFormals with
    | .call emitted args, some c, some sg, some tg,
        [.fam code _ df, .fam code' _ lf] =>
      let n := sg.params.length
      let actuals := args.take n
      emitted == name && c.name == name && sourceArgs.length == n &&
      args.length == n + 7 && code == code' &&
      decide sg.params.Nodup &&
      sg.params.all (fun v ↦ !ValidationTraversal.hiddenScalarFormals.contains v) &&
      c.formals == sg.params ++ ValidationTraversal.hiddenScalarFormals ++ [df, lf] &&
      (match tg.gformals.drop (n + 5) with
        | [.fam gc dw gdf, .fam lc lw glf] => gc == code && lc == code && gdf == df && glf == lf &&
          tg.gformals == CallConvention.formals sg.params code df lf dw lw
        | _ => false) &&
      hiddenCheck p.step (args.drop n) df lf &&
      summaryCheck roots owner sg.params actuals c &&
      widthsCheck c.widths &&
      sameResources p.step.after.resources
        (finish p.step.before.resources c.widths (sg.params.zip actuals) c.selfRank)
    | _, _, _, _, _ => false
  | _ => true

noncomputable def check (source : SourceFile) (target : File)
    (roots : List (Option String × Plan)) (owner : Option String) (p : Plan) : Bool :=
  (NativePlanCoverage.nodes p).all (localCheck source target roots owner)

noncomputable def checkFile (source : SourceFile) (target : File)
    (roots : List (Option String × Plan)) : Bool :=
  NativePlanMeasurements.checkFile source target roots &&
    roots.all (fun entry ↦ check source target roots entry.1 entry.2)

theorem every_node (accepted : check source target roots owner root = true)
    (member : p ∈ NativePlanCoverage.nodes root) :
    localCheck source target roots owner p = true := List.all_eq_true.mp accepted p member

variable {code : CodeBlock}

theorem checked_cursor (accepted : localCheck source target roots owner p = true)
    (sourceCall : p.step.source = .call name sourceArgs placement)
    (targetCall : p.step.target = .call emitted args) (selected : p.step.callee = some c)
    (sourceFound : source.gadgets.find? (fun g ↦ g.name == name) = some sg)
    (targetFound : target.gadgets.find? (fun g ↦ g.gname == name) = some tg)
    (families : target.progFormals = [.fam code dw df, .fam code' lw lf]) :
    sameResources p.step.after.resources (finish p.step.before.resources c.widths
      (sg.params.zip (args.take sg.params.length)) c.selfRank) = true := by
  simp only [localCheck, sourceCall, targetCall, selected, sourceFound, targetFound,
    families, Bool.and_eq_true] at accepted
  exact accepted.2

theorem checked_widths (accepted : localCheck source target roots owner p = true)
    (sourceCall : p.step.source = .call name sourceArgs placement)
    (targetCall : p.step.target = .call emitted args) (selected : p.step.callee = some c)
    (sourceFound : source.gadgets.find? (fun g ↦ g.name == name) = some sg)
    (targetFound : target.gadgets.find? (fun g ↦ g.gname == name) = some tg)
    (families : target.progFormals = [.fam code dw df, .fam code' lw lf]) :
    widthsCheck c.widths = true := by
  simp only [localCheck, sourceCall, targetCall, selected, sourceFound, targetFound,
    families, Bool.and_eq_true] at accepted
  exact accepted.1.2

#verify_clean widths_independent
#verify_clean summary_recursive_scope
#verify_clean reached_demand
#verify_clean checked_widths
#verify_clean demand_eval
#verify_clean cursor_values
#verify_clean hidden_values
#verify_clean every_node
#verify_clean checked_cursor
end FormalRV.Compile.NativePlanCalls
