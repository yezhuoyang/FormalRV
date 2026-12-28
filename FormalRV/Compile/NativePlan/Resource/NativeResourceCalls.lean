import FormalRV.Compile.NativePlan.Resource.NativeResourceComposition

/-!
# Native resource calls derived from call admission

This module turns an accepted native call check into the facts the resource composition needs about
a call. In `NativePlanCalls`, `summary_initial` and `summary_widths` read the callee root's zero
entry resources and its exit widths off `summaryCheck`, `SummaryRoot` packages them with the
recursive-scope guard, and `checked_summary` extracts the summary check from `localCheck`. In
`NativeResourceCalls`, `resolved` and `hidden_shape` decode the actual call and its hidden base
arguments, and `call` and `call_from_root` build the active call from the native checks and the
callee's induction hypothesis.
-/

namespace FormalRV.Compile.NativePlanCalls
open FormalRV.QParamQEC.Syntax TranslationValidation NativeLoweringPlan NativePlanReservations
open FormalRV.QEC.Parametric (IdxExpr)

theorem summary_initial (accepted : summaryCheck roots owner params args c = true)
    (found : roots.find? (fun entry ↦ entry.1 == some c.name) = some (rootOwner, root)) :
    sameResources root.step.before.resources zero = true := by
  simp only [summaryCheck, found, Bool.and_eq_true] at accepted
  exact accepted.1

/-- Both ordinary and recursive call widths are the numerical exit cursors of the
checked root body. Recursive formulas are justified by the accepted layout certificate. -/
theorem summary_widths (accepted : summaryCheck roots owner params args c = true)
    (found : roots.find? (fun entry ↦ entry.1 == some c.name) = some (rootOwner, root))
    (env : Environment) :
    (coordinates c.widths).map env.eval =
      (coordinates root.step.after.resources).map env.eval := by
  cases rankSelected : c.selfRank with
  | none =>
      simp only [summaryCheck, found, rankSelected, Bool.and_eq_true] at accepted
      obtain ⟨hs, hp, hl, hr⟩ := NativePlanMeasurements.resources_eval accepted.2.2 env
      simp only [coordinates, List.map_cons, List.map_nil, hs, hp, hl, hr]
  | some rank =>
      cases reportSelected : c.recursion with
      | none => simp [summaryCheck, found, rankSelected, reportSelected] at accepted
      | some report =>
          simp only [summaryCheck, found, rankSelected, reportSelected, Option.any_some,
            Bool.and_eq_true, and_assoc, beq_iff_eq] at accepted
          obtain ⟨_, _, _, _, _, _, _, _, rows, layout, _⟩ := accepted
          have certificate := (RecursiveResourceCheck.checkLayout
            ⟨report, coordinates root.step.after.resources⟩).get layout
          rw [rows, List.map_map]
          exact (certificate.all_cursors env).symm

structure SummaryRoot (roots : List (Option String × Plan)) (c : Callee) where
  owner : Option String
  root : Plan
  found : roots.find? (fun entry ↦ entry.1 == some c.name) = some (owner, root)
  initial : sameResources root.step.before.resources zero = true
  widths : ∀ env : Environment, (coordinates c.widths).map env.eval =
    (coordinates root.step.after.resources).map env.eval
  guardChecked : ∀ rank, c.selfRank = some rank →
    QecRecursiveScope.check c.name rank false root.step.target = true

def summaryRoot (accepted : summaryCheck roots owner params args c = true) :
    SummaryRoot roots c := by
  cases found : roots.find? (fun entry ↦ entry.1 == some c.name) with
  | none => simp [summaryCheck, found] at accepted
  | some entry =>
      exact ⟨entry.1, entry.2, found, summary_initial accepted found,
        summary_widths accepted found, fun _ rank ↦ summary_recursive_scope accepted rank found⟩

variable {code : String}

theorem checked_summary (accepted : localCheck source target roots owner p = true)
    (sourceCall : p.step.source = .call name sourceArgs placement)
    (targetCall : p.step.target = .call emitted args) (selected : p.step.callee = some c)
    (sourceFound : source.gadgets.find? (fun g ↦ g.name == name) = some sg)
    (targetFound : target.gadgets.find? (fun g ↦ g.gname == name) = some tg)
    (families : target.progFormals = [.fam code dw df, .fam code' lw lf]) :
    summaryCheck roots owner sg.params (args.take sg.params.length) c = true := by
  simp only [localCheck, sourceCall, targetCall, selected, sourceFound, targetFound,
    families, Bool.and_eq_true] at accepted
  exact accepted.1.1.2

#verify_clean summary_initial
#verify_clean summary_widths
#verify_clean summaryRoot
#verify_clean checked_summary
end FormalRV.Compile.NativePlanCalls

/-! Derive actual call decoding and resource entry/return from native call admission.
The only recursive certificate input is the actual callee body in the derived context.
All scalar actuals are evaluated in the caller, including normalized hidden base arguments. -/
namespace FormalRV.Compile.NativeResourceCalls
open FormalRV.QParamQEC.Syntax TranslationValidation NativeLoweringPlan
open NativePlanWindows NativeResourceComposition ReservationTraversal
open NativePlanReservations (zero)
open FormalRV.QEC.Parametric (IdxExpr)

theorem hidden_shape (accepted : NativePlanCalls.hiddenCheck s args df lf = true) :
    ∃ b : CallConvention.Bases, args = b.indices ++ [.var df, .var lf] := by
  unfold NativePlanCalls.hiddenCheck at accepted
  split at accepted
  · rename_i db pa la sy re actualDf actualLf
    simp only [Bool.and_eq_true, beq_iff_eq] at accepted
    refine ⟨⟨db, pa, la, sy, re⟩, ?_⟩
    simp only [CallConvention.Bases.indices, accepted.1.2, accepted.2, List.cons_append,
      List.nil_append]
  · contradiction

theorem hidden_entry (b : CallConvention.Bases)
    (accepted : NativePlanCalls.hiddenCheck s (b.indices ++ [.var df, .var lf]) df lf = true)
    (ctx : TargetExecution.Context) (params : List String) (actuals : List IdxExpr) :
    CallConvention.enter ctx params actuals b = CallConvention.enter ctx params actuals
      (callBases s.before.wireOffset s.before.resources) := by
  have values := NativePlanCalls.hidden_values accepted ctx.environment
  simp only [CallConvention.enter, CallConvention.environment, CallConvention.Bases.indices,
    callBases, List.map_cons, List.map_nil, values.1, values.2.1, values.2.2.1,
    values.2.2.2.1, values.2.2.2.2]

variable {code : String}

theorem resolved (accepted : NativePlanCalls.localCheck source target roots owner p = true)
    (sourceCall : p.step.source = .call name sourceArgs placement)
    (targetCall : p.step.target = .call emitted args) (selected : p.step.callee = some c)
    (sourceFound : source.gadgets.find? (fun g ↦ g.name == name) = some sg)
    (targetFound : target.gadgets.find? (fun g ↦ g.gname == name) = some tg)
    (families : target.progFormals = [.fam code dw df, .fam code' lw lf])
    (ctx : TargetExecution.Context)
    (dataFamily : ctx.environment.dataFamily = df) (logicalFamily : ctx.logicalFamily = lf) :
    TargetExecution.called target.gadgets ctx emitted args =
      .ok (CallConvention.enter ctx sg.params (args.take sg.params.length)
        (callBases p.step.before.wireOffset p.step.before.resources), tg) := by
  simp only [NativePlanCalls.localCheck, sourceCall, targetCall, selected, sourceFound,
    targetFound, families, Bool.and_eq_true, and_assoc, beq_iff_eq] at accepted
  obtain ⟨nameEq, _, _, arity, _, _, _, _, shape, hidden, _, _, _⟩ := accepted
  obtain ⟨dataWidth, logicalWidth, formals⟩ : ∃ dataWidth logicalWidth,
      tg.gformals = CallConvention.formals sg.params code df lf dataWidth logicalWidth := by
    split at shape
    · simp only [Bool.and_eq_true, beq_iff_eq] at shape
      exact ⟨_, _, shape.2⟩
    · contradiction
  obtain ⟨b, suffix⟩ := hidden_shape hidden
  have actual : args = CallConvention.actuals (args.take sg.params.length) b df lf := by
    rw [CallConvention.actuals, List.append_assoc, ← suffix]
    exact (List.take_append_drop sg.params.length args).symm
  have entered := hidden_entry b (suffix ▸ hidden) ctx sg.params (args.take sg.params.length)
  have resolution := CallConvention.resolved target.gadgets ctx name tg sg.params
    (args.take sg.params.length) b code dataWidth logicalWidth targetFound
    (by simpa only [dataFamily, logicalFamily] using formals)
    (by simp [List.length_take, arity])
  rw [dataFamily, logicalFamily, ← actual, entered] at resolution
  simpa only [nameEq] using resolution

/-- Construct an active call from native checks and the callee induction hypothesis.
The active-rank premise is trivial for ordinary calls and supplied by recursive control. -/
def call (accepted : NativePlanCalls.localCheck source target roots owner p = true)
    (sourceCall : p.step.source = .call name sourceArgs placement)
    (targetCall : p.step.target = .call emitted args) (selected : p.step.callee = some c)
    (sourceFound : source.gadgets.find? (fun g ↦ g.name == name) = some sg)
    (targetFound : target.gadgets.find? (fun g ↦ g.gname == name) = some tg)
    (families : target.progFormals = [.fam code dw df, .fam code' lw lf])
    (dataFamily : ctx.environment.dataFamily = df) (logicalFamily : ctx.logicalFamily = lf)
    (active : c.selfRank.any (fun name ↦ ctx.environment.eval (.var name) == 0) = false)
    (body :
      let inside := CallConvention.enter ctx sg.params (args.take sg.params.length)
        (callBases p.step.before.wireOffset p.step.before.resources)
      Certificate target.gadgets budget fuel inside tg.gbody.spine
        (bases inside.environment inside.frame zero)
        (bases inside.environment inside.frame c.widths))
    (tail : Certificate target.gadgets budget (fuel + 1) ctx rest
      (bases ctx.environment ctx.frame p.step.after.resources) finish) :
    Certificate target.gadgets (budget + 1) (fuel + 1) ctx
      (p.step.target.spine ++ rest) (bases ctx.environment ctx.frame p.step.before.resources)
      finish := by
  rw [targetCall]
  refine ⟨.seq body.tree tail.tree,
    .call (resolved accepted sourceCall targetCall selected sourceFound targetFound families
      ctx dataFamily logicalFamily) body.decoded tail.decoded, .seq ?_ tail.resources⟩
  exact call_derivation_active ctx sg.params (args.take sg.params.length)
    p.step.before.wireOffset p.step.before.resources c.widths p.step.after.resources
    (NativePlanCalls.checked_widths accepted sourceCall targetCall selected sourceFound
      targetFound families) c.selfRank active
    (NativePlanCalls.checked_cursor accepted sourceCall targetCall selected sourceFound
      targetFound families) body.resources

theorem summary_bases (summary : NativePlanCalls.SummaryRoot roots c)
    (env : Environment) (frame : ValidationTraversal.CallFrame) :
    bases env frame c.widths = bases env frame summary.root.step.after.resources := by
  have same := summary.widths env
  simp only [NativePlanCalls.coordinates, List.map_cons, List.map_nil, List.cons.injEq] at same
  rcases same with ⟨hs, hp, hl, hr, _⟩
  simp only [bases, hs, hp, hl, hr]

/-- Consume the induction hypothesis for the checked root, with its own entry and exit
cursors. The native summary supplies width equality and protection of zero-rank calls. -/
def call_from_root (accepted : NativePlanCalls.localCheck source target roots owner p = true)
    (sourceCall : p.step.source = .call name sourceArgs placement)
    (targetCall : p.step.target = .call emitted args) (selected : p.step.callee = some c)
    (sourceFound : source.gadgets.find? (fun g ↦ g.name == name) = some sg)
    (targetFound : target.gadgets.find? (fun g ↦ g.gname == name) = some tg)
    (families : target.progFormals = [.fam code dw df, .fam code' lw lf])
    (dataFamily : ctx.environment.dataFamily = df) (logicalFamily : ctx.logicalFamily = lf)
    (summary : NativePlanCalls.SummaryRoot roots c)
    (reached : c.selfRank.isSome = true → ∃ rootEnv actuals,
      QecRecursiveScope.Reaches c.name actuals ctx.environment rootEnv summary.root.step.target)
    (body :
      let inside := CallConvention.enter ctx sg.params (args.take sg.params.length)
        (callBases p.step.before.wireOffset p.step.before.resources)
      Certificate target.gadgets budget fuel inside tg.gbody.spine
        (bases inside.environment inside.frame summary.root.step.before.resources)
        (bases inside.environment inside.frame summary.root.step.after.resources))
    (tail : Certificate target.gadgets budget (fuel + 1) ctx rest
      (bases ctx.environment ctx.frame p.step.after.resources) finish) :
    Certificate target.gadgets (budget + 1) (fuel + 1) ctx
      (p.step.target.spine ++ rest) (bases ctx.environment ctx.frame p.step.before.resources)
      finish := by
  have active : c.selfRank.any (fun name ↦ ctx.environment.eval (.var name) == 0) = false := by
    cases rankSelected : c.selfRank with
    | none => rfl
    | some rank =>
        obtain ⟨rootEnv, actuals, visited⟩ := reached (by simp [rankSelected])
        exact QecRecursiveScope.recursive_call_active
          (summary.guardChecked rank rankSelected) visited
  have converted :
      let inside := CallConvention.enter ctx sg.params (args.take sg.params.length)
        (callBases p.step.before.wireOffset p.step.before.resources)
      Certificate target.gadgets budget fuel inside tg.gbody.spine
        (bases inside.environment inside.frame zero)
        (bases inside.environment inside.frame c.widths) := by
    simpa only [same_bases summary.initial, summary_bases summary] using body
  exact call accepted sourceCall targetCall selected sourceFound targetFound families
    dataFamily logicalFamily active converted tail

#verify_clean hidden_shape
#verify_clean hidden_entry
#verify_clean resolved
#verify_clean FormalRV.Compile.NativeResourceCalls.call
#verify_clean summary_bases
#verify_clean call_from_root
end FormalRV.Compile.NativeResourceCalls
