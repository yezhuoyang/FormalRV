import FormalRV.Compile.NativePlan.NativePlanWindows
import FormalRV.Compile.Target.TargetComposition
import FormalRV.Compile.NativePlan.Resource.NativeResourceAudit

/-!
# Decoding and allocation evidence from native primitive checks

This module constructs decoding and allocation evidence together from the native primitive checks. A
`Certificate` combines both; `empty`, `measurement`, `preparation`, `rotation`, `guard`, `call` and `range`
build it for each construct, with the continuation as the structural induction hypothesis. Protocol bands and
intermediate allocation windows are derived from admission, rather than supplied by the caller.
`Certificate.expanded`, `Certificate.produced` and `Certificate.file_checked` give the resulting decoding and
resource facts.
-/

namespace FormalRV.Compile.NativeResourceComposition
open FormalRV.QParamQEC.Syntax TranslationValidation NativeLoweringPlan
open NativePlanWindows ReservationTraversal

structure Certificate (gadgets : List Gadget) (budget fuel : Nat)
    (ctx : TargetExecution.Context) (input : List Prog) (start finish : Bases) where
  tree : GuardedTargetExecution.Action
  decoded : TargetComposition.Derivation gadgets budget fuel ctx input tree
  resources : Derivation start tree finish

def empty (gadgets : List Gadget) (budget fuel : Nat) (ctx : TargetExecution.Context)
    (base : Bases) : Certificate gadgets (budget + 1) fuel ctx [] base base :=
  ⟨.skip, .nil, .skip base⟩

variable {code : CodeBlock}

def measurement
    (accepted : NativePlanMeasurements.bodyCheck code decls s body = true)
    (tail : Certificate gadgets budget fuel ctx rest
      (bases ctx.environment ctx.frame s.after.resources) finish) :
    Certificate gadgets (budget + 1) fuel ctx (body.spine ++ rest)
      (bases ctx.environment ctx.frame s.before.resources) finish := by
  cases parsed : read body with
  | none => simp [NativePlanMeasurements.bodyCheck, parsed] at accepted
  | some protocol =>
    cases generated : NativePlanMeasurements.generate code decls
        s.before.resources s.after.resources protocol with
    | none => simp [NativePlanMeasurements.bodyCheck, parsed, generated] at accepted
    | some valid =>
      rw [read_sound body protocol parsed]
      exact ⟨.seq (.atom (.measurement ctx.environment
        (ctx.frame.protocol ctx.logicalFamily protocol))) tail.tree,
        .protocol protocol tail.decoded,
        .seq (measurement_derivation valid ctx.environment ctx.frame ctx.logicalFamily)
          tail.resources⟩

def preparationInstructions (species : FormalRV.QParamPPM.MagicSpecies) (band : Band) : List Prog :=
  [.stmt (.alloc .logical band), .stmt (match species with
    | .tState => .magic .tState (.lit 1) (some band)
    | .cczState => .magic .cczState (.lit 1) (some band)
    | .yState => .prepState .yPlus band)]

theorem preparation_band
    (shape : NativePlanCoverage.preparationShape species target = true) :
    ∃ band, target.spine = preparationInstructions species band := by
  cases species <;> simp only [NativePlanCoverage.preparationShape] at shape
  all_goals split at shape <;> simp_all [beq_iff_eq, preparationInstructions]

noncomputable def preparation (species : FormalRV.QParamPPM.MagicSpecies)
    (shape : NativePlanCoverage.preparationShape species s.target = true)
    (reserved : NativePlanReservations.preparationCheck s
      (match species with | .cczState => 3 | _ => 1) = true)
    (tail : Certificate gadgets budget fuel ctx rest
      (bases ctx.environment ctx.frame s.after.resources) finish) :
    Certificate gadgets (budget + 1) fuel ctx (s.target.spine ++ rest)
      (bases ctx.environment ctx.frame s.before.resources) finish := by
  let band := Classical.choose (preparation_band shape)
  have actual := Classical.choose_spec (preparation_band shape)
  change s.target.spine = preparationInstructions species band at actual
  rw [actual]
  refine ⟨.seq (.atom (.preparation species ctx.logicalFamily
    ((ValidationTraversal.offsetBand ctx.frame.logical band).at ctx.environment))) tail.tree,
    ?_, .seq (.atom (preparation_windows _ reserved actual ctx.environment ctx.frame species
      ctx.logicalFamily)) tail.resources⟩
  cases species <;> refine .preparation ?_ tail.decoded
  all_goals
    simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
      Environment.eval, nexpr_eval,
      Except.bind, Bind.bind, Except.pure, Pure.pure]
    rfl

def rotation (s : Step) (r : PpmRotSpec) (actual : s.target = .stmt (.ppmRot r))
    (admitted : NativePlanAllocation.localCheck (.node s []) = true)
    (tail : Certificate gadgets budget fuel ctx rest
      (bases ctx.environment ctx.frame s.after.resources) finish) :
    Certificate gadgets (budget + 1) fuel ctx (s.target.spine ++ rest)
      (bases ctx.environment ctx.frame s.before.resources) finish := by
  simp only [NativePlanAllocation.localCheck, Plan.step, actual, Bool.and_eq_true] at admitted
  rw [actual]
  refine ⟨.seq (.atom (.rotation {
    negative := r.rneg, exponent := ctx.environment.eval r.rexp,
    magic := ctx.environment.eval r.rmagic,
    ancilla := (ValidationTraversal.offsetBand ctx.frame.physical r.ranc).at ctx.environment,
    records := (ValidationTraversal.offsetBand ctx.frame.record r.rbits).at ctx.environment,
    rounds := ctx.environment.eval r.rrounds, commuting := r.rcommuting,
    factors := ctx.target r.raxis })) tail.tree,
    .primitive (.rotation r) ?_ tail.decoded,
    .seq (.atom (rotation_windows r admitted.1 admitted.2.1 admitted.2.2
      ctx.environment ctx.frame ctx.logicalFamily)) tail.resources⟩
  simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
    Except.bind, Bind.bind, Except.pure, Pure.pure]

def guard (selected : selectors.mapM ctx.selector = .ok pairs)
    (inside : Certificate gadgets budget fuel ctx body.spine start middle)
    (tail : Certificate gadgets budget fuel ctx rest middle finish) :
    Certificate gadgets (budget + 1) fuel ctx (.guard selectors body :: rest) start finish :=
  ⟨.seq (.guard pairs inside.tree) tail.tree,
    .guard selected inside.decoded tail.decoded, .seq (.guard inside.resources) tail.resources⟩

def call (resolved : TargetExecution.called gadgets ctx name args = .ok (inside, gadget))
    (body : Certificate gadgets budget fuel inside gadget.gbody.spine start middle)
    (tail : Certificate gadgets budget (fuel + 1) ctx rest middle finish) :
    Certificate gadgets (budget + 1) (fuel + 1) ctx (.call name args :: rest) start finish :=
  ⟨.seq body.tree tail.tree, .call resolved body.decoded tail.decoded,
    .seq body.resources tail.resources⟩

def range (cursor : Nat → Bases)
    (steps : ∀ i < ctx.environment.eval hi - ctx.environment.eval lo,
      Certificate gadgets budget fuel { ctx with environment := { ctx.environment with
        vars := (name, ctx.environment.eval lo + i) :: ctx.environment.vars } }
        body.spine (cursor i) (cursor (i + 1)))
    (tail : Certificate gadgets budget fuel ctx rest
      (cursor (ctx.environment.eval hi - ctx.environment.eval lo)) finish) :
    Certificate gadgets (budget + 1) fuel ctx (.forRange name lo hi body :: rest)
      (cursor 0) finish := by
  let trees i := if inside : i < ctx.environment.eval hi - ctx.environment.eval lo then
    (steps i inside).tree else .skip
  refine ⟨.seq (GuardedTargetExecution.sequence
    ((List.range (ctx.environment.eval hi - ctx.environment.eval lo)).map trees)) tail.tree,
    .range trees ?_ tail.decoded, .seq (ReservationTraversal.sequence cursor trees _ ?_)
      tail.resources⟩
  · intro i inside
    simpa only [trees, dite_eq_left inside] using! (steps i inside).decoded
  · intro i inside
    simpa only [trees, dite_eq_left inside] using! (steps i inside).resources

theorem Certificate.expanded (c : Certificate gadgets budget fuel ctx input start finish) :
    GuardedTargetExecution.expand gadgets budget fuel ctx input = .ok c.tree :=
  c.decoded.expands

theorem Certificate.produced (c : Certificate gadgets budget fuel ctx input start finish) :
    ∃ result, ReservationProducer.certify start c.tree = some result ∧
      Ordered result.after finish :=
  ReservationProducer.complete c.resources (Ordered.refl _)

theorem Certificate.file_checked
    (c : Certificate target.gadgets budget fuel { environment := env } target.body.spine {} finish)
    (headerChecked : ValidationTraversal.validateHeader source target env = .ok header)
    (physicalDeclared : target.progAnc = some physical)
    (classicalDeclared : target.progC = some classical)
    (capacity : NativeResourceAudit.within finish
      ⟨env.eval physical, env.eval classical, env.eval classical, header.logicalAncillas⟩ = true) :
    (NativeResourceAudit.certify source target env budget fuel).isOk = true :=
  NativeResourceAudit.complete headerChecked physicalDeclared classicalDeclared c.expanded
    c.resources (NativeResourceAudit.within_sound capacity)

#verify_clean empty
#verify_clean measurement
#verify_clean preparation_band
#verify_clean preparation
#verify_clean rotation
#verify_clean guard
#verify_clean call
#verify_clean range
#verify_clean Certificate.expanded
#verify_clean Certificate.produced
#verify_clean Certificate.file_checked
end FormalRV.Compile.NativeResourceComposition
