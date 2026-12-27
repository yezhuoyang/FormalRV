import FormalRV.Compile.Lowering.Scoped.ScopedResourceContext

/-!
# Measurement lowering facts from generated contexts

This module derives logical-index bounds, grounded operands, checked relocated surgery and record freshness
for accepted measurement lowering from the generated compiler contexts (`factor_logical`, `logical`,
`asPauli`, `ordinary`). `matched` constructs the source matcher under the local `Conditions`.
-/

namespace FormalRV.Compile.ScopedMeasurementReplay

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock LFactor LTarget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

theorem factor_logical (code : CodeBlock) (positive : 0 < code.k) (env : Environment)
    (family : String) (base : IdxExpr) (ports : List ScopedPortRelocation.Export)
    (source : PFactorS) (target : LFactor)
    (accepted : ScopedPortRelocation.lower code family base ports source = .ok target) :
    env.eval target.logical < code.k := by
  cases indexed : SourceIndex.lower source.qubit with
  | none => simp [ScopedPortRelocation.lower, indexed] at accepted
  | some index =>
      cases reg : source.reg with
      | q =>
          simp [ScopedPortRelocation.lower, indexed, reg, Except.pure, Pure.pure] at accepted
          subst target
          exact Nat.mod_lt _ positive
      | anc =>
          cases found : ScopedPortRelocation.resolve index ports with
          | error message => simp [ScopedPortRelocation.lower, indexed, reg, found] at accepted
          | ok pair =>
              simp [ScopedPortRelocation.lower, indexed, reg, found, Except.bind, Bind.bind,
                Except.pure, Pure.pure] at accepted
              subst target
              exact positive

theorem logical (cfg : LocalLowering.Config) (positive : 0 < cfg.code.k) (env : Environment)
    (ports : List ScopedPortRelocation.Export) (source : List PFactorS) (target : LTarget)
    (accepted : ScopedLeafLowering.factors cfg ports source = .ok target) :
    ∀ f ∈ target, env.eval f.logical < cfg.code.k := by
  induction source generalizing target with
  | nil => cases Except.ok.inj accepted; simp
  | cons head rest ih =>
      change (head :: rest).mapM
        (ScopedPortRelocation.lower cfg.code cfg.dataFamily cfg.base ports) = .ok target at accepted
      cases hh : ScopedPortRelocation.lower cfg.code cfg.dataFamily cfg.base ports head with
      | error message => simp [List.mapM_cons, hh, Except.bind, Bind.bind] at accepted
      | ok first =>
          cases ht : rest.mapM
              (ScopedPortRelocation.lower cfg.code cfg.dataFamily cfg.base ports) with
          | error message =>
              simp [List.mapM_cons, hh, ht, Except.bind, Bind.bind] at accepted
          | ok tail =>
              have equal : first :: tail = target := by
                simpa [List.mapM_cons, hh, ht, Except.bind, Bind.bind, Except.pure, Pure.pure]
                  using! accepted
              subst target
              intro f member
              rcases List.mem_cons.mp member with rfl | member
              · exact factor_logical cfg.code positive env cfg.dataFamily cfg.base ports head f hh
              · exact ih tail ht f member

structure Conditions (cfg : LocalLowering.Config) (env : Environment)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (decls : List (String × String × Nat)) (target : LTarget) : Prop where
  nonempty : target ≠ []
  declared : (LocalLowering.typeName target, cfg.code.name, target.length) ∈ decls
  commuting : (TranslationValidation.groundTarget env
    (LogicalRelocation.target offset.logical above target)).Pairwise
      TranslationValidation.factorsCommute

theorem matched (result : ScopedLeafEmission.Result cfg before.position.bindings
    before.position.position (.measP source destination))
    (valid : ScopedCursorContext.Invariant cfg offset above env ctx before cursor)
    (resources : ScopedResourceContext.Invariant cfg env offset before cursor)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : Conditions cfg env offset above decls result.surgery.factors) :
    DynamicPreparationMatch.Matched cfg.code decls (.leaf ctx (.measP source destination))
      (ScopedLeafSyntax.action cfg (ScopedResourceWindows.position before)
        offset above env result.op)
      cursor (ScopedCursorContext.update result offset above env cursor) := by
  obtain ⟨target, index, lowered, indexed, operation⟩ := ScopedLeafEmission.measurement_shape result
  have targetEq : result.surgery.factors = target :=
    Except.ok.inj (result.surgery.accepted.symm.trans lowered)
  have sourceIndex := valid.scope.index env ctx cursor cfg.base _ destination.idx index indexed
  have checked := result.checked offset above depth env allocated imports decls data positive rounds
    conditions.nonempty conditions.declared conditions.commuting
    (logical cfg positive env before.position.bindings.ports source result.surgery.factors
      result.surgery.accepted)
    resources.physicalFloor resources.recordFloor resources.syndromeFloor
  rw [targetEq] at checked
  simp only [ScopedCursorContext.update, operation, ScopedLeafSyntax.action]
  rw [← sourceIndex]
  apply PreparationMatch.Atom.ordinary
  apply ExecutionMatch.Atom.measP
  · apply (TranslationValidation.Protocol.check_iff _ _ _ _).mpr
    apply ZeroFrame.valid env "LogicalAncilla" _ cfg.code decls
      (resources.names before.position.position.serial)
    exact (TranslationValidation.Protocol.check_iff _ _ _ _).mp checked
  · simp only [RelocatedSurgerySyntax.decoded, ValidationTraversal.CallFrame.protocol,
      ZeroFrame.target]
    apply ScopedPortRelocation.list_sound cfg.code positive env ctx cursor cfg.base
      (before.position.bindings.ports.map (ScopedPortRelocation.move offset.logical above))
      valid.scope valid.family source
    rw [valid.data, ScopedPortRelocation.list_move]
    change Except.map _ (ScopedLeafLowering.factors cfg before.position.bindings.ports source) = _
    rw [lowered]
    rfl
  · exact ScopedResourceContext.fresh resources above target rounds

def asPauli (result : ScopedLeafEmission.Result cfg caller position (.meas qubit destination)) :
    ScopedLeafEmission.Result cfg caller position
      (.measP (ExecutionMatch.ordinaryFactors qubit) ⟨destination, .c⟩) :=
  ⟨result.op, result.accepted⟩

theorem ordinary (result : ScopedLeafEmission.Result cfg before.position.bindings
    before.position.position (.meas qubit destination))
    (valid : ScopedCursorContext.Invariant cfg offset above env ctx before cursor)
    (resources : ScopedResourceContext.Invariant cfg env offset before cursor)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : Conditions cfg env offset above decls (asPauli result).surgery.factors) :
    DynamicPreparationMatch.Matched cfg.code decls (.leaf ctx (.meas qubit destination))
      (ScopedLeafSyntax.action cfg (ScopedResourceWindows.position before)
        offset above env result.op)
      cursor (ScopedCursorContext.update result offset above env cursor) := by
  have h := matched (asPauli result) valid resources allocated imports data positive rounds
    conditions
  obtain ⟨target, index, _, indexed, operation⟩ :=
    ScopedLeafEmission.measurement_shape (asPauli result)
  change result.op = .measure target .c index at operation
  have sourceIndex := valid.scope.index env ctx cursor cfg.base _ destination index indexed
  simp only [asPauli, ScopedCursorContext.update, operation, ScopedLeafSyntax.action,
    ← sourceIndex] at h ⊢
  cases h with
  | ordinary h =>
      cases h with
      | measP protocol factors fresh => exact .ordinary (.meas protocol factors fresh)

#verify_clean factor_logical
#verify_clean logical
#verify_clean matched
#verify_clean asPauli
#verify_clean ordinary

end FormalRV.Compile.ScopedMeasurementReplay
