import FormalRV.Compile.Lowering.Scoped.Leaf.ScopedLeafLowering

/-!
# Emission of executable scoped leaves

This module emits executable scoped leaves: `lower` produces a `Result` with its instructions, resource
positions and returned ports (`Result.after`, `Result.bindings`, `Result.instructions`, `Result.ports`).
Prepared parents retain their origins until relocation, and their demand advances both the syndrome and
physical workspace cursors (`Result.bounded`, `Result.ordered`, `Result.allocated`, `physical_stop`,
`syndrome_stop`, `record_stop`); imported record families survive the leaf return. `acceptance`,
`Result.surgery`, `Result.measurement_instructions`, `Result.decoding` and `Result.checked` connect the
emission to the accepted leaf and its decoding.
-/

namespace FormalRV.Compile.ScopedLeafEmission

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment Protocol)
open LocalLowering (Config State Op)
open ScopedRecursiveContext (entry finish)

def protocol (cfg : Config) (state : State) (target : LTarget) : Protocol :=
  SurgeryEmission.emit cfg.code target (LocalLowering.typeName target)
    (cfg.dataFamily ++ "Merged" ++ toString state.serial) state.physical state.syndrome state.record
      (LogicalRelocation.width cfg.code target)

def instructions (cfg : Config) (state : State) : Op → List Prog
  | .measure target _ _ => (protocol cfg state target).instructions
  | op => LocalLowering.instructions cfg state op

def next (cfg : Config) (state : State) (op : Op) : State :=
  match op with
  | .measure target _ _ =>
      { LocalLowering.next cfg state op with
        physical := .add (.add state.physical (.lit (1 + 2 * cfg.code.d)))
          (LogicalRelocation.width cfg.code target)
        syndrome := .add state.syndrome (LogicalRelocation.width cfg.code target) }
  | _ => LocalLowering.next cfg state op

theorem next_bindings (cfg : Config) (state : State) (op : Op) :
    (next cfg state op).bindings = (LocalLowering.next cfg state op).bindings := by
  cases op <;> rfl

structure Result (cfg : Config) (caller : ScopedAllocationContext.State) (position : State)
    (source : QParamPPMAST) where
  op : Op
  accepted : ScopedLeafLowering.leaf cfg (entry caller position) caller.ports source = .ok op

def lower (cfg : Config) (caller : ScopedAllocationContext.State) (position : State)
    (source : QParamPPMAST) : Except Unit (Result cfg caller position source) :=
  match accepted : ScopedLeafLowering.leaf cfg (entry caller position) caller.ports source with
  | .error message => .error message
  | .ok op => .ok ⟨op, accepted⟩

def Result.after (result : Result cfg caller position source) : State :=
  next cfg (entry caller position) result.op

def Result.bindings (result : Result cfg caller position source) (depth : Nat) :
    ScopedAllocationContext.State := finish caller depth (entry caller position) result.after

def Result.instructions (result : Result cfg caller position source) : List Prog :=
  ScopedLeafEmission.instructions cfg (entry caller position) result.op

theorem acceptance (cfg : Config) (caller : ScopedAllocationContext.State) (position : State)
    (source : QParamPPMAST) (family : cfg.ancillaFamily = "LogicalAncilla") :
    (lower cfg caller position source).isOk =
      (LocalLowering.leaf cfg (entry caller position) source).isOk := by
  have same := ScopedLeafLowering.acceptance cfg (entry caller position) caller.ports
    family rfl source
  unfold lower
  split <;> rename_i value equal <;> simpa only [equal] using! same

theorem Result.bounded (result : Result cfg caller position source) (env : Environment) :
    ScopedLoweringBounds.Bounded env (entry caller position) result.after := by
  have bounded := ScopedLoweringBounds.step cfg env (entry caller position) result.op
  simpa only [ScopedLoweringBounds.Bounded, ChoiceContext.ports, Result.after, next_bindings]
    using! bounded

theorem Result.ordered (result : Result cfg caller position source) (env : Environment) :
    env.eval caller.next ≤ env.eval result.after.bindings.next := by
  have ordered := (LocalLowering.step_growth cfg env (entry caller position) result.op).reserved
  change env.eval caller.next ≤ env.eval (next cfg (entry caller position) result.op).bindings.next
  rw [next_bindings, ordered]
  exact Nat.le_add_right _ _

theorem Result.allocated (result : Result cfg caller position source)
    (valid : ScopedAllocationContext.Allocated env above depth caller) :
    ScopedAllocationContext.Allocated env above depth (result.bindings depth) :=
  ScopedRecursiveContext.allocated valid (entry caller position) result.after rfl
    (result.bounded env) (result.ordered env)

theorem Result.ports (result : Result cfg caller position source) (depth : Nat) :
    ScopedPortRelocation.erase (result.bindings depth).ports = result.after.bindings.ports := by
  apply ScopedRecursiveContext.ports_erase caller depth (entry caller position) result.after rfl
  simpa only [Result.after, next_bindings] using!
    (LocalLowering.step_growth cfg ({} : Environment) (entry caller position) result.op).ports

theorem measurement_shape (result : Result cfg caller position (.measP source destination)) :
    ∃ target index, ScopedLeafLowering.factors cfg caller.ports source = .ok target ∧
      SourceIndex.lower destination.idx = some index ∧
      result.op = .measure target destination.reg index := by
  have accepted := result.accepted
  cases hf : ScopedLeafLowering.factors cfg caller.ports source with
  | error message =>
      simp [ScopedLeafLowering.leaf, ScopedLeafLowering.measurement, hf,
        Except.bind, Bind.bind] at accepted
  | ok target =>
      cases hi : SourceIndex.lower destination.idx with
      | none =>
          simp [ScopedLeafLowering.leaf, ScopedLeafLowering.measurement, hf, hi,
            Except.bind, Bind.bind] at accepted
      | some index =>
          exact ⟨target, index, rfl, rfl, by
            simpa [ScopedLeafLowering.leaf, ScopedLeafLowering.measurement, hf, hi,
              Except.bind, Bind.bind, Except.pure, Pure.pure] using! accepted.symm⟩

def Result.surgery (result : Result cfg caller position (.measP source destination)) :
    ScopedSurgeryLowering.Result cfg.code cfg.dataFamily cfg.base caller.ports source := by
  cases hf : ScopedLeafLowering.factors cfg caller.ports source with
  | error message =>
      exfalso
      obtain ⟨target, _, accepted, _⟩ := measurement_shape result
      simp [hf] at accepted
  | ok target => exact ⟨target, hf⟩

theorem Result.surgery_op (result : Result cfg caller position (.measP source destination)) :
    ∃ index, result.op = .measure result.surgery.factors destination.reg index := by
  obtain ⟨target, index, accepted, _, shape⟩ := measurement_shape result
  have equal : result.surgery.factors = target :=
    Except.ok.inj (result.surgery.accepted.symm.trans accepted)
  exact ⟨index, by simpa only [equal] using! shape⟩

theorem Result.measurement_instructions
    (result : Result cfg caller position (.measP source destination)) :
    result.instructions =
      (protocol cfg (entry caller position) result.surgery.factors).instructions := by
  obtain ⟨index, shape⟩ := result.surgery_op
  simp only [Result.instructions, shape, ScopedLeafEmission.instructions]

def Result.decoding (result : Result cfg caller position (.measP source destination))
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets 2 fuel (CheckedExecution.targetContext env)
      (result.instructions.map (ProgramRelocation.program offset above))
      (.seq (.atom (.measurement env (RelocatedSurgerySyntax.decoded
        (ProgramRelocation.protocol offset above
          (protocol cfg (entry caller position) result.surgery.factors))))) .skip) := by
  rw [result.measurement_instructions]
  exact RelocatedSurgerySyntax.relocated_decoding _ offset above env gadgets fuel 1 [] .skip .nil

theorem Result.checked (result : Result cfg caller position (.measP source destination))
    (offset : ProgramRelocation.Offsets) (above depth : Nat) (env : Environment)
    (valid : ScopedAllocationContext.Allocated env above depth caller)
    (imports : OriginAllocationLedger.Imports env above offset.logical caller.ledger)
    (decls : List (String × String × Nat)) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (nonempty : result.surgery.factors ≠ [])
    (declared : (LocalLowering.typeName result.surgery.factors, cfg.code.name,
      result.surgery.factors.length) ∈ decls)
    (commuting : (TranslationValidation.groundTarget env
      (LogicalRelocation.target offset.logical above result.surgery.factors)).Pairwise
        TranslationValidation.factorsCommute)
    (logical : ∀ f ∈ result.surgery.factors, env.eval f.logical < cfg.code.k)
    (priorPhysical : ∀ old ∈ env.usedAncilla,
      old.2 ≤ env.eval (.add offset.physical position.physical))
    (priorRecord : ∀ old ∈ env.usedRecord, old.2 ≤ env.eval (.add offset.record position.record))
    (priorSyndrome : ∀ old ∈ env.usedSyndrome,
      old.2 ≤ env.eval (.add offset.syndrome position.syndrome)) :
    (ProgramRelocation.protocol offset above
      (protocol cfg (entry caller position) result.surgery.factors)).check cfg.code decls env =
        true :=
  RelocatedSurgery.checked_scoped result.surgery offset above depth env valid imports
    (LocalLowering.typeName result.surgery.factors)
    (cfg.dataFamily ++ "Merged" ++ toString position.serial)
    position.physical position.syndrome position.record decls data positive rounds nonempty
    declared commuting logical priorPhysical priorRecord priorSyndrome

theorem physical_stop (cfg : Config) (state : State) (target : LTarget)
    (reg : FormalRV.QParamPPM.CReg) (index : IdxExpr) (env : Environment) :
    (protocol cfg state target).extraction.eanc.map (fun b ↦ env.eval b.hi) =
      some (env.eval (next cfg state (.measure target reg index)).physical) := by
  change some (env.eval state.physical + 1 + 2 * cfg.code.d +
    env.eval (LogicalRelocation.width cfg.code target)) =
      some (env.eval state.physical + (1 + 2 * cfg.code.d) +
        env.eval (LogicalRelocation.width cfg.code target))
  congr 1
  omega

theorem syndrome_stop (cfg : Config) (state : State) (target : LTarget)
    (reg : FormalRV.QParamPPM.CReg) (index : IdxExpr) :
    (protocol cfg state target).extraction.edst.hi =
      (next cfg state (.measure target reg index)).syndrome := rfl

theorem record_stop (cfg : Config) (state : State) (target : LTarget)
    (reg : FormalRV.QParamPPM.CReg) (index : IdxExpr) :
    (protocol cfg state target).merged.mout.hi =
      (next cfg state (.measure target reg index)).record := rfl

#verify_clean next_bindings
#verify_clean acceptance
#verify_clean Result.bounded
#verify_clean Result.ordered
#verify_clean Result.allocated
#verify_clean Result.ports
#verify_clean measurement_shape
#verify_clean Result.surgery
#verify_clean Result.surgery_op
#verify_clean Result.measurement_instructions
#verify_clean Result.decoding
#verify_clean Result.checked
#verify_clean physical_stop
#verify_clean syndrome_stop
#verify_clean record_stop

end FormalRV.Compile.ScopedLeafEmission
