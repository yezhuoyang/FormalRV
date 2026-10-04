import FormalRV.Examples.GE2021Readout.CallerFinalization
import FormalRV.QParamSpecSys.Materialize.SourceSequenceAssembly

/-! Full source correspondence for the compiled readout. The theorem retains arbitrary
caller values and arbitrarily many outer iterations. The root specialization uses exactly
the call arguments and witness printed in readout.sysprog, including rv_synbase=59130. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
set_option Elab.async false

def iterationOps (globals locals : Bindings) (epoch : Nat) :=
  PreparationSource.operations globals locals epoch ++
    (SurgeryExpansion.operations globals locals epoch ++
      (ActiveExtractionSource.operations globals locals epoch ++
        (CallerSource.maintenanceOps globals locals epoch ++
          CallerFinalization.operations globals locals epoch)))

theorem iteration_source (globals locals : Bindings) (epoch : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) :
    Expands Input.program.gadgets globals locals active epoch PreparationSource.iteration
      (iterationOps globals locals epoch) := by
  have prepared := PreparationSource.source globals locals epoch active
    (SourceLoopFamily.restrict supplied
      (by intro name member; simp only [PreparationSource.scope, CallerSource.scope, List.mem_cons, List.mem_singleton] at member ⊢; tauto))
  have extracted := ActiveExtractionSource.source globals locals epoch active fresh
    (SourceLoopFamily.restrict supplied
      (by intro name member; simp only [ActiveExtractionSource.scope, CallerSource.scope, List.mem_cons, List.mem_singleton] at member ⊢; tauto))
  have rest := Expands.seq (CallerSource.surgery_source globals locals epoch active supplied)
    (Expands.seq extracted (Expands.seq
      (CallerSource.maintenance_source globals locals epoch active fresh supplied)
      (CallerFinalization.source globals locals epoch active supplied)))
  rw [CallerSource.iteration_shape]
  exact SourceSequenceAssembly.append_three prepared rest

def scope := Input.readout.formals ++ ["dataBlocks"]
theorem scope_names : scope = ["bits", "gSep", "pieceLen", "pBase", "wBase", "numMults",
    "cb", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase",
    "rv_recbase", "rv_pabase", "dataBlocks"] := rfl
def count := match Input.readout.body with | .forRange _ _ hi _ _ => hi | _ => .lit 0
def period := match Input.readout.body with
  | .forRange _ _ _ step _ => step
  | _ => ⟨.lit 0, .ns⟩

theorem shape : Input.readout.body = .forRange "i" (.lit 0) count period
    PreparationSource.iteration := rfl

theorem scope_checked : [count, period.value].all
    (exprClosed (ParameterScope.names scope)) = true := by decide +kernel

def operations (globals locals : Bindings) (epoch : Nat) :=
  let values := envOf (locals ++ globals)
  (List.range (count.eval values)).flatMap (fun i ↦
    iterationOps globals (("i", i) :: locals) (epoch + i*period.toNs values))

theorem source (globals locals : Bindings) (epoch : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    Expands Input.program.gadgets globals locals active epoch Input.readout.body
      (operations globals locals epoch) := by
  rw [shape]
  apply SourceLoopFamily.source
  · have both := List.all_eq_true.mp scope_checked
    have a := ParameterScope.closure_transfer supplied (both count (by simp))
    have b := ParameterScope.closure_transfer supplied (both period.value (by simp))
    simp only [exprClosed, a, b, Bool.and_self]
  · intro i _
    have inner : ParameterScope.Supplies CallerSource.scope
        ((("i", i) :: locals) ++ globals) :=
      SourceLoopFamily.restrict (ScopeBindings.push supplied "i" i)
        (by intro name member
            simp only [CallerSource.scope, scope_names, List.mem_cons, List.mem_singleton]
              at member ⊢
            tauto)
    simpa only [nexpr_eval, Nat.zero_add] using iteration_source globals
      (("i", i) :: locals) (epoch + i*period.toNs (envOf (locals ++ globals))) active fresh inner

def arguments := match Input.program.body with | .call _ args _ => args | _ => []
def locals : Bindings := Input.readout.formals.zip
  (arguments.map (IdxExpr.eval (envOf Input.program.witness)))
def rootOps := operations Input.program.witness locals 0

theorem root_scope : ParameterScope.Supplies scope (locals ++ Input.program.witness) := by
  have checked : scope.all (bound (locals ++ Input.program.witness)) = true := by decide +kernel
  intro name member
  exact List.all_eq_true.mp checked name ((SourceLoopFamily.named scope name).mp member)

theorem root_coordinates : envOf (locals ++ Input.program.witness) "rv_synbase" = 59130 ∧
    count.eval (envOf (locals ++ Input.program.witness)) = 3 ∧
    period.toNs (envOf (locals ++ Input.program.witness)) = 38929315 := by decide +kernel

/-- An exact expansion of the complete source, not a list assembled in unrelated scopes. -/
theorem root_source : Expands Input.program.gadgets Input.program.witness [] [] 0
    Input.program.body rootOps := by
  change Expands _ _ _ _ _ (.call "readout" arguments ⟨.lit 0, .ns⟩) _
  apply Expands.call (gadget := Input.readout) (by rfl) (by rfl) (by decide +kernel)
  exact source _ locals 0 ["readout"] (by rfl) root_scope

theorem root_closed : rootOps.all (opClosed []) = true :=
  SourceEnvironmentLayout.expanded_closed root_source

#verify_clean iteration_source
#verify_clean scope_names
#verify_clean shape
#verify_clean scope_checked
#verify_clean source
#verify_clean root_scope
#verify_clean root_coordinates
#verify_clean root_source
#verify_clean root_closed
end FormalRV.Examples.GE2021Readout.ReadoutAssembly
