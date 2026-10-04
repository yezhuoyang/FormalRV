import FormalRV.Examples.GE2021Readout.FinalizationSource
import FormalRV.QParamSpecSys.Materialize.SourceLoopFamily

/-! The complete readout control structure at arbitrary caller bindings. Every phase uses
its saved source rule. In particular, no surfaceRound body is traversed here, and the
maintenance loop retains skipped slots and the original relative clock arithmetic. -/
namespace FormalRV.Examples.GE2021Readout.CallerSource
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
set_option Elab.async false

def scope := ["rv_database", "pBase", "numMults", "wBase", "i", "rv_pabase",
  "dataBlocks", "rv_synbase", "rv_recbase", "bits", "gSep", "pieceLen"]

def maintenance := (MaintenanceSource.findLoop "rv_maint_patch" Input.readout.body).get (by rfl)
def present := match maintenance with | .forRange _ _ _ _ body => body | _ => .skip
def lower := match maintenance with | .forRange _ lo _ _ _ => lo | _ => .lit 0
def upper := match maintenance with | .forRange _ _ hi _ _ => hi | _ => .lit 0
def count := match present with | .forRange _ _ hi _ _ => hi | _ => .lit 0

theorem maintenance_shape : maintenance = .forRange "rv_maint_patch" lower upper
    ⟨.lit 9660600, .ns⟩ present := rfl

theorem present_shape : present = .forRange "rv_maint_data_present" (.lit 0) count
    ⟨.lit 9660600, .ns⟩ MaintenanceSource.loop := rfl

theorem iteration_shape : PreparationSource.iteration =
    .seq PreparationSource.allocation (.seq PreparationSource.plus
      (.seq PreparationSource.batches (.seq SurgerySource.loop
        (.seq ActiveExtractionSource.loop (.seq maintenance FinalizationSource.body))))) := rfl

theorem bounds_closed : [lower, upper].all
    (exprClosed (ParameterScope.names scope)) = true := by decide +kernel

theorem count_closed : exprClosed
    (ParameterScope.names ("rv_maint_patch" :: scope)) count = true := by decide +kernel

def presentOps (globals locals : Bindings) (epoch : Nat) :=
  (List.range (count.eval (envOf (locals ++ globals)))).flatMap (fun j ↦
    MaintenanceExpansion.operations globals (("rv_maint_data_present", j) :: locals)
      (epoch + j*9660600))

def maintenanceOps (globals locals : Bindings) (epoch : Nat) :=
  let values := envOf (locals ++ globals)
  (List.range (upper.eval values - lower.eval values)).flatMap (fun j ↦
    presentOps globals (("rv_maint_patch", lower.eval values + j) :: locals)
      (epoch + j*9660600))

theorem present_source (globals locals : Bindings) (epoch : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies ("rv_maint_patch" :: scope) (locals ++ globals)) :
    Expands Input.program.gadgets globals locals active epoch present
      (presentOps globals locals epoch) := by
  rw [present_shape]
  simpa only [nexpr_eval, Time.toNs, Nat.sub_zero, Nat.zero_add] using
    (SourceLoopFamily.source (gadgets := Input.program.gadgets) (globals := globals)
      (locals := locals) (active := active) (offset := epoch)
      (binder := "rv_maint_data_present") (lo := .lit 0) (hi := count)
      (period := ⟨.lit 9660600, .ns⟩) (body := MaintenanceSource.loop)
      (ops := fun j ↦ MaintenanceExpansion.operations globals
      (("rv_maint_data_present", j) :: locals) (epoch + j*9660600))
      (by simpa only [exprClosed, Bool.true_and, Bool.and_true] using
        ParameterScope.closure_transfer supplied count_closed)
      (by
        intro j _
        simpa only [nexpr_eval, Time.toNs, Nat.zero_add] using
          MaintenanceExpansion.source globals (("rv_maint_data_present", j) :: locals)
            (epoch + j*9660600) active fresh
            (SourceLoopFamily.restrict (ScopeBindings.push supplied "rv_maint_data_present" j)
              (by intro name member; simp only [MaintenanceExpansion.scope, scope, List.mem_cons, List.mem_singleton] at member ⊢; tauto))))

theorem maintenance_source (globals locals : Bindings) (epoch : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    Expands Input.program.gadgets globals locals active epoch maintenance
      (maintenanceOps globals locals epoch) := by
  rw [maintenance_shape]
  apply SourceLoopFamily.source
  · have both := List.all_eq_true.mp bounds_closed
    have a := ParameterScope.closure_transfer supplied (both lower (by simp))
    have b := ParameterScope.closure_transfer supplied (both upper (by simp))
    simp only [exprClosed, a, b, Bool.and_self]
  · intro j _
    exact present_source globals _ _ active fresh (ScopeBindings.push supplied _ _)

/-- The caller never supplies rv_s: the surgery loop introduces it itself. -/
theorem surgery_source (globals locals : Bindings) (epoch : Nat) (active : List String)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    Expands Input.program.gadgets globals locals active epoch SurgerySource.loop
      (SurgeryExpansion.operations globals locals epoch) := by
  rw [SurgerySource.loop_structure]
  simpa only [nexpr_eval, Time.toNs, Nat.sub_zero, Nat.zero_add] using
    (SourceLoopFamily.source (gadgets := Input.program.gadgets) (globals := globals)
      (locals := locals) (active := active) (offset := epoch) (binder := "rv_s")
      (lo := .lit 0) (hi := .lit 27) (period := ⟨.lit 9800, .ns⟩) (body := SurgerySource.body)
      (ops := SurgeryExpansion.roundOps globals locals epoch) (by rfl) (by
        intro j _
        simpa only [nexpr_eval, Time.toNs, Nat.zero_add] using
          SurgerySource.source Input.program.gadgets (("rv_s", j) :: locals) globals
            (epoch + j*9800) active
            (SourceLoopFamily.restrict (ScopeBindings.push supplied "rv_s" j)
              (by intro name member; simp only [SurgerySource.scope, scope, List.mem_cons, List.mem_singleton] at member ⊢; tauto))))

#verify_clean maintenance_shape
#verify_clean present_shape
#verify_clean iteration_shape
#verify_clean bounds_closed
#verify_clean count_closed
#verify_clean present_source
#verify_clean maintenance_source
#verify_clean surgery_source
end FormalRV.Examples.GE2021Readout.CallerSource
