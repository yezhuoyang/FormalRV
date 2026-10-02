import FormalRV.Examples.GE2021Readout.CallerSource

/-! The five final instructions at the actual caller scope, with their printed decoder
input interval, measurement address and releases. This caches only five templates. -/
namespace FormalRV.Examples.GE2021Readout.CallerFinalization
open FormalRV.System.SysProg QParamSpecSys Materialize
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
set_option Elab.async false

def decoder := match FinalizationSource.body with
  | .seq (.op op) _ => op
  | _ => FinalizationSource.decoder
def surgery := match FinalizationSource.body with
  | .seq _ (.seq (.op op) _) => op
  | _ => FinalizationSource.surgeryDecoder
def measurement := match FinalizationSource.body with
  | .seq _ (.seq _ (.seq (.op op) _)) => op
  | _ => FinalizationSource.measurement
def releaseMany := match FinalizationSource.body with
  | .seq _ (.seq _ (.seq _ (.seq (.forRange _ _ _ _ (.op op)) _))) => op
  | _ => FinalizationSource.releaseMany
def releaseOne := match FinalizationSource.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.op op)))) => op
  | _ => FinalizationSource.releaseOne

sys_trace templates := Lifetimes.flatten (.seq (.op decoder) (.seq (.op surgery)
  (.seq (.op measurement) (.seq (.op releaseMany) (.op releaseOne)))))

theorem shape : FinalizationSource.body = .seq (.op templates[0]) (.seq (.op templates[1])
    (.seq (.op templates[2]) (.seq
      (.forRange "rv_release_present" (.lit 0) (.lit 1) ⟨.lit 0, .ns⟩ (.op templates[3]))
      (.op templates[4])))) := rfl

theorem scope_checked : templates.all (opClosed (ParameterScope.names CallerSource.scope)) = true := by
  decide +kernel

def operations (globals locals : Bindings) (epoch : Nat) :=
  [instantiateOp (locals ++ globals) epoch templates[0],
   instantiateOp (locals ++ globals) epoch templates[1],
   instantiateOp (locals ++ globals) epoch templates[2],
   instantiateOp ((("rv_release_present", 0) :: locals) ++ globals) epoch templates[3],
   instantiateOp (locals ++ globals) epoch templates[4]]

theorem source (globals locals : Bindings) (epoch : Nat) (active : List String)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) :
    Expands Input.program.gadgets globals locals active epoch FinalizationSource.body
      (operations globals locals epoch) := by
  have closed (i : Nat) (legal : i < 5) :
      opClosed (locals ++ globals) templates[i] = true :=
    ParameterScope.every_operation_payload
      (List.all_eq_true.mp scope_checked _ (List.getElem_mem (by exact legal))) supplied
  rw [shape]
  apply Expands.seq (.op (closed 0 (by decide)))
  apply Expands.seq (.op (closed 1 (by decide)))
  apply Expands.seq (.op (closed 2 (by decide)))
  apply Expands.seq (left := [instantiateOp
    ((("rv_release_present", 0) :: locals) ++ globals) epoch templates[3]])
  · apply Expands.loop (by rfl)
    apply Trips.cons (head := [instantiateOp
      ((("rv_release_present", 0) :: locals) ++ globals) epoch templates[3]])
      (rest := Trips.nil)
    apply Expands.op
    exact ParameterScope.every_operation_payload
      (List.all_eq_true.mp scope_checked _ (List.getElem_mem (by decide : 3 < templates.length)))
      (SourceLoopFamily.restrict (ScopeBindings.push supplied "rv_release_present" 0)
        (by intro name member; exact List.mem_cons_of_mem _ member))
  · exact Expands.op (closed 4 (by decide))

theorem count (globals locals : Bindings) (epoch : Nat) :
    (operations globals locals epoch).length = 5 := rfl

#verify_clean shape
#verify_clean scope_checked
#verify_clean source
#verify_clean count
end FormalRV.Examples.GE2021Readout.CallerFinalization
