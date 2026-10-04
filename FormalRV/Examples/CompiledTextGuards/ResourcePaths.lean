import FormalRV.Examples.CompiledTextGuards.WholeQuantum
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentPaths
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentExpansion

/-! Exact path association at the authored witness n=2. This small audit fixture checks every
syntactic guard alternative. It is not the large-program proof strategy: general callers use
the existing local language and state/service composition rules. The two measurements and
decoder are mandatory on every path, and every chosen instruction retains its loop scope. -/
namespace FormalRV.Examples.CompiledTextGuards.ResourcePaths
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open SystemInstrument SystemInstrumentPaths SystemInstrumentTrace Quantum WholeQuantum

def bindings : Materialize.Bindings := [("n", 2)]
def scope := Materialize.envOf bindings
def noCalls : CallLanguages := fun _ _ _ _ ↦ False

def lead (slowMachine : Bool) (takeFirst : Bool) : List SysOp :=
  [measurement slowMachine false, measurement slowMachine true, decoder slowMachine,
   SystemGuardRead.operation [band 0 1] (ns (start slowMachine)),
   SystemGuardRead.operation [band 1 1] (ns (start slowMachine))] ++
    (if takeFirst then [frame false (start slowMachine + stepNs slowMachine)] else [])

def trip (slowMachine : Bool) (takeTrip : Bool) : List SysOp :=
  [SystemGuardRead.operation [band 0 0] (ns (start slowMachine + 2 * stepNs slowMachine))] ++
    (if takeTrip then [frame true (start slowMachine + 3 * stepNs slowMachine) [band 1 1]]
      else [])

def events (slowMachine a b c : Bool) : List Event :=
  (lead slowMachine a).map (fun op ↦ ⟨scope, 0, op⟩) ++
    (trip slowMachine b).map (fun op ↦ ⟨Materialize.envOf (("i", 0) :: bindings), 0, op⟩) ++
    (trip slowMachine c).map (fun op ↦
      ⟨Materialize.envOf (("i", 1) :: bindings), 2 * stepNs slowMachine, op⟩)

def raw (slowMachine a b c : Bool) : List SysOp :=
  (lead slowMachine a).map (Materialize.instantiateOp bindings 0) ++
    (trip slowMachine b).map (Materialize.instantiateOp (("i", 0) :: bindings) 0) ++
    (trip slowMachine c).map
      (Materialize.instantiateOp (("i", 1) :: bindings) (2 * stepNs slowMachine))

theorem reified (slowMachine a b c : Bool) :
    Reifies (events slowMachine a b c) (raw slowMachine a b c) := by
  apply reifies_append
  · apply reifies_append
    · apply reifies_map
      cases slowMachine <;> cases a <;> decide +kernel
    · apply reifies_map
      cases slowMachine <;> cases b <;> decide +kernel
  · apply reifies_map
    cases slowMachine <;> cases c <;> decide +kernel

theorem paths_iff (slowMachine : Bool) (chosen : List Event) :
    paths noCalls scope 0 (inputFile slowMachine).body chosen ↔
      ∃ a b c, chosen = events slowMachine a b c := by
  rw [whole_output]
  simp [paths, trips, SystemInstrumentPaths.append, SystemInstrumentPaths.empty,
    target, QecSystemControl.prepend, before, reads1, body1, loopBody, body2,
    nexpr_eval, scope, bindings,
    ns, Time.toNs, events, lead, trip, Bool.exists_bool,
    SystemInstrumentExpansion.env_cons, SystemInstrument.bind,
    List.range_succ, List.range_zero, List.append_assoc,
    or_and_right, exists_or, or_assoc]
  tauto

#verify_clean reified
#verify_clean paths_iff
end FormalRV.Examples.CompiledTextGuards.ResourcePaths
