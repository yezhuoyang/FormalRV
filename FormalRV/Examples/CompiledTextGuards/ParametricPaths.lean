import FormalRV.Examples.CompiledTextGuards.Resources
import FormalRV.QParamSpecSys.Services.ClockServices
import FormalRV.QParamSpecSys.Guarded.GuardedServiceContracts
import FormalRV.QParamSpecSys.Instrument.SystemPathPrefix

/-! Source paths for arbitrary loop counts, represented by local languages rather than a list
of Boolean assignments. Every iteration has its own lexical scope and schedule offset. The
canonical closed-operation reification retains all physical operands and record traffic. -/
namespace FormalRV.Examples.CompiledTextGuards.ParametricPaths
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open SystemInstrument SystemInstrumentPaths SystemInstrumentTrace Quantum WholeQuantum

def global (n : Nat) : Materialize.Bindings := [("n", n)]
def environment (n : Nat) := Materialize.envOf (global n)
def fixedEnv := Materialize.envOf []
def period (slower : Bool) := 2 * stepNs slower
def epoch (slower : Bool) (i : Nat) := i * period slower
def boundary (slower : Bool) (i : Nat) := start slower + period slower + epoch slower i

def leadEvents (slower : Bool) (n : Nat) (chosen : Bool) : List Event :=
  (ResourcePaths.lead slower chosen).map (fun op ↦ ⟨environment n, 0, op⟩)

def tripEvents (slower : Bool) (n i : Nat) (chosen : Bool) : List Event :=
  (ResourcePaths.trip slower chosen).map (fun op ↦
    ⟨Materialize.envOf (("i", i) :: global n), epoch slower i, op⟩)

def tripOps (slower : Bool) (i : Nat) (chosen : Bool) : List SysOp :=
  (ResourcePaths.trip slower chosen).map (ClockTranslation.operation fixedEnv (epoch slower i))

def leadLanguage (slower : Bool) (n : Nat) : Language :=
  fun events ↦ ∃ chosen, events = leadEvents slower n chosen

def tripLanguage (slower : Bool) (n i : Nat) : Language :=
  fun events ↦ ∃ chosen, events = tripEvents slower n i chosen

def programLanguage (slower : Bool) (n : Nat) : Language :=
  append (leadLanguage slower n) (trips (tripLanguage slower n) (List.range n))

theorem boundary_step (slower : Bool) (i : Nat) :
    boundary slower (i + 1) = boundary slower i + period slower := by
  simp [boundary, epoch, Nat.add_mul, Nat.add_assoc]

theorem boundary_mono (slower : Bool) : Monotone (boundary slower) := by
  intro a b le
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (period slower) le) _

theorem lead_reifies (slower : Bool) (n : Nat) (chosen : Bool) :
    Reifies (leadEvents slower n chosen) (ResourcePaths.lead slower chosen) := by
  have image := reifies_map (global n) 0 (ResourcePaths.lead slower chosen)
    (by cases chosen <;> rfl)
  convert image using 1
  cases slower <;> cases chosen <;> rfl

theorem trip_reifies (slower : Bool) (n i : Nat) (chosen : Bool) :
    Reifies (tripEvents slower n i chosen) (tripOps slower i chosen) := by
  have image := reifies_map (("i", i) :: global n) (epoch slower i)
    (ResourcePaths.trip slower chosen) (by cases chosen <;> rfl)
  convert image using 1
  cases chosen <;>
    simp [tripOps, ResourcePaths.trip, ClockTranslation.operation,
      Materialize.instantiateOp, Materialize.literalBindings, substOp, substIdx,
      SystemGuardRead.operation, frame, band, ns, Time.toNs,
      nexpr_eval, Nat.add_comm]

theorem trip_paths (slower : Bool) (n i : Nat) :
    paths ResourcePaths.noCalls (SystemInstrument.bind (environment n) "i" i)
      (epoch slower i) (loopBody slower) = tripLanguage slower n i := by
  funext events
  apply propext
  simp [paths, SystemInstrumentPaths.append, loopBody, body2, tripLanguage, tripEvents,
    ResourcePaths.trip, Bool.exists_bool, SystemInstrumentExpansion.env_cons,
    environment, ns, or_and_right, exists_or]

theorem actual_paths (slower : Bool) (n : Nat) :
    paths ResourcePaths.noCalls (environment n) 0 (inputFile slower).body =
      programLanguage slower n := by
  let mandatory : List SysOp :=
    [measurement slower false, measurement slower true, decoder slower,
     SystemGuardRead.operation [band 0 1] (ns (start slower)),
     SystemGuardRead.operation [band 1 1] (ns (start slower))]
  have front : append (fun events ↦ events = mandatory.map (fun op ↦ ⟨environment n, 0, op⟩))
      (paths ResourcePaths.noCalls (environment n) 0 (.guard reads1 (body1 slower))) =
      leadLanguage slower n := by
    funext events
    apply propext
    simp [paths, SystemInstrumentPaths.append, leadLanguage, leadEvents, ResourcePaths.lead,
      body1, mandatory, Bool.exists_bool, or_and_right, exists_or, List.append_assoc]
  have loop : paths ResourcePaths.noCalls (environment n) 0
      (.forRange "i" (.lit 0) (.var "n") (ns (period slower)) (loopBody slower)) =
      trips (tripLanguage slower n) (List.range n) := by
    simp only [paths, nexpr_eval, ns, Time.toNs,
      Nat.zero_add, Nat.sub_zero]
    change trips (fun j ↦ paths ResourcePaths.noCalls
      (SystemInstrument.bind (environment n) "i" j) (epoch slower j) (loopBody slower))
      (List.range n) = _
    simp only [trip_paths]
  rw [whole_output]
  change paths ResourcePaths.noCalls (environment n) 0
    (mandatory.foldr (fun op rest ↦ .seq (.op op) rest)
      (.seq (.guard reads1 (body1 slower))
        (.forRange "i" (.lit 0) (.var "n") (ns (period slower)) (loopBody slower)))) = _
  rw [SystemPathPrefix.prepend]
  change append _ (append _ (paths ResourcePaths.noCalls (environment n) 0
    (.forRange "i" (.lit 0) (.var "n") (ns (period slower)) (loopBody slower)))) = _
  rw [loop, ← SystemPathPrefix.append_associative, front]
  rfl

#verify_clean boundary_step
#verify_clean boundary_mono
#verify_clean lead_reifies
#verify_clean trip_reifies
#verify_clean trip_paths
#verify_clean actual_paths
end FormalRV.Examples.CompiledTextGuards.ParametricPaths
