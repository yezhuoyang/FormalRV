import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.CallContracts.SingleGateCall
import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemory
import Mathlib.Util.CountHeartbeats

namespace FormalRV.Examples.GadgetServices.ParametricCalls
open FormalRV.System.SysProg FormalRV.QParamSpecSys SourceServices
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

sys_def program from "FormalRV/Examples/GadgetServices/disjoint.sysprog"
sys_contract_fields machineFields "machine" from "FormalRV/Examples/GadgetServices/disjoint.sysprog"
sys_contract_fields specFields "spec" from "FormalRV/Examples/GadgetServices/disjoint.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory specFields)

def template : SysOp :=
  {kind := .gate1q 0
   qubits := [⟨.data, .var "q", none, none⟩]
   startAt := ⟨.lit 0, .ns⟩}

def pulse : SysGadget :=
  ⟨"pulse", ["q"], ⟨.lit 1000, .ns⟩, .op template, some {data := .lit 1}⟩

theorem gadgets : program.gadgets = [pulse] := by decide +kernel

def call (i : Nat) : SysProg := .call "pulse" [.lit i] ⟨.lit 0, .ns⟩

def operation (i : Nat) : SysOp :=
  {kind := .gate1q 0
   qubits := [⟨.data, .lit i, none, none⟩]
   startAt := ⟨.lit 0, .ns⟩}

def inputs (i : Nat) : List Lifetimes.Key := [(.data, i)]
def output (i : Nat) : Lifetimes.Ledger := ⟨[⟨(.data, i), 100⟩], 1, 0⟩

@[simp] theorem hold : timing.gate1qNs = 100 := by decide +kernel
@[simp] theorem ordered (i : Nat) :
    CallLifetimeContract.ordered program.env [operation i] = [operation i] := rfl
@[simp] theorem borrowed (i : Nat) :
    CallLifetimeContract.borrowed program.env [operation i] = inputs i := rfl

theorem local_run (i : Nat) :
    Lifetimes.run timing program.env [operation i] (Lifetimes.initial (inputs i)) =
      some (output i) := by
  simp [Lifetimes.run, Lifetimes.step, Lifetimes.validStep, Lifetimes.shapeOK,
    Lifetimes.validSites, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
    Lifetimes.unique, Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.usedKeys,
    Lifetimes.releasedKeys, Lifetimes.available, Lifetimes.advance, Lifetimes.initial,
    operation, inputs, output, Time.toNs, nexpr_eval,
    opHoldNsAt, opHoldNs]

def storage (i : Nat) : CallLifetimeContract.Certificate timing program.env specFields
    "pulse" 0 1000 [operation i] where
  budget := ⟨1, 1000⟩
  named := by decide +kernel
  returned := 0
  namedReturn := by decide +kernel
  ledger := output i
  lifetime := by simpa only [ordered, borrowed] using local_run i
  inputsUnique := by simp [inputs, Lifetimes.unique]
  peakBound := Nat.le_refl _
  interval := by omega
  runtimeBound := Nat.le_refl _
  windows := by
    simp only [ordered]
    simp [operation, Time.toNs, nexpr_eval, opHoldNsAt, opHoldNs]
  inputsPreserved := by
    simp only [ordered, borrowed]
    simp [CallLifetimeContract.preservesInputs, inputs, output, operation, Lifetimes.releasedKeys]
  returnedCount := by simp [CallLifetimeContract.retained, inputs, output]
  returnReady := by simp [output]

def memory (i : Nat) : CallMemory.Certificate timing program.env
    [.primitive (operation i)] (inputs i) := PrimitiveCallMemory.of_storage (storage i)

def primitive (i : Nat) :
    GadgetServices.CertifiedGroup timing program.env (VerifiedResources.factoryDemand factories) :=
  ⟨⟨0, 100, ⟨1, 0, 0, 0, 0, 0⟩⟩, [operation i], by
    simp [GadgetServices.check, MachineContract.traceWindows, operation,
      Laws.peakSpec, Laws.loadAt, Laws.covers, MachineContract.Axis.all,
      MachineContract.weight, VerifiedResources.factoryDemand, GadgetServices.Profile.capacity,
      MachineContract.ratePerUs, MachineContract.preparedQubits, bandBits,
      wGate, wMagicAt, wMagic, wDecodeAt, opHoldNsAt, opHoldNs,
      Time.toNs, nexpr_eval]⟩

def child (i : Nat) : Block timing program.gadgets program.witness specFields
    (VerifiedResources.factoryDemand factories) [("q", i)] ["pulse"] 0 (.op template) :=
  ⟨[primitive i], [.primitive (operation i)], .op (by rfl) rfl,
    .cons (.primitive (primitive i) (operation i) rfl) .nil⟩

def parent : GadgetServices.Reservation := ⟨0, 1000, ⟨1, 0, 0, 0, 0, 0⟩⟩

theorem parent_fits (i : Nat) :
    ReservationAdmission.parentFits [primitive i] parent = true := by
  simp [ReservationAdmission.parentFits, ReservationAdmission.fits, primitive, parent,
    GadgetServices.load, GadgetServices.Reservation.load, GadgetServices.Profile.capacity,
    MachineContract.Axis.all]

def context : SingleGateCall.Context where
  timing := timing
  globals := program.witness
  gadgets := program.gadgets
  fields := specFields
  factories := factories
  name := "pulse"
  formal := "q"
  span := 1000
  positive := by decide +kernel
  durationFits := by decide +kernel
  found := by decide +kernel
  namedProfile := by decide +kernel
  namedBudget := by decide +kernel
  namedReturn := by decide +kernel

/-- Only source binding changes here; the resource and lifetime proofs are reused verbatim. -/
def instantiate (i : Nat) (locals : Materialize.Bindings)
    (args : List FormalRV.QEC.Parametric.IdxExpr)
    (closed : (args.length == pulse.formals.length &&
      args.all (Materialize.exprClosed (locals ++ program.witness)) &&
      Materialize.exprClosed (locals ++ program.witness) (.lit 0)) = true)
    (arguments : SourceCompletion.arguments program.witness locals pulse args = [("q", i)]) :
    Block timing program.gadgets program.witness specFields
      (VerifiedResources.factoryDemand factories) locals [] 0 (.call "pulse" args ⟨.lit 0, .ns⟩) := by
  exact SingleGateCall.instantiate context i locals [] 0 args ⟨.lit 0, .ns⟩ rfl
    closed arguments

def local_block (i : Nat) : Block timing program.gadgets program.witness specFields
    (VerifiedResources.factoryDemand factories) [] [] 0 (call i) :=
  instantiate i [] [.lit i] rfl rfl

def loop_block (i : Nat) : Block timing program.gadgets program.witness specFields
    (VerifiedResources.factoryDemand factories) [("i", i)] [] 0
      (.call "pulse" [.var "i"] ⟨.lit 0, .ns⟩) :=
  instantiate i [("i", i)] [.var "i"] rfl rfl

#verify_clean local_run
#verify_clean storage
#verify_clean memory
#verify_clean primitive
#verify_clean local_block
#verify_clean instantiate
#verify_clean loop_block

/-- Valid local identities do not imply that those identities exist in a particular caller. -/
def family : CallProofFamilies.Family timing program.gadgets program.witness specFields
    (VerifiedResources.factoryDemand factories) where
  Parameters := Nat
  recognize key := match key.args with
    | [.lit i] => some i
    | _ => none
  admitted _ := true
  entry i _ := CallProofRegistry.Entry.ofBlock (local_block i)

def loop_family : CallProofFamilies.Family timing program.gadgets program.witness specFields
    (VerifiedResources.factoryDemand factories) where
  Parameters := Nat
  recognize key := key.locals.lookup "i"
  admitted _ := true
  entry i _ := CallProofRegistry.Entry.ofBlock (loop_block i)

theorem every_loop_instance (i fuel : Nat) :
    compileUsing timing program.gadgets program.witness specFields
      (VerifiedResources.factoryDemand factories) loop_family.regions (fuel + 1) [("i", i)] [] 0
        (.call "pulse" [.var "i"] ⟨.lit 0, .ns⟩) = some (loop_block i) :=
  loop_family.assemble i rfl rfl fuel

theorem every_instance (i fuel : Nat) :
    compileUsing timing program.gadgets program.witness specFields
      (VerifiedResources.factoryDemand factories) family.regions (fuel + 1) [] [] 0 (call i) =
        some (local_block i) := family.assemble i rfl rfl fuel

theorem mismatched_context_refused :
    (family.regions [("q", 0)] [] 0 (call 0)).isNone ∧
    (family.regions [] ["pulse"] 0 (call 0)).isNone ∧
    (family.regions [] [] 1 (call 0)).isNone ∧
    (family.regions [] [] 0 (.call "pulse" [.lit 0] ⟨.lit 0, .us⟩)).isNone ∧
    (family.regions [] [] 0 (.call "other" [.lit 0] ⟨.lit 0, .ns⟩)).isNone := by
  decide +kernel

#count_heartbeats in
theorem high_index :
    (compileUsing timing program.gadgets program.witness specFields
      (VerifiedResources.factoryDemand factories) family.regions 1 [] [] 0 (call 99999)).isSome =
        true := by rw [every_instance 99999 0]; rfl

#verify_clean family
#verify_clean every_instance
#verify_clean mismatched_context_refused
#verify_clean high_index
#verify_clean loop_family
#verify_clean every_loop_instance

end FormalRV.Examples.GadgetServices.ParametricCalls
