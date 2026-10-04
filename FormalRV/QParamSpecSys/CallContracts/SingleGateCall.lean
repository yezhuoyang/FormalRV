import FormalRV.QParamSpecSys.CallContracts.CallProofFamilies

/-! A source-bound single-H gadget rule, uniform in machine gate latency, call time, data
identity, caller bindings, and surrounding declarations. The canonical lifetime, protocol,
service, and source rules remain the proof path. Global caller capacity is a separate check.
-/
namespace FormalRV.QParamSpecSys.SingleGateCall
open FormalRV.System.SysProg FormalRV.QEC.Parametric SourceServices Materialize
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def template (formal : String) : SysOp :=
  {kind := .gate1q 0
   qubits := [⟨.data, .var formal, none, none⟩]
   startAt := ⟨.lit 0, .ns⟩}

def gadget (name formal : String) (span : Nat) : SysGadget :=
  ⟨name, [formal], ⟨.lit span, .ns⟩, .op (template formal), some {data := .lit 1}⟩

def profile : GadgetServices.Profile := ⟨1, 0, 0, 0, 0, 0⟩

structure Context where
  timing : SysParams
  globals : Bindings
  gadgets : List SysGadget
  fields : List (String × Nat)
  factories : List VerifiedResources.FactoryFootprint
  name : String
  formal : String
  span : Nat
  positive : 0 < timing.gate1qNs
  durationFits : timing.gate1qNs ≤ span
  found : gadgets.find? (fun g ↦ g.name == name) = some (gadget name formal span)
  namedProfile : GadgetServiceSpec.readProfile fields name = some profile
  namedBudget : AuthoredResourceSpec.readBudget fields (name ++ "_") = some ⟨1, span⟩
  namedReturn : CallLifetimeContract.returnCount fields name = some 0

def operation (i time : Nat) : SysOp :=
  {kind := .gate1q 0
   qubits := [⟨.data, .lit i, none, none⟩]
   startAt := ⟨.lit time, .ns⟩}

def inputs (i : Nat) : List Lifetimes.Key := [(.data, i)]
def output (context : Context) (i time : Nat) : Lifetimes.Ledger :=
  ⟨[⟨(.data, i), time + context.timing.gate1qNs⟩], 1, time⟩

@[simp] theorem ordered (context : Context) (i time : Nat) :
    CallLifetimeContract.ordered (envOf context.globals) [operation i time] =
      [operation i time] := rfl

@[simp] theorem borrowed (context : Context) (i time : Nat) :
    CallLifetimeContract.borrowed (envOf context.globals) [operation i time] = inputs i := rfl

theorem local_run (context : Context) (i time : Nat) :
    Lifetimes.run context.timing (envOf context.globals) [operation i time]
      (Lifetimes.initial (inputs i)) = some (output context i time) := by
  have positive := context.positive
  simp [Lifetimes.run, Lifetimes.step, Lifetimes.validStep, Lifetimes.shapeOK,
    Lifetimes.validSites, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
    Lifetimes.unique, Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.usedKeys,
    Lifetimes.releasedKeys, Lifetimes.available, Lifetimes.advance, Lifetimes.initial,
    operation, inputs, output, Time.toNs, nexpr_eval, opHoldNsAt, opHoldNs]
  omega

theorem local_protocol (context : Context) (i time : Nat) :
    Protocol.run context.timing (envOf context.globals) [operation i time]
      (Protocol.initial []) = some ⟨[], [], time⟩ := by
  simp [Protocol.run, Protocol.step, Protocol.validStep, Protocol.routeOK,
    Protocol.recordsOK, Protocol.bandsValid, Protocol.recordKeys, Protocol.advance,
    Protocol.initial, operation, Time.toNs, nexpr_eval]

def storage (context : Context) (i time : Nat) :
    CallLifetimeContract.Certificate context.timing (envOf context.globals) context.fields
      context.name time (time + context.span) [operation i time] where
  budget := ⟨1, context.span⟩
  named := context.namedBudget
  returned := 0
  namedReturn := context.namedReturn
  ledger := output context i time
  lifetime := by simpa only [ordered, borrowed] using local_run context i time
  inputsUnique := by simp [inputs, Lifetimes.unique]
  peakBound := Nat.le_refl _
  interval := by omega
  runtimeBound := by change time + context.span - time ≤ context.span; omega
  windows := by
    simp only [ordered]
    simpa [operation, Time.toNs, nexpr_eval, opHoldNsAt, opHoldNs] using context.durationFits
  inputsPreserved := by
    simp only [ordered, borrowed]
    simp [CallLifetimeContract.preservesInputs, inputs, output, operation, Lifetimes.releasedKeys]
  returnedCount := by simp [CallLifetimeContract.retained, inputs, output]
  returnReady := by simpa [output] using context.durationFits

def memory (context : Context) (i time : Nat) :
    CallMemory.Certificate context.timing (envOf context.globals)
      [.primitive (operation i time)] (inputs i) where
  final := ⟨output context i time, [], 1⟩
  executed := by
    change CallMemory.run context.timing (envOf context.globals) [.primitive (operation i time)]
      (CallMemory.initial (inputs i)) = some ⟨output context i time, [], 1⟩
    have step : Lifetimes.step context.timing (envOf context.globals)
        (Lifetimes.initial (inputs i)) (operation i time) = some (output context i time) :=
      by simpa [Lifetimes.run] using local_run context i time
    simp [CallMemory.run, CallMemory.step, CallMemory.transition, CallMemory.initial,
      CallMemory.unprotected, CallMemory.demand, step]
    simp [inputs, output]
  uniqueInputs := by simp [inputs, Lifetimes.unique]
  closed := rfl

def primitive (context : Context) (i time : Nat) :
    GadgetServices.CertifiedGroup context.timing (envOf context.globals)
      (VerifiedResources.factoryDemand context.factories) :=
  ⟨⟨time, time + context.timing.gate1qNs, profile⟩, [operation i time], by
    have positive := context.positive
    simp [GadgetServices.check, MachineContract.traceWindows, operation, profile,
      Laws.peakSpec, Laws.loadAt, MachineContract.Axis.all,
      MachineContract.weight, VerifiedResources.factoryDemand, GadgetServices.Profile.capacity,
      MachineContract.ratePerUs, MachineContract.preparedQubits, bandBits,
      wGate, wMagicAt, wMagic, wDecodeAt, opHoldNsAt, opHoldNs, Time.toNs, nexpr_eval]
    simp [Laws.covers, positive, show time < time + context.timing.gate1qNs by omega]⟩

def child (context : Context) (i time : Nat) (active : List String) :
    Block context.timing context.gadgets context.globals context.fields
      (VerifiedResources.factoryDemand context.factories) [(context.formal, i)]
      (context.name :: active) time (.op (template context.formal)) := by
  have actual : instantiateOp ([(context.formal, i)] ++ context.globals) time
      (template context.formal) = operation i time := by
    simp [instantiateOp, literalBindings, substOp, substIdx, template,
      operation, List.find?, Time.toNs, nexpr_eval]
  refine ⟨[primitive context i time], [.primitive (operation i time)], ?_,
    .cons (.primitive (primitive context i time) (operation i time) rfl) .nil⟩
  simpa only [actual] using Layout.op
      (gadgets := context.gadgets) (fields := context.fields)
      (locals := [(context.formal, i)]) (active := context.name :: active)
      (offset := time) (op := template context.formal) (group := primitive context i time)
      (by simp [opClosed, opExprs, kindExprs, siteExprs, exprClosed, bound, template, List.find?])
      (by simp only [actual]; rfl)

def parent (context : Context) (time : Nat) : GadgetServices.Reservation :=
  ⟨time, time + context.span, profile⟩

theorem parent_fits (context : Context) (i time : Nat) :
    ReservationAdmission.parentFits [primitive context i time] (parent context time) = true := by
  have positive := context.positive
  have fits := context.durationFits
  simp [ReservationAdmission.parentFits, ReservationAdmission.fits, primitive, parent, profile,
    GadgetServices.load, GadgetServices.Reservation.load, GadgetServices.Profile.capacity,
    MachineContract.Axis.all, positive]
  omega

/-- Source arguments and timestamps are checked in the caller scope before entering the gadget. -/
def instantiate (context : Context) (i : Nat) (locals : Bindings) (active : List String)
    (offset : Nat) (args : List IdxExpr) (time : Time)
    (fresh : active.contains context.name = false)
    (closed : (args.length == 1 && args.all (exprClosed (locals ++ context.globals)) &&
      exprClosed (locals ++ context.globals) time.value) = true)
    (arguments : SourceCompletion.arguments context.globals locals
      (gadget context.name context.formal context.span) args = [(context.formal, i)]) :
    Block context.timing context.gadgets context.globals context.fields
      (VerifiedResources.factoryDemand context.factories) locals active offset
        (.call context.name args time) := by
  let start := SourceCompletion.start context.globals locals offset time
  let group := ReservationAdmission.composed [primitive context i start]
    (parent context start) (parent_fits context i start)
  let stored := storage context i start
  let framed := memory context i start
  refine ⟨[group], [.call (memorySummary stored framed)], ?_,
    .cons (.call group context.name [.primitive (operation i start)] stored framed
      (Nat.le_refl _)) .nil⟩
  exact Layout.call (locals := locals) (active := active) (offset := offset)
    (name := context.name) (args := args) (time := time)
    (gadget := gadget context.name context.formal context.span) (group := group)
    (children := [primitive context i start])
    (fresh := fresh) (found := context.found) (closed := closed)
    (body := by rw [arguments]; exact (child context i start active).layout)
    (named := context.namedProfile) (start := rfl) (finish := rfl) (exactOps := rfl)
    (childReservations := parent_fits context i start) (storage := stored) (memory := framed)
    (memoryBound := Nat.le_refl _) (physicalBound := Nat.le_refl _)
    (memoryReturns := List.Perm.refl _)

structure Invocation where
  locals : Bindings
  active : List String
  offset : Nat
  argument : IdxExpr
  time : Time

def Invocation.admitted (context : Context) (call : Invocation) : Bool :=
  !call.active.contains context.name &&
    exprClosed (call.locals ++ context.globals) call.argument &&
    exprClosed (call.locals ++ context.globals) call.time.value

def recognize (context : Context) (key : CallProofRegistry.Key) : Option Invocation :=
  if key.name == context.name then
    match key.args with
    | [argument] => some ⟨key.locals, key.active, key.offset, argument,
        ⟨key.startValue, key.startUnit⟩⟩
    | _ => none
  else none

/-- The same proof handles bound expressions, caller offsets, and every supported time unit. -/
def entry (context : Context) (call : Invocation) (accepted : call.admitted context = true) :
    CallProofRegistry.Entry context.timing context.gadgets context.globals context.fields
      (VerifiedResources.factoryDemand context.factories) := by
  have checks := accepted
  simp only [Invocation.admitted, Bool.and_eq_true, Bool.not_eq_true'] at checks
  exact .ofBlock (instantiate context
    (call.argument.eval (envOf (call.locals ++ context.globals)) [])
    call.locals call.active call.offset [call.argument] call.time checks.1.1
    (by simpa using And.intro checks.1.2 checks.2)
    (by simp [SourceCompletion.arguments, gadget]))

def family (context : Context) :
    CallProofFamilies.Family context.timing context.gadgets context.globals context.fields
      (VerifiedResources.factoryDemand context.factories) where
  Parameters := Invocation
  recognize := recognize context
  admitted := Invocation.admitted context
  entry := entry context

theorem recognized (context : Context) (call : Invocation)
    (accepted : call.admitted context = true) :
    recognize context (entry context call accepted).key = some call := by
  cases call
  simp [recognize, entry, CallProofRegistry.Entry.ofBlock]

/-- Successful assembly uses the local proof at any positive fuel, independent of start time. -/
theorem assembled (context : Context) (call : Invocation)
    (accepted : call.admitted context = true) (fuel : Nat) :
    compileUsing context.timing context.gadgets context.globals context.fields
      (VerifiedResources.factoryDemand context.factories) (family context).regions (fuel + 1)
      call.locals call.active call.offset
      (.call context.name [call.argument] call.time) =
        some (entry context call accepted).block :=
  (family context).assemble call accepted (recognized context call accepted) fuel

#verify_clean entry
#verify_clean assembled
#verify_clean local_run
#verify_clean local_protocol
#verify_clean storage
#verify_clean memory
#verify_clean primitive
#verify_clean parent_fits
#verify_clean instantiate
end FormalRV.QParamSpecSys.SingleGateCall
