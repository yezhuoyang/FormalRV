import FormalRV.Compile.System.Protocol.SystemDeliveryPorts
import FormalRV.QParamSpecSys.Certificate.ProgramResourceBounds

/-! Connect a source magic batch to the same operations used by the physical resource
certificate. The check preserves every draw and its full encoded output port. It applies to
arbitrary code widths, including codes with several logical qubits per block. Factory output
state and fidelity remain the declared implementation contract. -/
namespace FormalRV.Compile.SystemMagicResources
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open VerifiedResources

def isRequest (op : SysOp) : Bool := match op.kind with
  | .requestMagic _ => true
  | _ => false

def requests (ops : List SysOp) : List SysOp := ops.filter isRequest

def signature (env : String → Nat) (op : SysOp) : SysOpKind × List Lifetimes.Key :=
  (op.kind, Lifetimes.keysOf env 1 op.qubits)

def expected (code : CodeBlock) (species : MagicKind) (env : String → Nat)
    (base : IdxExpr) (count : Nat) : List (SysOpKind × List Lifetimes.Key) :=
  (List.range count).map fun i ↦
    (.requestMagic (SystemMagicPreparation.stateCode species),
      siteKeysAt env 1 (SystemDeliveryPorts.port code species base (.lit i)))

/-- Check the source region and all factory requests in its emitted region. Other instructions
are still charged by the independently checked resource certificate. -/
def check (code : CodeBlock) (qecEnv : TranslationValidation.Environment) (env : String → Nat)
    (source : Prog) (species : MagicKind) (count : IdxExpr) (band : Band) (base : IdxExpr)
    (ops : List SysOp) : Bool :=
  decide (source.spine = SystemMagicPreparation.sourcePair species count band) &&
    decide (qecEnv.eval band.hi = qecEnv.eval band.lo +
      qecEnv.eval count * SystemMagicPreparation.blocks species) &&
    decide ((requests ops).map (signature env) = expected code species env base (qecEnv.eval count))

theorem source_shape
    (accepted : check code qecEnv env source species count band base ops = true) :
    source.spine = SystemMagicPreparation.sourcePair species count band ∧
      qecEnv.eval band.hi = qecEnv.eval band.lo +
        qecEnv.eval count * SystemMagicPreparation.blocks species := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  exact accepted.1

theorem signatures
    (accepted : check code qecEnv env source species count band base ops = true) :
    (requests ops).map (signature env) = expected code species env base (qecEnv.eval count) := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).2

theorem draw_count
    (accepted : check code qecEnv env source species count band base ops = true) :
    (requests ops).length = qecEnv.eval count := by
  simpa [expected] using congrArg List.length (signatures accepted)

theorem draw_port
    (accepted : check code qecEnv env source species count band base ops = true)
    (member : op ∈ requests ops) :
    op.kind = .requestMagic (SystemMagicPreparation.stateCode species) ∧
      (Lifetimes.keysOf env 1 op.qubits).length = SystemMagicPreparation.blocks species * code.n := by
  have found : signature env op ∈ expected code species env base (qecEnv.eval count) := by
    rw [← signatures accepted]
    exact List.mem_map.mpr ⟨op, member, rfl⟩
  obtain ⟨i, _, eq⟩ := List.mem_map.mp found
  have kind := congrArg Prod.fst eq
  have port := congrArg (fun p : SysOpKind × List Lifetimes.Key ↦ p.2.length) eq
  exact ⟨kind.symm, port.symm.trans (SystemDeliveryPorts.port_size code species base (.lit i) env)⟩

/-- The authored factory must produce the entire code-sized port and reserve its private work. -/
theorem draw_contract
    (accepted : check code qecEnv env source species count band base ops = true)
    (certificate : Certificate timing env supply factories dataWidth program)
    (same : certificate.ops.Perm ops) (member : op ∈ requests ops) :
    ∃ factory, factoryFor factories (SystemMagicPreparation.stateCode species) = some factory ∧
      factory.outputQubits = SystemMagicPreparation.blocks species * code.n ∧
      factory.workspaceQubits ≤ (Lifetimes.workspaceKeys env op).length ∧
      factory.minimumLatencyNs ≤ opHoldNsAt timing env op.kind := by
  obtain ⟨kind, width⟩ := draw_port accepted member
  have inTrace := same.mem_iff.mpr (List.mem_filter.mp member).1
  obtain ⟨factory, found, _, latency, output, workspace, _⟩ :=
    request_contract certificate op inTrace _ kind
  exact ⟨factory, found, output.symm.trans width, workspace, latency⟩

def factoryRate (factory : FactoryFootprint) (axis : MachineContract.Axis) : Nat :=
  (if axis = .factories then 1 else 0) + factory.services.demand axis

theorem request_weight (kind : op.kind = .requestMagic state)
    (found : factoryFor factories state = some factory) :
    factoryRate factory axis ≤ MachineContract.weight timing env axis op (factoryDemand factories) := by
  have extra : factoryDemand factories axis op = factory.services.demand axis := by
    simp [factoryDemand, kind, found]
  unfold MachineContract.weight
  rw [extra]
  cases axis <;> simp [factoryRate, wMagicAt, wMagic, kind]

private theorem count_work (ops : List SysOp) (cost : SysOp → Nat) (amount : Nat)
    (lower : ∀ op ∈ ops, isRequest op = true → amount ≤ cost op) :
    (requests ops).length * amount ≤ (ops.map cost).sum := by
  induction ops with
  | nil => simp [requests]
  | cons op ops ih =>
    have rest := ih (fun item member h ↦ lower item (by simp [member]) h)
    by_cases selected : isRequest op = true
    · have first := lower op (by simp) selected
      simp only [requests, List.filter_cons, selected, ↓reduceIte, List.length_cons,
        List.map_cons, List.sum_cons, Nat.succ_mul] at *
      omega
    · simp [requests, selected] at rest ⊢
      omega

/-- Every source draw pays the selected factory's minimum service work, on the same trace.
This includes its factory slot and every nonzero internal gate/decoder/bandwidth reservation. -/
theorem source_work_floor
    (accepted : check code qecEnv env source species count band base ops = true)
    (certificate : Certificate timing env supply factories dataWidth program)
    (same : certificate.ops.Perm ops)
    (found : factoryFor factories (SystemMagicPreparation.stateCode species) = some factory)
    (axis : MachineContract.Axis) :
    qecEnv.eval count * (factoryRate factory axis * factory.minimumLatencyNs) ≤
      ProgramResourceBounds.work timing env factories axis certificate.ops := by
  have counts : (requests certificate.ops).length = qecEnv.eval count :=
    ((same.filter isRequest).length_eq).trans (draw_count accepted)
  rw [← counts]
  apply count_work
  intro op member selected
  have requestMember : op ∈ requests ops := List.mem_filter.mpr ⟨same.mem_iff.mp member, selected⟩
  have kind := (draw_port accepted requestMember).1
  obtain ⟨actual, lookup, _, latency, _, _, _⟩ := request_contract certificate op member _ kind
  have eq : actual = factory := Option.some.inj (lookup.symm.trans found)
  subst actual
  exact Nat.mul_le_mul (request_weight kind found) latency

/-- The source batch imposes a service-capacity/time bound on the checked operation trace.
No separately calculated work total is an input. -/
theorem source_schedule_floor
    (accepted : check code qecEnv env source species count band base ops = true)
    (certificate : Certificate timing env supply factories dataWidth program)
    (same : certificate.ops.Perm ops)
    (found : factoryFor factories (SystemMagicPreparation.stateCode species) = some factory)
    (axis : MachineContract.Axis) (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing env certificate.ops,
      window.2.1 ≤ finish) :
    qecEnv.eval count * (factoryRate factory axis * factory.minimumLatencyNs) ≤
      MachineContract.capacity supply axis * finish :=
  (source_work_floor accepted certificate same found axis).trans
    (ProgramResourceBounds.work_le_capacity_time certificate axis finish ends)

theorem every_schedule_floor
    (accepted : check code qecEnv env source species count band base ops = true)
    (original : Certificate timing env originalSupply factories originalWidth originalProgram)
    (same : original.ops.Perm ops)
    (found : factoryFor factories (SystemMagicPreparation.stateCode species) = some factory)
    (candidate : Certificate timing env supply factories dataWidth program)
    (retimed : ProgramResourceBounds.SameInstructions original.ops candidate.ops)
    (axis : MachineContract.Axis) (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing env candidate.ops, window.2.1 ≤ finish) :
    qecEnv.eval count * (factoryRate factory axis * factory.minimumLatencyNs) ≤
      MachineContract.capacity supply axis * finish := by
  have lower := source_work_floor accepted original same found axis
  rw [← ProgramResourceBounds.work_invariant timing env factories axis retimed] at lower
  exact lower.trans (ProgramResourceBounds.work_le_capacity_time candidate axis finish ends)

#verify_clean source_shape
#verify_clean signatures
#verify_clean draw_count
#verify_clean draw_port
#verify_clean draw_contract
#verify_clean request_weight
#verify_clean source_work_floor
#verify_clean source_schedule_floor
#verify_clean every_schedule_floor
end FormalRV.Compile.SystemMagicResources
