import FormalRV.QParamSpecSys.Normalization.OperandNormalizationAdmission
import FormalRV.QParamSpecSys.SSA.WholeTraceSSA
import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkTransport

/-! Evaluating scalar instruction payloads preserves the canonical physical semantics.
This changes expression syntax only. Unsupported opaque operations remain unsupported;
it does not supply a quantum refinement theorem for their implementations. -/
namespace FormalRV.QParamSpecSys.PayloadNormalization
open FormalRV.System.SysProg FormalRV.QEC.Parametric
set_option autoImplicit false
set_option maxHeartbeats 1000000

def kind (env : String → Nat) : SysOpKind → SysOpKind
  | .requestAncilla n => .requestAncilla (.lit (n.eval env))
  | .releaseAncilla n => .releaseAncilla (.lit (n.eval env))
  | .decodeSyndrome n => .decodeSyndrome (.lit (n.eval env))
  | .decodeSyndromeInput n input =>
      .decodeSyndromeInput (.lit (n.eval env)) (.lit (input.eval env))
  | .idleExtract p n => .idleExtract (.lit (p.eval env)) (.lit (n.eval env))
  | .ppmRotate a b c d =>
    .ppmRotate (.lit (a.eval env)) (.lit (b.eval env)) (.lit (c.eval env)) (.lit (d.eval env))
  | .ppmRotateNeg a b c d =>
    .ppmRotateNeg (.lit (a.eval env)) (.lit (b.eval env)) (.lit (c.eval env)) (.lit (d.eval env))
  | other => other

def operation (env : String → Nat) (op : SysOp) : SysOp :=
  { op with kind := kind env op.kind }

theorem start (env : String → Nat) (op : SysOp) :
    (operation env op).startAt = op.startAt := rfl

theorem hold (timing : SysParams) (env : String → Nat) (op : SysOp) :
    opHoldNsAt timing env (operation env op).kind = opHoldNsAt timing env op.kind := by
  cases op with
  | mk tag qs stamp ad wr re co ws =>
    cases tag <;> rfl

theorem allocations (env : String → Nat) (op : SysOp) :
    Lifetimes.allocationKeys env (operation env op) = Lifetimes.allocationKeys env op := by
  cases op with
  | mk tag qs stamp ad wr re co ws =>
    cases tag <;> rfl

theorem releases (env : String → Nat) (op : SysOp) :
    Lifetimes.releasedKeys env (operation env op) = Lifetimes.releasedKeys env op := by
  cases op with
  | mk tag qs stamp ad wr re co ws =>
    cases tag <;> rfl

theorem uses (env : String → Nat) (op : SysOp) :
    Lifetimes.usedKeys env (operation env op) = Lifetimes.usedKeys env op := by
  cases op with
  | mk tag qs stamp ad wr re co ws =>
    cases tag <;> rfl

theorem shape (env : String → Nat) (op : SysOp) :
    Lifetimes.shapeOK env (operation env op) = Lifetimes.shapeOK env op := by
  cases op with
  | mk tag qs stamp ad wr re co ws =>
    cases tag <;> rfl

theorem memory_step (timing : SysParams) (env : String → Nat)
    (before : Lifetimes.Ledger) (op : SysOp) :
    Lifetimes.step timing env before (operation env op) =
      Lifetimes.step timing env before op := by
  cases op with
  | mk tag qs stamp ad wr re co ws =>
    cases tag <;> rfl

theorem protocol_step (timing : SysParams) (env : String → Nat)
    (before : Protocol.State) (op : SysOp) :
    Protocol.step timing env before (operation env op) =
      Protocol.step timing env before op := by
  cases op with
  | mk tag qs stamp ad wr re co ws =>
    cases tag <;> rfl

theorem memory_run (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (before : Lifetimes.Ledger) : Lifetimes.run timing env (ops.map (operation env)) before =
      Lifetimes.run timing env ops before := by
  induction ops generalizing before with
  | nil => rfl
  | cons op rest ih => simp only [List.map_cons, Lifetimes.run, memory_step, ih]

theorem protocol_run (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (before : Protocol.State) : Protocol.run timing env (ops.map (operation env)) before =
      Protocol.run timing env ops before := by
  induction ops generalizing before with
  | nil => rfl
  | cons op rest ih => simp only [List.map_cons, Protocol.run, protocol_step, ih]

theorem supported (env : String → Nat) (op : SysOp) :
    VerifiedResources.supported env (operation env op) = VerifiedResources.supported env op := by
  cases op with
  | mk tag qs stamp ad wr re co ws =>
    cases tag <;> rfl

theorem factory (timing : SysParams) (env : String → Nat)
    (contracts : List VerifiedResources.FactoryFootprint) (op : SysOp) :
    VerifiedResources.factoryFits timing env contracts (operation env op) =
      VerifiedResources.factoryFits timing env contracts op := by
  cases op with
  | mk tag qs stamp ad wr re co ws =>
    cases tag <;> rfl

theorem timed (timing : SysParams) (env : String → Nat) (op : SysOp) :
    MachineContract.timed timing env (operation env op) = MachineContract.timed timing env op := by
  cases op with
  | mk tag qs stamp ad wr re co ws =>
    cases tag <;> rfl

theorem weight (timing : SysParams) (env : String → Nat)
    (contracts : List VerifiedResources.FactoryFootprint) (axis : MachineContract.Axis)
    (op : SysOp) :
    MachineContract.weight timing env axis (operation env op)
        (VerifiedResources.factoryDemand contracts) =
      MachineContract.weight timing env axis op (VerifiedResources.factoryDemand contracts) := by
  cases op with
  | mk tag qs stamp ad wr re co ws =>
    cases axis <;> cases tag <;> rfl

theorem service_load (timing : SysParams) (env : String → Nat)
    (contracts : List VerifiedResources.FactoryFootprint) (ops : List SysOp)
    (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing env axis
        (extra := VerifiedResources.factoryDemand contracts))
        (MachineContract.traceWindows timing env (ops.map (operation env))) time =
      Laws.loadAt (MachineContract.weight timing env axis
        (extra := VerifiedResources.factoryDemand contracts))
        (MachineContract.traceWindows timing env ops) time := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons, MachineContract.traceWindows, Laws.loadAt, List.filter_cons]
    simp only [hold, Laws.covers, start, Bool.and_eq_true, decide_eq_true_eq]
    by_cases active : op.startAt.toNs env ≤ time ∧
        time < op.startAt.toNs env + opHoldNsAt timing env op.kind
    · simp only [active, and_self, if_true, List.map_cons, List.sum_cons, weight]
      exact congrArg (MachineContract.weight timing env axis op
        (VerifiedResources.factoryDemand contracts) + ·) ih
    · simp only [active, if_false]
      exact ih

theorem service_peak (timing : SysParams) (env : String → Nat)
    (contracts : List VerifiedResources.FactoryFootprint) (ops : List SysOp)
    (axis : MachineContract.Axis) :
    Laws.peakSpec (MachineContract.weight timing env axis
        (extra := VerifiedResources.factoryDemand contracts))
        (MachineContract.traceWindows timing env (ops.map (operation env))) =
      Laws.peakSpec (MachineContract.weight timing env axis
        (extra := VerifiedResources.factoryDemand contracts))
        (MachineContract.traceWindows timing env ops) := by
  have loads := service_load timing env contracts ops axis
  simp only [MachineContract.traceWindows, List.map_map, Function.comp_def] at loads
  unfold Laws.peakSpec
  simp only [MachineContract.traceWindows, List.map_map, Function.comp_def]
  simp_rw [loads]
  simp only [start]

theorem capacity (timing : SysParams) (env : String → Nat)
    (supply : MachineContract.Supply) (peak : Nat)
    (contracts : List VerifiedResources.FactoryFootprint) (ops : List SysOp) :
    MachineContract.check timing env supply peak (ops.map (operation env))
        (VerifiedResources.factoryDemand contracts) =
      MachineContract.check timing env supply peak ops
        (VerifiedResources.factoryDemand contracts) := by
  simp only [MachineContract.check, List.all_map, Function.comp_def, timed, service_peak]

theorem completion (timing : SysParams) (env : String → Nat) (ops : List SysOp) :
    TextResourceAudit.completionNs timing env (ops.map (operation env)) =
      TextResourceAudit.completionNs timing env ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [TextResourceAudit.completionNs, List.map_cons]
    rw [hold, ih]
    rfl

theorem work (timing : SysParams) (env : String → Nat)
    (contracts : List VerifiedResources.FactoryFootprint) (ops : List SysOp)
    (axis : MachineContract.Axis) :
    ProgramResourceBounds.work timing env contracts axis
        (ops.map (operation env)) =
      ProgramResourceBounds.work timing env contracts axis ops := by
  simp only [ProgramResourceBounds.work, List.map_map, Function.comp_def, hold, weight]

theorem identities (env : String → Nat) (ops : List SysOp) :
    WholeTraceSSA.identities env (ops.map (operation env)) = WholeTraceSSA.identities env ops := by
  simp only [WholeTraceSSA.identities, WholeTraceSSA.allocations, ProtocolSSA.writes,
    List.flatMap_map]
  simp only [allocations]
  rfl

theorem ssa (env : String → Nat) (ops : List SysOp) :
    WholeTraceSSA.check env (ops.map (operation env)) = WholeTraceSSA.check env ops := by
  simp only [WholeTraceSSA.check, identities]

#verify_clean start
#verify_clean hold
#verify_clean allocations
#verify_clean releases
#verify_clean uses
#verify_clean shape
#verify_clean memory_step
#verify_clean protocol_step
#verify_clean memory_run
#verify_clean protocol_run
#verify_clean supported
#verify_clean factory
#verify_clean timed
#verify_clean weight
#verify_clean service_load
#verify_clean service_peak
#verify_clean capacity
#verify_clean completion
#verify_clean work
#verify_clean identities
#verify_clean ssa
end FormalRV.QParamSpecSys.PayloadNormalization
