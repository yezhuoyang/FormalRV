import FormalRV.Compile.Index.IndexScope
import FormalRV.Compile.System.Protocol.SystemSites
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSequence
import FormalRV.QParamSpecSys.Machine.DecodeBatching

/-! Zero-or-one service wrappers use ordinary SysProg loops. Their body executes exactly
once for a positive payload, at the entry offset; zero payload executes nothing. Freshness
preserves inherited allocation and retirement operands independently of the binder spelling.
Lifetime admission, including the release's location after the last use, remains mandatory. -/
namespace FormalRV.Compile.SystemPresence

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open FormalRV.QParamPPM.Instrument SystemInstrument
set_option autoImplicit false

def present (count : IdxExpr) : IdxExpr := .sub (.lit 1) (.sub (.lit 1) count)

theorem present_eval (count : IdxExpr) (env : Environment) :
    (present count).eval env = if count.eval env = 0 then 0 else 1 := by
  simp only [present, nexpr_eval]
  split <;> omega

/-- Full branch lists, errors, entry records and caller quantum state are preserved. -/
theorem execution {α : Type*} (leaf : Leaf α) (calls : Calls α) (env : Environment)
    (offset : Nat) (binder : String) (count : IdxExpr) (period : Time) (body : SysProg)
    (state : State α) :
    run leaf calls env offset (.forRange binder (.lit 0) (present count) period body) state =
      if count.eval env = 0 then .ok [state]
      else run leaf calls (SystemInstrument.bind env binder 0) offset body state := by
  simp only [run, nexpr_eval, Nat.sub_zero, present_eval]
  by_cases empty : count.eval env = 0
  · simp [empty, runIndices, pureStep]
  · simp only [empty, if_false, List.range_succ, List.range_zero, List.nil_append,
      runIndices, Nat.zero_add, Nat.zero_mul, Nat.add_zero]
    change follow (run leaf calls (SystemInstrument.bind env binder 0) offset body state)
      pureStep = _
    cases run leaf calls (SystemInstrument.bind env binder 0) offset body state <;>
      simp [follow, SystemInstrumentSequence.collect_pure]

def acquire (base count start : IdxExpr) : SysOp :=
  {kind := .requestAncilla count, qubits := [SystemSites.encode .anc base count],
    startAt := ⟨start, .ns⟩}

def retire (base count start : IdxExpr) : SysOp :=
  {kind := .releaseAncilla count, qubits := [SystemSites.encode .anc base count],
    startAt := ⟨start, .ns⟩}

theorem scoped_sites (binder : String) (base count : IdxExpr)
    (baseFree : IndexScope.absent binder base = true)
    (countFree : IndexScope.absent binder count = true) (env : Environment) (i fallback : Nat) :
    Lifetimes.keysOf (SystemInstrument.bind env binder i) fallback
      [SystemSites.encode .anc base count] =
      (List.range (count.eval env)).map (fun j ↦ (Reg.anc, base.eval env + j)) := by
  change siteKeysAt _ _ _ ++ [] = _
  rw [List.append_nil, SystemSites.encode_keys]
  have hb := IndexScope.independent binder base baseFree env [] i
  have hn := IndexScope.independent binder count countFree env [] i
  change base.eval (SystemInstrument.bind env binder i) = base.eval env at hb
  change count.eval (SystemInstrument.bind env binder i) = count.eval env at hn
  rw [hb, hn]

/-- Acquisition and deferred retirement name exactly the same physical identities, even
when the compiler selects different fresh binders and the retirement time changes. -/
theorem paired_keys (allocationBinder releaseBinder : String) (base count beginAt endAt : IdxExpr)
    (baseA : IndexScope.absent allocationBinder base = true)
    (countA : IndexScope.absent allocationBinder count = true)
    (baseR : IndexScope.absent releaseBinder base = true)
    (countR : IndexScope.absent releaseBinder count = true) (env : Environment) :
    Lifetimes.allocationKeys (SystemInstrument.bind env allocationBinder 0)
      (acquire base count beginAt) =
    Lifetimes.releasedKeys (SystemInstrument.bind env releaseBinder 0)
      (retire base count endAt) := by
  change Lifetimes.keysOf _ _ _ = Lifetimes.keysOf _ _ _
  dsimp only [acquire, retire]
  rw [scoped_sites allocationBinder base count baseA countA,
    scoped_sites releaseBinder base count baseR countR]

theorem timestamp (binder : String) (start : IdxExpr)
    (free : IndexScope.absent binder start = true) (env : Environment) :
    (⟨start, .ns⟩ : Time).toNs (SystemInstrument.bind env binder 0) = start.eval env :=
  IndexScope.independent binder start free env [] 0

theorem acquisition_duration (timing : SysParams) (env : Environment) (base count start : IdxExpr) :
    opHoldNsAt timing env (acquire base count start).kind = timing.resetNs := rfl

theorem retirement_duration (timing : SysParams) (env : Environment) (base count start : IdxExpr) :
    opHoldNsAt timing env (retire base count start).kind = 0 := rfl

/-- The wrapper cannot turn n prepared qubits into a one-qubit service request. -/
theorem ancilla_bandwidth (timing : SysParams) (env : Environment) (base count start : IdxExpr)
    (capacity : Nat) (positive : 0 < timing.resetNs) :
    MachineContract.weight timing env .ancilla (acquire base count start) ≤ capacity ↔
      count.eval env * 1000 ≤ capacity * timing.resetNs := by
  change MachineContract.ratePerUs (count.eval env) timing.resetNs + 0 ≤ capacity ↔ _
  rw [Nat.add_zero]
  exact ⟨DecodeBatching.rate_work positive, DecodeBatching.rate_fits positive⟩

theorem captured_payload : (.var "rv_alloc_present" : IdxExpr).eval
    (SystemInstrument.bind (fun _ ↦ 3) "rv_alloc_present" 0) = 0 := rfl

#verify_clean present_eval
#verify_clean execution
#verify_clean scoped_sites
#verify_clean paired_keys
#verify_clean timestamp
#verify_clean acquisition_duration
#verify_clean retirement_duration
#verify_clean ancilla_bandwidth
#verify_clean captured_payload

end FormalRV.Compile.SystemPresence
