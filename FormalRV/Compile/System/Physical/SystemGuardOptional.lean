import FormalRV.Compile.System.Physical.SystemGuardRead
import FormalRV.Compile.System.Protocol.SystemPresence

/-! A symbolic empty selector keeps its parity group but performs no transfer. Nonempty
groups execute ordinary, strictly validated frame services. These rules preserve successful
physical execution; protocol readiness, completion and simultaneous bandwidth remain separate
canonical admission obligations. Splitting transfers rounds each service's rate separately. -/
namespace FormalRV.Compile.SystemGuardOptional

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open FormalRV.QParamPPM.Instrument SystemInstrument
set_option autoImplicit false

def optional (binder : String) (count : IdxExpr) (band : RecordBand) (start : Time) : SysProg :=
  .forRange binder (.lit 0) (SystemPresence.present count) ⟨.lit 0, .ns⟩
    (.op (SystemGuardRead.operation [band] start))

theorem encoded_valid (env : Environment) (reg : CReg) (base count : IdxExpr)
    (positive : 0 < count.eval env) :
    Protocol.bandsValid env [SystemSelectors.encode reg base count] = true := by
  have unique : (SystemSelectors.rangeKeys reg (base.eval env) (count.eval env)).Nodup := by
    apply List.Nodup.map _ List.nodup_range
    intro a b same
    exact Nat.add_left_cancel (congrArg Prod.snd same)
  have nonempty : (SystemSelectors.rangeKeys reg (base.eval env)
      (count.eval env)).isEmpty = false := by
    simp [SystemSelectors.rangeKeys, Nat.ne_of_gt positive]
  simp [Protocol.bandsValid, Protocol.recordKeys, SystemSelectors.encode_keys, nonempty, unique]

theorem scoped_keys (binder : String) (env : Environment) (reg : CReg) (base count : IdxExpr)
    (baseFree : IndexScope.absent binder base = true)
    (countFree : IndexScope.absent binder count = true) :
    Protocol.bandKeys (SystemInstrument.bind env binder 0) (SystemSelectors.encode reg base count) =
      SystemSelectors.rangeKeys reg (base.eval env) (count.eval env) := by
  rw [SystemSelectors.encode_keys]
  have hb := IndexScope.independent binder base baseFree env [] 0
  have hn := IndexScope.independent binder count countFree env [] 0
  change base.eval (SystemInstrument.bind env binder 0) = base.eval env at hb
  change count.eval (SystemInstrument.bind env binder 0) = count.eval env at hn
  rw [hb, hn]

/-- No read is required to be valid on the unreachable zero-payload branch. -/
theorem identity {n : Nat} (arena : SystemEncoder.Block n) (physical : arena.reg ≠ .patch)
    (env : Environment) (binder : String) (count : IdxExpr) (band : RecordBand) (start : Time)
    (valid : 0 < count.eval env →
      Protocol.bandsValid (SystemInstrument.bind env binder 0) [band] = true)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) (offset : Nat)
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls env offset
      (optional binder count band start) state = .ok [state] := by
  rw [optional, SystemPresence.execution]
  split
  · rfl
  · rename_i nonzero
    exact SystemGuardRead.identity arena _ [band] start physical (valid (by omega)) offset state

theorem encoded_identity {n : Nat} (arena : SystemEncoder.Block n)
    (physical : arena.reg ≠ .patch) (env : Environment) (binder : String)
    (reg : CReg) (base count : IdxExpr) (start : Time)
    (countFree : IndexScope.absent binder count = true)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) (offset : Nat)
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls env offset
      (optional binder count (SystemSelectors.encode reg base count) start) state =
        .ok [state] := by
  apply identity arena physical env binder count _ start _ calls offset state
  intro positive
  apply encoded_valid
  exact (IndexScope.independent binder count countFree env [] 0).symm ▸ positive

/-- Quantum identity does not erase the service from the executed resource trace. -/
theorem trace {n : Nat} (arena : SystemEncoder.Block n) (physical : arena.reg ≠ .patch)
    (env : Environment) (binder : String) (count : IdxExpr) (band : RecordBand) (start : Time)
    (valid : 0 < count.eval env →
      Protocol.bandsValid (SystemInstrument.bind env binder 0) [band] = true)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ ×
      List SystemInstrumentTrace.Event)) (offset : Nat)
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    run (SystemInstrumentTrace.leaf (SystemPhysicalInstrument.leaf arena)) calls env offset
      (optional binder count band start) (SystemInstrumentTrace.attach [] state) =
      if count.eval env = 0 then .ok [SystemInstrumentTrace.attach [] state] else
        .ok [SystemInstrumentTrace.attach
          [⟨SystemInstrument.bind env binder 0, offset, SystemGuardRead.operation [band] start⟩]
          state] := by
  rw [optional, SystemPresence.execution]
  split
  · rfl
  · rename_i nonzero
    simp [run, SystemInstrumentTrace.leaf, SystemInstrumentTrace.record,
      SystemInstrumentTransport.stateMap, SystemInstrumentTrace.attach,
      SystemGuardRead.identity arena _ [band] start physical (valid (by omega)) offset state]

/-- A proved read-only prefix composes with any caller, including arbitrary nested guards,
loops and opaque calls, without re-proving the caller's quantum behavior. -/
theorem prepend_identity {α : Type*} (leaf : Leaf α) (calls : Calls α) (env : Environment)
    (offset : Nat) (before body : SysProg) (state : State α)
    (unchanged : run leaf calls env offset before state = .ok [state]) :
    run leaf calls env offset (.seq before body) state = run leaf calls env offset body state := by
  change follow (run leaf calls env offset before state) (run leaf calls env offset body) = _
  rw [unchanged]
  simp only [follow, collect]
  cases run leaf calls env offset body state <;> simp

theorem encoded_volume (env : Environment) (reg : CReg) (base count : IdxExpr) :
    bandBits env [SystemSelectors.encode reg base count] = count.eval env := by
  simpa [bandBits, SystemSelectors.encode, RecordBand.lenOf, nexpr_eval] using
    RangeEncoding.width (base.eval env) (count.eval env)

/-- Every active transfer uses its full payload and the machine's actual frame latency. -/
theorem bandwidth (timing : SysParams) (env : Environment) (reg : CReg)
    (base count : IdxExpr) (start : Time) (capacity : Nat)
    (positive : 0 < timing.frameUpdateNs) :
    MachineContract.weight timing env .classical
        (SystemGuardRead.operation [SystemSelectors.encode reg base count] start) ≤ capacity ↔
      count.eval env * 1000 ≤ capacity * timing.frameUpdateNs := by
  rw [SystemGuardRead.bandwidth_iff timing env _ start capacity positive, encoded_volume]

#verify_clean encoded_valid
#verify_clean scoped_keys
#verify_clean identity
#verify_clean encoded_identity
#verify_clean trace
#verify_clean prepend_identity
#verify_clean encoded_volume
#verify_clean bandwidth

end FormalRV.Compile.SystemGuardOptional
