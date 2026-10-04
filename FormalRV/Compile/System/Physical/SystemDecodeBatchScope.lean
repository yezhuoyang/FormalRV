import FormalRV.Compile.Index.IndexScope
import FormalRV.Compile.System.Physical.SystemDecode
import FormalRV.QParamSpecSys.Machine.DecodeBatching
import FormalRV.QParamSpecSys.Services.IdentityServices

/-! Lexical correctness of the actual arithmetic in R2's compiler-owned decoder batches.
This connects generated loop operands to the existing complete-round coverage and bandwidth
theorems. It does not permit splitting an arbitrary source-authored atomic decode. -/
namespace FormalRV.Compile.SystemDecodeBatchScope

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
set_option autoImplicit false

def sizeExpr (binder : String) (rounds : IdxExpr) (capacity : Nat) : IdxExpr :=
  .sub (.lit capacity) (.sub (.lit capacity) (.sub rounds (.mul (.var binder) (.lit capacity))))

def jobsExpr (rounds : IdxExpr) (capacity : Nat) : IdxExpr :=
  .add (.sub (.lit 1) (.sub (.lit 1) rounds)) (.div (.sub rounds (.lit 1)) (.lit capacity))

def operation (binder : String) (rounds base start : IdxExpr) (capacity checks : Nat)
    (reg : CReg) : SysOp :=
  { kind := .decodeSyndrome (sizeExpr binder rounds capacity), qubits := [],
    startAt := ⟨start, .ns⟩,
    reads := [SystemSelectors.encode reg
      (.add base (.mul (.mul (.var binder) (.lit capacity)) (.lit checks)))
      (.mul (sizeExpr binder rounds capacity) (.lit checks))] }

theorem size_eval (binder : String) (rounds : IdxExpr) (capacity : Nat)
    (free : IndexScope.absent binder rounds = true) (env : String → Nat) (i : Nat) :
    (sizeExpr binder rounds capacity).eval (SystemInstrument.bind env binder i) =
      DecodeBatching.size (rounds.eval env) capacity i := by
  have invariant := IndexScope.independent binder rounds free env [] i
  change rounds.eval (SystemInstrument.bind env binder i) = rounds.eval env at invariant
  simpa [sizeExpr, nexpr_eval, invariant, SystemInstrument.bind] using
    DecodeBatching.emitted_size (rounds.eval env) capacity i

theorem jobs_eval (rounds : IdxExpr) (capacity : Nat) (env : String → Nat) :
    (jobsExpr rounds capacity).eval env = DecodeBatching.jobs (rounds.eval env) capacity :=
  DecodeBatching.emitted_jobs _ _

theorem keys (binder : String) (rounds base start : IdxExpr) (capacity checks : Nat)
    (reg : CReg) (freeRounds : IndexScope.absent binder rounds = true)
    (freeBase : IndexScope.absent binder base = true) (env : String → Nat) (i : Nat) :
    Protocol.recordKeys (SystemInstrument.bind env binder i)
      (operation binder rounds base start capacity checks reg).reads =
      SystemSelectors.rangeKeys reg (base.eval env + i * capacity * checks)
        (DecodeBatching.size (rounds.eval env) capacity i * checks) := by
  change Protocol.bandKeys _ _ ++ [] = _
  rw [List.append_nil, SystemSelectors.encode_keys]
  have invariant := IndexScope.independent binder base freeBase env [] i
  change (base.eval (SystemInstrument.bind env binder i)) = base.eval env at invariant
  simp only [nexpr_eval, size_eval binder rounds capacity freeRounds, invariant]
  simp [SystemInstrument.bind]

theorem start_time (binder : String) (rounds base start : IdxExpr) (capacity checks : Nat)
    (reg : CReg) (free : IndexScope.absent binder start = true)
    (env : String → Nat) (offset latency i : Nat) :
    offset + i * latency + (operation binder rounds base start capacity checks reg).startAt.toNs
      (SystemInstrument.bind env binder i) = offset + i * latency + start.eval env := by
  have invariant := IndexScope.independent binder start free env [] i
  change start.eval (SystemInstrument.bind env binder i) = start.eval env at invariant
  simp [operation, Time.toNs, invariant]

theorem record_member (reg : CReg) (base first count record : Nat) :
    (reg, base + record) ∈ SystemSelectors.rangeKeys reg (base + first) count ↔
      first ≤ record ∧ record < first + count := by
  simp only [SystemSelectors.rangeKeys, List.mem_map, List.mem_range, Prod.mk.injEq,
    true_and]
  constructor
  · rintro ⟨i, hi, equal⟩
    omega
  · rintro ⟨lower, upper⟩
    exact ⟨record - first, by omega, by omega⟩

/-- All records of every source round occur in exactly one actual decoder batch. -/
theorem unique_record (binder : String) (rounds base start : IdxExpr) (capacity checks : Nat)
    (reg : CReg) (freeRounds : IndexScope.absent binder rounds = true)
    (freeBase : IndexScope.absent binder base = true) (env : String → Nat)
    (positive : 0 < capacity) (hasChecks : 0 < checks) (record : Nat)
    (inside : record < rounds.eval env * checks) : ∃! i,
    i < (jobsExpr rounds capacity).eval env ∧
      (reg, base.eval env + record) ∈ Protocol.recordKeys (SystemInstrument.bind env binder i)
        (operation binder rounds base start capacity checks reg).reads := by
  simp only [jobs_eval, keys binder rounds base start capacity checks reg freeRounds freeBase,
    record_member]
  simpa only [Nat.add_mul] using
    DecodeBatching.unique_record_batch (rounds.eval env) capacity checks record
      positive hasChecks inside

/-- The count-based bandwidth theorem now applies to the real operation's record operands. -/
theorem bandwidth (binder : String) (rounds base start : IdxExpr) (checks bandwidth : Nat)
    (reg : CReg) (timing : SysParams) (freeRounds : IndexScope.absent binder rounds = true)
    (freeBase : IndexScope.absent binder base = true) (env : String → Nat) (i : Nat)
    (positive : 0 < timing.decoderLatencyNs) :
    MachineContract.weight timing (SystemInstrument.bind env binder i) .classical
      (operation binder rounds base start
        (DecodeBatching.limit bandwidth timing.decoderLatencyNs checks) checks reg) ≤
      bandwidth := by
  have volume := congrArg List.length (keys binder rounds base start
    (DecodeBatching.limit bandwidth timing.decoderLatencyNs checks) checks reg
    freeRounds freeBase env i)
  rw [IdentityTransport.record_count] at volume
  simp only [SystemSelectors.rangeKeys, List.length_map, List.length_range] at volume
  change MachineContract.ratePerUs (bandBits _ _ + 0) timing.decoderLatencyNs + 0 ≤ bandwidth
  rw [Nat.add_zero, Nat.add_zero, volume]
  exact DecodeBatching.batch_fits _ _ _ _ _ positive

theorem decoder_slot (binder : String) (rounds base start : IdxExpr) (capacity checks : Nat)
    (reg : CReg) (timing : SysParams) (env : String → Nat) :
    MachineContract.weight timing env .decoders
      (operation binder rounds base start capacity checks reg) = 1 := rfl

theorem duration (binder : String) (rounds base start : IdxExpr) (capacity checks : Nat)
    (reg : CReg) (timing : SysParams) (env : String → Nat) :
    opHoldNsAt timing env (operation binder rounds base start capacity checks reg).kind =
      timing.decoderLatencyNs := rfl

/-- A decoder's slot ends before any later slot starts; one decoder can serve this loop. -/
theorem slots_disjoint (origin latency first second : Nat) (before : first < second) :
    origin + first * latency + latency ≤ origin + second * latency := by
  have ordered := Nat.mul_le_mul_right latency (show first + 1 ≤ second by omega)
  simp only [Nat.add_mul, Nat.one_mul] at ordered
  omega

theorem captured_count_changes_batch :
    (sizeExpr "rv_maint_decode" (.var "rv_maint_decode") 2).eval
      (SystemInstrument.bind (fun _ ↦ 5) "rv_maint_decode" 0) = 0 ∧
      DecodeBatching.size 5 2 0 = 2 := by decide +kernel

/-- A machine-sized batch is an actual successful identity service in the ideal quantum
instrument. Every record still needs protocol readiness and resource admission separately. -/
theorem physical_identity {n : Nat} (arena : SystemEncoder.Block n)
    (physical : arena.reg ≠ .patch) (binder : String) (rounds base start : IdxExpr)
    (capacity checks : Nat) (reg : CReg) (freeRounds : IndexScope.absent binder rounds = true)
    (freeBase : IndexScope.absent binder base = true) (env : String → Nat) (i offset : Nat)
    (positive : 0 < capacity) (hasChecks : 0 < checks)
    (present : i < DecodeBatching.jobs (rounds.eval env) capacity)
    (state : FormalRV.QParamPPM.Instrument.State
      (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    SystemPhysicalInstrument.leaf arena (SystemInstrument.bind env binder i) offset
      (operation binder rounds base start capacity checks reg) state = .ok [state] := by
  have sizePositive := DecodeBatching.positive_size positive present
  have volume := Nat.mul_pos sizePositive hasChecks
  have exactKeys := keys binder rounds base start capacity checks reg freeRounds freeBase env i
  have single := exactKeys
  change Protocol.bandKeys _ _ ++ [] = _ at single
  rw [List.append_nil] at single
  have unique : (SystemSelectors.rangeKeys reg (base.eval env + i * capacity * checks)
      (DecodeBatching.size (rounds.eval env) capacity i * checks)).Nodup := by
    apply List.Nodup.map _ List.nodup_range
    intro a b same
    exact Nat.add_left_cancel (congrArg Prod.snd same)
  have nonempty : (SystemSelectors.rangeKeys reg (base.eval env + i * capacity * checks)
      (DecodeBatching.size (rounds.eval env) capacity i * checks)).isEmpty = false := by
    simp [SystemSelectors.rangeKeys, Nat.ne_of_gt volume]
  have valid : Protocol.bandsValid (SystemInstrument.bind env binder i)
      (operation binder rounds base start capacity checks reg).reads = true := by
    unfold Protocol.bandsValid
    rw [exactKeys]
    change ((! (Protocol.bandKeys _ _).isEmpty && true) && decide _) = true
    rw [single]
    simp [nonempty, unique]
  have reader : SystemPhysicalInstrument.read (SystemInstrument.bind env binder i) arena
      (operation binder rounds base start capacity checks reg) = some .service := by
    unfold SystemPhysicalInstrument.read
    rw [valid]
    simp [operation, SystemSurgery.annotationsValid, Lifetimes.validSites, Lifetimes.keysOf,
      Protocol.bandsValid, Protocol.recordKeys, physical,
      size_eval binder rounds capacity freeRounds, Nat.ne_of_gt sizePositive]
  unfold SystemPhysicalInstrument.leaf
  rw [reader]
  rfl

#verify_clean size_eval
#verify_clean jobs_eval
#verify_clean keys
#verify_clean start_time
#verify_clean record_member
#verify_clean unique_record
#verify_clean bandwidth
#verify_clean decoder_slot
#verify_clean duration
#verify_clean slots_disjoint
#verify_clean captured_count_changes_batch
#verify_clean physical_identity

end FormalRV.Compile.SystemDecodeBatchScope
