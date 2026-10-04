import FormalRV.Examples.GE2021Readout.MaintenanceExpansion
import FormalRV.Examples.GE2021Readout.MaintenanceIterations
import FormalRV.Examples.GE2021Round.RepetitionSource
import FormalRV.QParamSpecSys.Normalization.FrameArithmetic

/-! Identify the actual compiled maintenance loop with the saved execution family. This
connects source arithmetic, nested clocks and fresh register frames without expanding a loop. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceNormalization
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open GE2021Round MaintenanceExpansion
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 16000000
set_option Elab.async false

def data (env : String → Nat) := env "rv_maint_patch" * 729
def ancilla (env : String → Nat) :=
  env "rv_pabase" + env "i" * (env "dataBlocks" * 19656 + 19711) +
    env "rv_maint_patch" * 19656 + 19711
def syndrome (env : String → Nat) :=
  env "rv_synbase" + MaintenanceSource.readoutCount env * 19710 +
    (MaintenanceSource.readoutCount env - 1) * 19710 +
    env "i" * ((MaintenanceSource.readoutCount env - 1) * 19710 +
      env "dataBlocks" * 19656 + 19711) +
    env "i" * 19710 + env "rv_maint_patch" * 19656 + 39420

theorem data_value (env : String → Nat) : dataExpr.eval env = data env := by rfl
theorem ancilla_value (env : String → Nat) : ancillaExpr.eval env =
    env "rv_pabase" + env "i" * (env "dataBlocks" * 19656 + 19711) +
      env "rv_maint_patch" * 19656 +
      (env "rv_maint_decode" * 3 + env "rv_maint_round") * 728 + 19711 := by rfl
theorem syndrome_value (env : String → Nat) : syndromeExpr.eval env =
    env "rv_synbase" + MaintenanceSource.readoutCount env * 19710 +
      (MaintenanceSource.readoutCount env - 1) * 19710 +
      env "i" * ((MaintenanceSource.readoutCount env - 1) * 19710 +
        env "dataBlocks" * 19656 + 19711) + env "i" * 19710 +
      env "rv_maint_patch" * 19656 +
      (env "rv_maint_decode" * 3 + env "rv_maint_round") * 728 + 39420 := by rfl

theorem addresses (globals locals : Bindings) (j k : Nat) :
    let env := envOf (locals ++ globals)
    let inner := envOf (roundLocals locals j k ++ globals)
    dataExpr.eval inner = data env ∧
      ancillaExpr.eval inner = ancilla env + 2184 * j + 728 * k ∧
      syndromeExpr.eval inner = syndrome env + 2184 * j + 728 * k := by
  dsimp only
  rw [data_value, ancilla_value, syndrome_value]
  simp [data, ancilla, syndrome, MaintenanceSource.readoutCount, roundLocals,
    batchLocals, List.cons_append, envOf]
  omega

theorem record_prefix (globals locals : Bindings) (j : Nat) :
    MaintenanceSource.recordPrefix (envOf (batchLocals locals j ++ globals)) + 39420 =
      syndrome (envOf (locals ++ globals)) + 2184 * j := by
  simp [MaintenanceSource.recordPrefix, syndrome, MaintenanceSource.readoutCount,
    batchLocals, List.cons_append, envOf]
  omega

theorem round_normalized (globals locals : Bindings) (offset j k : Nat) :
    let env := envOf (locals ++ globals)
    ((roundOps globals locals offset j k).map
      (OperandNormalization.operation Resource.program.env)).map
        (PayloadNormalization.operation Resource.program.env) =
      (((Repetition.body k).map
        (ClockTranslation.operation Resource.program.env (353800 * k))).map
        (RegisterOffset.operation Resource.program.env
          (MaintenanceIterations.quantum (data env) (ancilla env) j)
          (MaintenanceIterations.classical (syndrome env) j))).map
        (ClockTranslation.operation Resource.program.env (1073400 * j + (offset + 9820440))) := by
  dsimp only
  have values := addresses globals locals j k
  simp only [roundOps, values.1, values.2.1, values.2.2, LeafTemplate.normalized,
    Repetition.body, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro op member
  have payload := of_decide_eq_true (List.all_eq_true.mp RepetitionSource.leaf_payloads op member)
  have fixed : PayloadNormalization.operation Resource.program.env op = op := by
    simp only [PayloadNormalization.operation, payload]
  rw [FrameArithmetic.payload_clock, FrameArithmetic.payload_register, fixed,
    FrameArithmetic.register_clock, FrameArithmetic.register_add, FrameArithmetic.clock_add]
  have q : (fun reg ↦ Repetition.quantum k reg +
      MaintenanceIterations.quantum (data (envOf (locals ++ globals)))
        (ancilla (envOf (locals ++ globals))) j reg) =
      LeafTemplate.qDelta (data (envOf (locals ++ globals)))
        (ancilla (envOf (locals ++ globals)) + 2184*j + 728*k) := by
    funext reg
    cases reg <;> simp [Repetition.quantum, MaintenanceIterations.quantum, LeafTemplate.qDelta]
    omega
  have c : (fun reg ↦ Repetition.classical k reg +
      MaintenanceIterations.classical (syndrome (envOf (locals ++ globals))) j reg) =
      LeafTemplate.cDelta (syndrome (envOf (locals ++ globals)) + 2184*j + 728*k) := by
    funext reg
    simp [Repetition.classical, MaintenanceIterations.classical, LeafTemplate.cDelta]
    omega
  rw [q, c]
  have time : offset + j * 1073400 + k * 353800 + 9820440 =
      353800 * k + (1073400 * j + (offset + 9820440)) := by omega
  rw [time]

theorem decoder_normalized (globals locals : Bindings) (offset j : Nat)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) (legal : j < 9) :
    let env := envOf (locals ++ globals)
    PayloadNormalization.operation Resource.program.env
      (OperandNormalization.operation Resource.program.env
        (instantiateOp (batchLocals locals j ++ globals) (offset + j*1073400)
          MaintenanceSource.decoder)) =
      ClockTranslation.operation Resource.program.env (1073400*j + (offset + 9820440))
        (RegisterOffset.operation Resource.program.env
          (MaintenanceIterations.quantum (data env) (ancilla env) j)
          (MaintenanceIterations.classical (syndrome env) j) (MaintenanceBatch.decoder 3)) := by
  dsimp only
  have supply := ScopeBindings.push supplied "rv_maint_decode" j
  have lowClosed : exprClosed (ParameterScope.names ("rv_maint_decode" :: scope))
      MaintenanceSource.band.base = true := by decide +kernel
  have hiClosed : exprClosed (ParameterScope.names ("rv_maint_decode" :: scope))
      MaintenanceSource.band.hi = true := by decide +kernel
  have lo := substIdx_closed_eval (ParameterScope.closure_transfer supply lowClosed)
    Resource.program.env
  have hi := substIdx_closed_eval (ParameterScope.closure_transfer supply hiClosed)
    Resource.program.env
  have size := substIdx_closed_eval (ParameterScope.closure_transfer supply seed_rounds)
    Resource.program.env
  change (substIdx (literalBindings (batchLocals locals j ++ globals))
    MaintenanceSource.band.base).eval Resource.program.env =
      MaintenanceSource.band.base.eval (envOf (batchLocals locals j ++ globals)) at lo
  change (substIdx (literalBindings (batchLocals locals j ++ globals))
    MaintenanceSource.band.hi).eval Resource.program.env =
      MaintenanceSource.band.hi.eval (envOf (batchLocals locals j ++ globals)) at hi
  change (substIdx (literalBindings (batchLocals locals j ++ globals))
    MaintenanceSource.rounds).eval Resource.program.env =
      MaintenanceSource.rounds.eval (envOf (batchLocals locals j ++ globals)) at size
  have count := batch_count globals locals j legal
  have low := MaintenanceSource.lower_endpoint (envOf (batchLocals locals j ++ globals))
  have high := MaintenanceSource.upper_endpoint (envOf (batchLocals locals j ++ globals))
  rw [count] at low high
  have base := record_prefix globals locals j
  have legalEnv : envOf (batchLocals locals j ++ globals) "rv_maint_decode" < 9 := by
    simpa only [batchLocals, List.cons_append, ScopeBindings.value_here] using legal
  have stamp := MaintenanceSource.decoder_start _ legalEnv
  have tag : MaintenanceSource.band.reg = .syndrome := rfl
  have shape : MaintenanceSource.decoder =
      {kind := .decodeSyndrome MaintenanceSource.rounds, qubits := [],
       startAt := MaintenanceSource.decoder.startAt, reads := [MaintenanceSource.band]} := rfl
  conv_lhs => rw [shape]
  simp only [instantiateOp, substOp, OperandNormalization.operation, RegisterOffset.operation,
    RegisterOffset.band, PayloadNormalization.operation, PayloadNormalization.kind,
    List.map_cons, List.map_nil, Nat.add_zero, lo, hi, size, count, low, high, stamp, tag,
    MaintenanceBatch.decoder, MaintenanceIterations.classical, LeafTemplate.cDelta,
    ClockTranslation.operation]
  simp only [Time.toNs, nexpr_eval, Nat.zero_add]
  have lower : MaintenanceSource.recordPrefix (envOf (batchLocals locals j ++ globals)) +
      (1 - 3 * 728) + 39420 = syndrome (envOf (locals ++ globals)) + 2184*j := by omega
  have upper : MaintenanceSource.recordPrefix (envOf (batchLocals locals j ++ globals)) +
      3 * 728 + 39419 = 728*3-1 + (syndrome (envOf (locals ++ globals)) + 2184*j) := by omega
  rw [lower, upper]
  have time : offset + j*1073400 + 10881840 =
      353800*3 + (1073400*j + (offset+9820440)) := by omega
  rw [time]

theorem batch_normalized (globals locals : Bindings) (offset j : Nat)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) (legal : j < 9) :
    let env := envOf (locals ++ globals)
    ((batchOps globals locals offset j).map
      (OperandNormalization.operation Resource.program.env)).map
        (PayloadNormalization.operation Resource.program.env) =
      (MaintenanceIterations.body (data env) (ancilla env) (syndrome env) j).map
        (ClockTranslation.operation Resource.program.env (1073400*j + (offset+9820440))) := by
  dsimp only
  simp only [batchOps, List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
    round_normalized, decoder_normalized globals locals offset j supplied legal,
    MaintenanceIterations.body, MaintenanceBatch.operations, Repetition.operations,
    List.map_append, List.map_flatMap, List.map_cons, List.map_nil]

/-- The actual source trace is exactly the saved nine-batch execution after scalar evaluation. -/
theorem normalized (globals locals : Bindings) (offset : Nat)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    let env := envOf (locals ++ globals)
    ((operations globals locals offset).map
      (OperandNormalization.operation Resource.program.env)).map
        (PayloadNormalization.operation Resource.program.env) =
      MaintenanceIterations.operations 9 (data env) (ancilla env) (syndrome env)
        (offset + 9820440) := by
  dsimp only
  simp only [operations, List.map_flatMap, MaintenanceIterations.operations]
  apply List.flatMap_congr
  intro j member
  exact batch_normalized globals locals offset j supplied (List.mem_range.mp member)

#verify_clean data_value
#verify_clean ancilla_value
#verify_clean syndrome_value
#verify_clean addresses
#verify_clean record_prefix
#verify_clean round_normalized
#verify_clean decoder_normalized
#verify_clean batch_normalized
#verify_clean normalized
end FormalRV.Examples.GE2021Readout.MaintenanceNormalization
