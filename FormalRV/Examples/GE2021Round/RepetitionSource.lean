import FormalRV.Examples.GE2021Round.LeafTemplate
import FormalRV.Examples.GE2021Round.RepetitionInput
import FormalRV.Examples.GE2021Round.RepetitionServices
import FormalRV.QParamSpecSys.Materialize.MaterializeCompleteness
import FormalRV.QParamSpecSys.Normalization.PayloadNormalization
import FormalRV.QParamSpecSys.CallContracts.SourceEnvironmentLayout

/-! Exact source expansion of the compact parametric caller. Arithmetic remains in the
source trace. Proved operand/payload normalization identifies it with the saved physical
family, without materializing a selected loop count. -/
namespace FormalRV.Examples.GE2021Round.RepetitionSource
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize Resource
open FormalRV.QParamSys.Parser
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def globals (n : Nat) : Bindings := [("n", n)]
def file (n : Nat) : SysFile := { RepetitionInput.caller with witness := globals n }
def args : List IdxExpr := [.lit 0, .mul (.lit 728) (.var "i"), .mul (.lit 728) (.var "i")]
def callTime : Time := ⟨.lit 0, .ns⟩
def period : Time := ⟨.lit 353800, .ns⟩
def loopBody : SysProg := .call "surfaceRound" args callTime
def loop : SysProg := .forRange "i" (.lit 0) (.var "n") period loopBody
def decoder : SysOp := match RepetitionInput.caller.body with
  | .seq _ (.op op) => op
  | _ => {kind := .decodeSyndrome (.lit 0), qubits := [], startAt := ⟨.lit 0, .ns⟩}

theorem file_shape (n : Nat) : (file n).body = .seq loop (.op decoder) := rfl
theorem found (n : Nat) : (file n).gadgets.find? (fun g ↦ g.name == "surfaceRound") =
    some LeafInput.gadget := rfl
theorem parsed_witness : file 27 = RepetitionInput.caller := rfl

def callOps (n i : Nat) := LeafTemplate.ops (globals n) 0 (728 * i) (728 * i) (353800 * i)
def decodeOp (n : Nat) := instantiateOp (globals n) 0 decoder
def ops (n : Nat) := (List.range n).flatMap (callOps n) ++ [decodeOp n]

theorem call_source (n i : Nat) : Expands (file n).gadgets (globals n) [("i", i)] []
    (353800 * i) loopBody (callOps n i) := by
  apply Expands.call (gadget := LeafInput.gadget) rfl (found n) (by rfl)
  have saved := LeafTemplate.source (file n).gadgets (globals n)
    0 (728 * i) (728 * i) (353800 * i) ["surfaceRound"]
  simpa only [args, callTime, Time.toNs, nexpr_eval, envOf, List.map_cons,
    List.map_nil, List.zip_cons_cons, List.zip_nil_left, List.find?_cons,
    Bool.true_eq, if_true, Option.map_some, Option.getD_some, Nat.add_zero] using saved

theorem trips (n : Nat) (indices : List Nat) :
    Trips (file n).gadgets (globals n) [] [] 0 "i" 0 353800 loopBody indices
      (indices.flatMap (callOps n)) := by
  induction indices with
  | nil => exact .nil
  | cons i rest ih =>
      apply Trips.cons _ ih
      simpa only [Nat.zero_add, Nat.mul_comm] using call_source n i

theorem source (n : Nat) : Expands (file n).gadgets (file n).witness [] [] 0
    (file n).body (ops n) := by
  rw [file_shape]
  apply Expands.seq
  · apply Expands.loop (by rfl)
    exact trips n (List.range n)
  · exact Expands.op (by rfl)

theorem closed (n : Nat) : (ops n).all (opClosed []) = true :=
  SourceEnvironmentLayout.expanded_closed (source n)

theorem declarations (n : Nat) : declarationsOK (file n).witness (file n).gadgets = true := by
  rfl

theorem executable (n : Nat) : ∃ fuel, materialize fuel (file n).witness (file n).gadgets
    (file n).body = some (ops n) := MaterializeCompleteness.executable (source n) (declarations n)

theorem call_normalized (n i : Nat) :
    (callOps n i).map (OperandNormalization.operation program.env) =
      (Repetition.body i).map (ClockTranslation.operation program.env (353800 * i)) := by
  have q : LeafTemplate.qDelta 0 (728 * i) = Repetition.quantum i := by
    funext reg; cases reg <;> rfl
  have c : LeafTemplate.cDelta (728 * i) = Repetition.classical i := rfl
  simpa only [q, c] using LeafTemplate.normalized (globals n) 0 (728 * i) (728 * i) (353800 * i)

theorem leaf_payloads : LeafInput.leafOps.all
    (fun op ↦ decide (PayloadNormalization.kind program.env op.kind = op.kind)) = true := by
  decide +kernel

theorem calls_payloads (i : Nat) :
    ((Repetition.body i).map (ClockTranslation.operation program.env (353800 * i))).map
        (PayloadNormalization.operation program.env) =
      (Repetition.body i).map (ClockTranslation.operation program.env (353800 * i)) := by
  simp only [Repetition.body, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro op member
  have kind := of_decide_eq_true (List.all_eq_true.mp leaf_payloads op member)
  unfold PayloadNormalization.operation ClockTranslation.operation RegisterOffset.operation
  simp only [kind]

theorem decoder_normalized (n : Nat) :
    PayloadNormalization.operation program.env
      (OperandNormalization.operation program.env (decodeOp n)) =
        RepetitionDecode.decoder n (RepetitionServices.inputNs n) := by
  have arithmetic : 728 * n * 1000 + 192 - 1 = 728000 * n + 191 := by omega
  change
    ({ kind := .decodeSyndromeInput (.lit n) (.lit ((728000 * n + 191) / 192))
       qubits := []
       startAt := ⟨.lit (0 + 353800 * n), .ns⟩
       reads := [⟨.lit 0, .lit (728 * n - 1), .syndrome⟩] } : SysOp) = _
  simp only [RepetitionDecode.decoder, RepetitionServices.inputNs, DecoderInputTime.transfer,
    arithmetic, Nat.zero_add]

theorem normalized (n : Nat) :
    ((ops n).map (OperandNormalization.operation program.env)).map
      (PayloadNormalization.operation program.env) = RepetitionServices.operations n := by
  simp only [ops, List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
    call_normalized, calls_payloads, decoder_normalized]
  rfl

theorem operation_count (n : Nat) : (ops n).length = 6084 * n + 1 := by
  have calls : ((List.range n).flatMap (callOps n)).length = 6084 * n := by
    simp only [List.length_flatMap, callOps, LeafTemplate.operation_count, List.map_const',
      List.length_range, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  simp only [ops, List.length_append, calls, List.length_singleton]

#verify_clean file_shape
#verify_clean found
#verify_clean parsed_witness
#verify_clean call_source
#verify_clean trips
#verify_clean source
#verify_clean closed
#verify_clean declarations
#verify_clean executable
#verify_clean call_normalized
#verify_clean leaf_payloads
#verify_clean calls_payloads
#verify_clean decoder_normalized
#verify_clean normalized
#verify_clean operation_count
end FormalRV.Examples.GE2021Round.RepetitionSource
