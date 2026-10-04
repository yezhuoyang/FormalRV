import FormalRV.Examples.GE2021PreparationShared.EncoderInput
import FormalRV.Examples.GE2021PreparationShared.PreparationLoopMemory
import FormalRV.QParamSpecSys.CallExecution.OwnedAllocationRule
import FormalRV.QParamSpecSys.Materialize.SourceLoopFamily
import FormalRV.QParamSpecSys.Machine.AncillaPreparation

/-! Prove the compiled preparation loop by a quantified request rule. No finite
table of 92 ledgers is generated: every batch appends its own fresh, ready band. -/
namespace FormalRV.Examples.GE2021PreparationShared.AllocationLoop
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize Lifetimes
open CallMemoryPortTransport PrimitiveCallMemoryPorts CallMemoryRuleAssembly
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

def raw := match EncoderInput.allocation with
  | .forRange _ _ _ _ (.op op) => op
  | _ => {kind := .requestAncilla (.lit 0), qubits := [], startAt := ⟨.lit 0, .ns⟩}
def op (i : Nat) := instantiateOp [("rv_prepare_batch", i)] (i*400) raw
def count (i : Nat) := match (op i).kind with | .requestAncilla n => n | _ => .lit 0
def size (i : Nat) := 8 - (8 - (729 - i*8))
def ports (i : Nat) : List Key := (List.range (min 729 (i*8))).map (fun j ↦ (.anc, j))
def added (i : Nat) : List Key := (List.range (size i)).map (fun j ↦ (.anc, i*8+j))
def operations := (List.range 92).flatMap (fun i ↦ [op i])
def actions (i : Nat) : List CallMemory.Action := [.primitive (op i)]

theorem structure_eq : EncoderInput.allocation =
    .forRange "rv_prepare_batch" (.lit 0) (.lit 92) ⟨.lit 400, .ns⟩ (.op raw) := rfl
theorem count_eval (i : Nat) : (count i).eval EncoderInput.env = size i := rfl
theorem positive (i : Nat) (legal : i < 92) : 0 < size i := by unfold size; omega
theorem start (i : Nat) : (op i).startAt.toNs EncoderInput.env = i*400 := by rfl
theorem duration (i : Nat) : opHoldNsAt Input.timing EncoderInput.env (op i).kind = 400 := rfl

theorem keys (i : Nat) (legal : i < 92) :
    keysOf EncoderInput.env ((count i).eval EncoderInput.env) (op i).qubits = added i := by
  have nonempty := positive i legal
  change (List.range (i*8+size i-1+1-i*8)).map (fun j ↦ (Reg.anc,i*8+j)) ++ [] = _
  have width : i*8+size i-1+1-i*8 = size i := by omega
  rw [width, List.append_nil]
  rfl

theorem sites (i : Nat) (legal : i < 92) :
    validSites EncoderInput.env ((count i).eval EncoderInput.env) (op i).qubits = true := by
  have nonempty := positive i legal
  change (!((List.range (i*8+size i-1+1-i*8)).map (fun j ↦ (Reg.anc,i*8+j))).isEmpty && true) = true
  have width : i*8+size i-1+1-i*8 = size i := by omega
  simp [width, nonempty.ne']

theorem next_ports (i : Nat) (legal : i < 92) : ports i ++ added i = ports (i+1) := by
  have old : min 729 (i*8) = i*8 := by omega
  have next : min 729 ((i+1)*8) = i*8+size i := by unfold size; omega
  simp only [ports, added, old, next, List.range_add, List.map_append, List.map_map, Function.comp_def]

theorem request (i : Nat) (legal : i < 92) :
    Rule Input.timing EncoderInput.env (CallMemory.events EncoderInput.env (actions i))
      (ports i) (ports (i+1)) (i*400) ((i+1)*400) 1358 := by
  have separate : List.Disjoint (ports i) (added i) := by
    intro key old new
    obtain ⟨a, ha, same⟩ := List.mem_map.mp old
    obtain ⟨b, hb, other⟩ := List.mem_map.mp new
    have indices := congrArg Prod.snd (same.trans other.symm)
    have lower := List.mem_range.mp ha
    dsimp at indices
    omega
  have rule := OwnedAllocationRule.request Input.timing EncoderInput.env (op i) (count i)
    (ports i) (added i) (i*400) 1358 (by rfl) (by rfl)
    (by rw [count_eval]; exact positive i legal) (keys i legal)
    (by simp only [added, List.length_map, List.length_range, count_eval]) (sites i legal)
    (List.nodup_range.map (fun a b same ↦ Nat.add_left_cancel (congrArg Prod.snd same)))
    separate (start i) (by rw [duration]; decide)
    (by simp only [ports, added, List.length_map, List.length_range]; unfold size; omega)
  rw [next_ports i legal, duration] at rule
  simpa only [Nat.add_mul, Nat.one_mul] using rule

theorem from_caller : Rule Input.timing EncoderInput.env
    (CallMemory.events EncoderInput.env (CallMemoryIterations.actions actions 92))
    [] PreparationLoopMemory.resident 0 36800 1358 := by
  have result := CallMemoryRuleAssembly.iterations actions ports (fun i ↦ i*400) 1358 92
    (by intro i j order; change i*400 ≤ j*400; omega)
    (by intro i _; simp only [ports, List.length_map, List.length_range]; omega) request
  exact result

theorem source (active : List String) :
    Expands Input.program.gadgets [] [] active 0 EncoderInput.allocation operations := by
  rw [structure_eq]
  apply SourceLoopFamily.source (fun i ↦ [op i]) (by rfl)
  intro i _
  change Expands Input.program.gadgets [] [("rv_prepare_batch", 0+i)] active (0+i*400) (.op raw) [op i]
  simpa only [Nat.zero_add, List.append_nil] using
    (Expands.op (gadgets := Input.program.gadgets) (globals := []) (locals := [("rv_prepare_batch", i)])
      (active := active) (offset := i*400) (op := raw) (by rfl))

theorem bandwidth (i : Nat) : MachineContract.ratePerUs (size i) 400 ≤ 20 := by
  rw [size, DecodeBatching.emitted_size]
  exact AncillaPreparation.request_fits 729 20 400 i (by decide)

#verify_clean keys
#verify_clean sites
#verify_clean next_ports
#verify_clean request
#verify_clean from_caller
#verify_clean source
#verify_clean bandwidth
end FormalRV.Examples.GE2021PreparationShared.AllocationLoop
