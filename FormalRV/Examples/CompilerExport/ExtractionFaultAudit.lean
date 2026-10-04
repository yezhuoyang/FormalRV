import FormalRV.Examples.CompilerExport.ExtractionFaultFixture
import FormalRV.Compile.Code.CodeInterpretation
import FormalRV.PPM.Rules.CliffordConj

/-! Resource-relevant fault witness for the actual native Steane extraction order.
This is a Pauli fault-propagation audit, not a noisy-channel or threshold theorem. It shows
why the bare-check ancilla count cannot itself justify a fault-tolerant resource claim.
The reflected circuit combines fresh reset/H into preparation and omits routing's identity
action. The sole in-circuit fault is X on the first check ancilla after its second CNOT.
-/
namespace FormalRV.CompilerExportTests.ExtractionFaultAudit

open FormalRV.Framework.PauliSem FormalRV.Framework.CliffordConj
open FormalRV.QEC.Circuit FormalRV.Compile
open ExtractionFaultFixture (code round)

structure Frame where
  error : PauliString
  readings : List Bool
  deriving DecidableEq

def xError (sites : List Nat) : PauliString :=
  ⟨.plus, (List.range 13).map (fun q ↦ if sites.contains q then .X else .I)⟩

-- Reset and consumed measurement clear the fresh check ancilla's error frame.
-- CNOT propagation reuses the existing Clifford rule; these witnesses are X-only.
def step (state : Frame) : PhysOp → Frame
  | .prep _ q => { state with error.ops := state.error.ops.set q .I }
  | .cx c t => { state with error := cnotConj c t state.error }
  | .meas b q =>
      let observable := match b with | .x => Pauli.X | .z => Pauli.Z
      let flipped := !((state.error.ops.getD q .I).commutes observable)
      ⟨{ state.error with ops := state.error.ops.set q .I }, state.readings ++ [flipped]⟩

def run (ops : PhysCircuit) (state : Frame) : Frame := ops.foldl step state

def syndrome : List Bool := [false, false, false, false, false, true]

theorem native_fault_location : round.take 3 = [.prep .x 7, .cx 7 3, .cx 7 4] ∧
    run (round.take 3) ⟨xError [], []⟩ = ⟨xError [], []⟩ := by decide +kernel

theorem single_ancilla_fault :
    run (round.drop 3) ⟨xError [7], []⟩ = ⟨xError [5, 6], syndrome⟩ := by
  decide +kernel

theorem single_data_fault : run round ⟨xError [0], []⟩ = ⟨xError [0], syndrome⟩ := by
  decide +kernel

theorem hook_steady : run round ⟨xError [5, 6], []⟩ = ⟨xError [5, 6], syndrome⟩ := by
  decide +kernel

def laterReadings : Nat → PauliString → List (List Bool)
  | 0, _ => []
  | n + 1, error =>
      let next := run round ⟨error, []⟩
      next.readings :: laterReadings n next.error

theorem repetition_does_not_distinguish (n : Nat) :
    laterReadings n (xError [5, 6]) = List.replicate n syndrome ∧
      laterReadings n (xError [0]) = List.replicate n syndrome := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      simp only [laterReadings, hook_steady, single_data_fault, List.replicate_succ]
      exact ⟨congrArg (syndrome :: ·) ih.1, congrArg (syndrome :: ·) ih.2⟩

def dataPart (error : PauliString) : PauliString :=
  { error with ops := error.ops.take code.n }

def logicalFlip (error : PauliString) : Bool :=
  !((dataPart error).commutes
    (CodeInterpretation.denseOper code.n (code.logZ.get ⟨0, by decide +kernel⟩)))

theorem same_check_syndrome_different_logical_error :
    code.stabs.map (fun s ↦ !(dataPart (xError [5, 6])).commutes
      (CodeInterpretation.denseOper code.n s)) = syndrome ∧
    code.stabs.map (fun s ↦ !(dataPart (xError [0])).commutes
      (CodeInterpretation.denseOper code.n s)) = syndrome ∧
    logicalFlip (xError [5, 6]) = false ∧ logicalFlip (xError [0]) = true := by
  decide +kernel

-- A syndrome-only Pauli correction has one logical parity on identical input.
-- It cannot cancel both errors, regardless of the number of later ideal rounds.
theorem no_common_logical_correction (n : Nat) (decode : List (List Bool) → Bool) :
    ¬ (decode (syndrome :: laterReadings n (xError [5, 6])) = logicalFlip (xError [5, 6]) ∧
       decode (syndrome :: laterReadings n (xError [0])) = logicalFlip (xError [0])) := by
  rw [(repetition_does_not_distinguish n).1, (repetition_does_not_distinguish n).2]
  have facts := same_check_syndrome_different_logical_error
  rw [facts.2.2.1, facts.2.2.2]
  intro both
  exact Bool.noConfusion (both.1.symm.trans both.2)

#verify_clean native_fault_location
#verify_clean single_ancilla_fault
#verify_clean single_data_fault
#verify_clean hook_steady
#verify_clean repetition_does_not_distinguish
#verify_clean same_check_syndrome_different_logical_error
#verify_clean no_common_logical_correction

end FormalRV.CompilerExportTests.ExtractionFaultAudit
