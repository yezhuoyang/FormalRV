import FormalRV.Compile.System.Physical.SystemPhysicalInstrument
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSequence

/-! A strict straight-line word certificate uses the same physical reader as execution.
Every input instruction contributes a gate or a recognized ideal service. Allocations,
measurements and unknown instructions cannot disappear into the word. -/
namespace FormalRV.Compile.SystemPhysicalWord

open Matrix FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemPhysicalInstrument SystemInstrument SystemInstrumentQuantum SystemControlled

theorem action_succeeds {n : Nat} (action : Action n) :
    SystemInstrumentSequence.Succeeds action.step := by
  intro state
  cases action <;> exact ⟨_, rfl⟩

theorem read_succeeds {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n)
    (op : SysOp) (action : Action n) (accepted : SystemPhysicalInstrument.read env block op =
      some action) (offset : Nat) :
    SystemInstrumentSequence.Succeeds (leaf block env offset op) := by
  simpa only [leaf, accepted] using action_succeeds action

def word {n : Nat} : Action n → Option (List (SignedEncoderTableau.Instruction n))
  | .gate instruction => some [instruction]
  | .service => some []
  | _ => none

def read {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n) :
    List SysOp → Option (List (SignedEncoderTableau.Instruction n))
  | [] => some []
  | op :: ops => do
    let action ← SystemPhysicalInstrument.read env block op
    let head ← word action
    let tail ← read env block ops
    return head ++ tail

theorem unitary_follow {d : Type*} [Fintype d] [DecidableEq d]
    (U V : Matrix d d ℂ) (state : State (Matrix d d ℂ)) :
    follow (unitary U state) (unitary V) = unitary (V * U) state := by
  simp [SystemInstrumentQuantum.unitary, follow, collect,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem action_word {n : Nat} (action : Action n) (gs : List (SignedEncoderTableau.Instruction n))
    (accepted : word action = some gs) :
    action.step = unitary (chronologicalProduct (gs.map EncoderExecution.operator)) := by
  cases action <;> simp only [word] at accepted <;> try contradiction
  case gate instruction =>
    cases Option.some.inj accepted
    simp [Action.step, chronologicalProduct]
  case service =>
    cases Option.some.inj accepted
    funext state
    simp [Action.step, chronologicalProduct, pureStep, SystemInstrumentQuantum.unitary]

/-- Whole word execution follows from local decoding, retaining every classical record. -/
theorem execute_word {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n)
    (ops : List SysOp) (gs : List (SignedEncoderTableau.Instruction n))
    (accepted : read env block ops = some gs)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (offset : Nat) (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    run (leaf block) calls env offset (Materialize.asProgram ops) state =
      unitary (chronologicalProduct (gs.map EncoderExecution.operator)) state := by
  induction ops generalizing gs state with
  | nil =>
    cases Option.some.inj accepted
    simp [Materialize.asProgram, run, pureStep, SystemInstrumentQuantum.unitary,
      chronologicalProduct]
  | cons op ops ih =>
    obtain ⟨action, ha, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨head, hh, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨tail, ht, he⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj he
    have next : run (leaf block) calls env offset (Materialize.asProgram ops) =
        unitary (chronologicalProduct (tail.map EncoderExecution.operator)) :=
      funext (ih tail ht)
    simp only [Materialize.asProgram, List.foldr_cons, run, leaf, ha]
    change follow (action.step state)
      (run (leaf block) calls env offset (Materialize.asProgram ops)) = _
    rw [action_word action head hh, next, unitary_follow,
      List.map_append, chronologicalProduct_append]

#verify_clean unitary_follow
#verify_clean action_succeeds
#verify_clean read_succeeds
#verify_clean action_word
#verify_clean execute_word

end FormalRV.Compile.SystemPhysicalWord
