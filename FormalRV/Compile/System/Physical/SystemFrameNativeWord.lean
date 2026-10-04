import FormalRV.Compile.System.Physical.SystemFrameNative
import FormalRV.Compile.System.Physical.SystemPhysicalWord
import FormalRV.Compile.Code.PauliWordMatrix

/-! An unconditional native frame sequence has a computable signed Pauli product.
Each actual operation must decode; conditional reads and other opcodes are refused, not erased.
The proof reuses the existing chronological matrix product and signed Pauli multiplication. -/
namespace FormalRV.Compile.SystemFrameNativeWord

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open FormalRV.Framework.PauliSem SystemInstrument SystemPhysicalArena SignedPauliMatrix
open SystemControlled
set_option autoImplicit false

def atom (space : Space) (env : Environment) (op : SysOp) : Option PauliString :=
  if op.kind == .pauliFrameUpdate && op.reads.isEmpty then SystemFrameNative.read space env op
  else none

def read (space : Space) (env : Environment) (ops : List SysOp) : Option (List PauliString) :=
  ops.mapM (atom space env)

theorem atom_step (space : Space) (env : Environment) (op : SysOp) (word : PauliString)
    (accepted : atom space env op = some word)
    (fallback : Leaf (AddressedPauliMatrix.Density space.width)) (offset : Nat) :
    SystemFrameNative.leaf space fallback env offset op =
      SystemInstrumentQuantum.unitary (signedMatrix space.width word) := by
  unfold atom at accepted
  split at accepted
  next valid =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at valid
    simp only [SystemFrameNative.leaf, if_pos valid.1, accepted]
    funext state
    simp only [SystemFrameExecution.step, valid.2, selected, List.all_nil, if_true]
  · contradiction

theorem execute_word (space : Space) (env : Environment) (ops : List SysOp)
    (words : List PauliString) (accepted : read space env ops = some words)
    (fallback : Leaf (AddressedPauliMatrix.Density space.width))
    (calls : Calls (AddressedPauliMatrix.Density space.width)) (offset : Nat)
    (state : State (AddressedPauliMatrix.Density space.width)) :
    run (SystemFrameNative.leaf space fallback) calls env offset (Materialize.asProgram ops) state =
      SystemInstrumentQuantum.unitary
        (chronologicalProduct (words.map (signedMatrix space.width))) state := by
  induction ops generalizing words state with
  | nil =>
    cases Option.some.inj accepted
    simp [Materialize.asProgram, run, pureStep, SystemInstrumentQuantum.unitary,
      chronologicalProduct]
  | cons op ops ih =>
    simp only [read, List.mapM_cons] at accepted
    obtain ⟨head, first, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨tail, last, same⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj same
    have next := funext (ih tail last)
    simp only [Materialize.asProgram, List.foldr_cons, run]
    rw [atom_step space env op head first fallback offset]
    change follow (SystemInstrumentQuantum.unitary (signedMatrix space.width head) state)
      (run (SystemFrameNative.leaf space fallback) calls env offset
        (Materialize.asProgram ops)) = _
    rw [next, SystemPhysicalWord.unitary_follow]
    have joined := chronologicalProduct_append [signedMatrix space.width head]
      (tail.map (signedMatrix space.width))
    simp only [List.singleton_append] at joined
    simp only [List.map_cons, joined]
    simp [chronologicalProduct]

theorem execute_signed (space : Space) (env : Environment) (ops : List SysOp)
    (words : List PauliString) (accepted : read space env ops = some words)
    (widths : ∀ word ∈ words, word.ops.length = space.width)
    (fallback : Leaf (AddressedPauliMatrix.Density space.width))
    (calls : Calls (AddressedPauliMatrix.Density space.width)) (offset : Nat)
    (state : State (AddressedPauliMatrix.Density space.width)) :
    run (SystemFrameNative.leaf space fallback) calls env offset (Materialize.asProgram ops) state =
      .ok [{state with quantum := (DirectFrame.action space.width
        (words.foldl (fun accumulated next ↦ next.mul accumulated)
          (PauliString.identity space.width)) state.quantum)}] := by
  rw [execute_word space env ops words accepted fallback calls offset state]
  have product := PauliWordMatrix.signedMatrix_chronological_word space.width words widths
  change signedMatrix space.width _ = chronologicalProduct (words.map (signedMatrix space.width))
    at product
  rw [← product]
  rfl

#verify_clean atom_step
#verify_clean execute_word
#verify_clean execute_signed

end FormalRV.Compile.SystemFrameNativeWord
