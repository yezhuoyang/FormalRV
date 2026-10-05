import FormalRV.Compile.System.Physical.SystemFrameNativeWord

/-! A strict local certificate for unconditional native frame words. A checked summary retains
every operation during execution, but compares the final Pauli axes without global phase.
This is a quantum equivalence check, not permission to overlap borrowed wires or drop costs.
Apply it to local gadgets; it does not require a whole paper's matrices or a table of swaps. -/
namespace FormalRV.Compile.SystemFrameWordCertificate

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open FormalRV.Framework.PauliSem SystemInstrument SystemPhysicalArena
set_option autoImplicit false

def signature (space : Space) (env : Environment) (ops : List SysOp) : Option (List Pauli) := do
  let words ← SystemFrameNativeWord.read space env ops
  if words.all (fun word ↦ word.ops.length == space.width) then
    some (words.foldl (fun accumulated next ↦ next.mul accumulated)
      (PauliString.identity space.width)).ops
  else none

/-- Acceptance proves successful execution for every matrix and record state. Conditional
frames, non-frame instructions, malformed operands and wrong widths cannot become identity. -/
theorem sound (space : Space) (env : Environment) (ops : List SysOp) (axes : List Pauli)
    (accepted : signature space env ops = some axes)
    (fallback : Leaf (AddressedPauliMatrix.Density space.width))
    (calls : Calls (AddressedPauliMatrix.Density space.width)) (offset : Nat)
    (state : State (AddressedPauliMatrix.Density space.width)) :
    run (SystemFrameNative.leaf space fallback) calls env offset (Materialize.asProgram ops) state =
      .ok [{state with quantum := DirectFrame.action space.width ⟨.plus, axes⟩ state.quantum}] := by
  unfold signature at accepted
  obtain ⟨words, found, rest⟩ := Option.bind_eq_some_iff.mp accepted
  split at rest
  next widths =>
    have each : ∀ word ∈ words, word.ops.length = space.width := by
      intro word member
      exact beq_iff_eq.mp (List.all_eq_true.mp widths word member)
    have same := Option.some.inj rest
    rw [SystemFrameNativeWord.execute_signed space env ops words found each fallback calls offset]
    have phase := DirectFrame.phase_irrelevant space.width
      (words.foldl (fun accumulated next ↦ next.mul accumulated)
        (PauliString.identity space.width)).phase
      (words.foldl (fun accumulated next ↦ next.mul accumulated)
        (PauliString.identity space.width)).ops state.quantum
    rw [phase, same]
  · contradiction

/-- The successful source read is essential: two rejected signatures never certify equality. -/
theorem equivalent (space : Space) (env : Environment) (source target : List SysOp)
    (axes : List Pauli) (original : signature space env source = some axes)
    (changed : signature space env target = some axes)
    (fallback : Leaf (AddressedPauliMatrix.Density space.width))
    (calls : Calls (AddressedPauliMatrix.Density space.width)) (offset : Nat) :
    run (SystemFrameNative.leaf space fallback) calls env offset (Materialize.asProgram target) =
      run (SystemFrameNative.leaf space fallback) calls env offset
        (Materialize.asProgram source) := by
  funext state
  rw [sound space env target axes changed, sound space env source axes original]

/-- Scheduling retains immutable operation IDs. The additional signature check proves the
chronological executor's quantum result; resource admission remains over that same selected list. -/
theorem scheduled (space : Space) (env : Environment) (raw : List SysOp)
    (schedule : IndexedSchedule.Witness env raw) (axes : List Pauli)
    (original : signature space env raw = some axes)
    (ordered : signature space env (IndexedSchedule.select raw schedule.order) = some axes)
    (fallback : Leaf (AddressedPauliMatrix.Density space.width))
    (calls : Calls (AddressedPauliMatrix.Density space.width)) (offset : Nat) :
    run (SystemFrameNative.leaf space fallback) calls env offset
        (Materialize.asProgram (IndexedSchedule.select raw schedule.order)) =
      run (SystemFrameNative.leaf space fallback) calls env offset (Materialize.asProgram raw) :=
  equivalent space env raw _ axes original ordered fallback calls offset

#verify_clean sound
#verify_clean equivalent
#verify_clean scheduled

end FormalRV.Compile.SystemFrameWordCertificate
