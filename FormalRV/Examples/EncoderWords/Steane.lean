import FormalRV.Compile.System.Physical.EncoderCodeContract
namespace FormalRV.Examples.EncoderWords.Steane
open FormalRV.Compile FormalRV.QParamQEC.Syntax SignedEncoderTableau
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
def code : CodeBlock := {
  name := "Steane", n := 7, k := 1, d := 3
  stabs := [
    (.uniform .x [3, 4, 5, 6]),
    (.uniform .x [1, 2, 5, 6]),
    (.uniform .x [0, 2, 4, 6]),
    (.uniform .z [3, 4, 5, 6]),
    (.uniform .z [1, 2, 5, 6]),
    (.uniform .z [0, 2, 4, 6])
  ]
  logX := [
    (.uniform .x [0, 1, 2])
  ]
  logZ := [
    (.uniform .z [0, 1, 2])
  ]
}
def word : List (Instruction 5) := [
  ⟨⟨3, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨3, by decide⟩, ⟨4, by decide⟩, by decide, .cnot⟩,
  ⟨⟨3, by decide⟩, ⟨5, by decide⟩, by decide, .cnot⟩,
  ⟨⟨3, by decide⟩, ⟨6, by decide⟩, by decide, .cnot⟩,
  ⟨⟨2, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨2, by decide⟩, ⟨0, by decide⟩, by decide, .control .s⟩,
  ⟨⟨2, by decide⟩, ⟨4, by decide⟩, by decide, .cnot⟩,
  ⟨⟨2, by decide⟩, ⟨5, by decide⟩, by decide, .cnot⟩,
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, .cnot⟩,
  ⟨⟨1, by decide⟩, ⟨5, by decide⟩, by decide, .cnot⟩,
  ⟨⟨1, by decide⟩, ⟨6, by decide⟩, by decide, .cnot⟩,
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, .control .h⟩,
  ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, .cnot⟩,
  ⟨⟨0, by decide⟩, ⟨4, by decide⟩, by decide, .cnot⟩,
  ⟨⟨0, by decide⟩, ⟨6, by decide⟩, by decide, .cnot⟩
]
theorem accepted : EncoderCodeContract.check code word = true := by decide +kernel
#verify_clean accepted
end FormalRV.Examples.EncoderWords.Steane
