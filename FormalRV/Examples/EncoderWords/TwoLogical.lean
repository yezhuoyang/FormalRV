import FormalRV.Compile.System.Physical.EncoderCodeContract
namespace FormalRV.Examples.EncoderWords.TwoLogical
open FormalRV.Compile FormalRV.QParamQEC.Syntax SignedEncoderTableau
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
def code : CodeBlock := {
  name := "LP2", n := 6, k := 2, d := 2
  stabs := [
    (.uniform .x [0, 1, 2, 3]),
    (.uniform .x [2, 3, 4, 5]),
    (.uniform .z [0, 1, 2, 3]),
    (.uniform .z [2, 3, 4, 5])
  ]
  logX := [
    (.uniform .x [0, 1]),
    (.uniform .x [1, 2, 4])
  ]
  logZ := [
    (.uniform .z [0, 2, 4]),
    (.uniform .z [0, 1])
  ]
}
def word : List (Instruction 4) := [
  ⟨⟨4, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨4, by decide⟩, ⟨0, by decide⟩, by decide, .control .s⟩,
  ⟨⟨4, by decide⟩, ⟨5, by decide⟩, by decide, .cnot⟩,
  ⟨⟨2, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide, .cnot⟩,
  ⟨⟨2, by decide⟩, ⟨4, by decide⟩, by decide, .cnot⟩,
  ⟨⟨2, by decide⟩, ⟨5, by decide⟩, by decide, .cnot⟩,
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, .control .h⟩,
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, .cnot⟩,
  ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, .cnot⟩,
  ⟨⟨0, by decide⟩, ⟨3, by decide⟩, by decide, .cnot⟩
]
theorem accepted : EncoderCodeContract.check code word = true := by decide +kernel
#verify_clean accepted
end FormalRV.Examples.EncoderWords.TwoLogical
