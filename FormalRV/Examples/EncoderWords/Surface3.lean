import FormalRV.Compile.System.Physical.EncoderCodeContract
namespace FormalRV.Examples.EncoderWords.Surface3
open FormalRV.Compile FormalRV.QParamQEC.Syntax SignedEncoderTableau
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
def code : CodeBlock := {
  name := "Surface", n := 9, k := 1, d := 3
  stabs := [
    (.uniform .x [1, 2]),
    (.uniform .x [0, 1, 3, 4]),
    (.uniform .x [4, 5, 7, 8]),
    (.uniform .x [6, 7]),
    (.uniform .z [0, 3]),
    (.uniform .z [1, 2, 4, 5]),
    (.uniform .z [3, 4, 6, 7]),
    (.uniform .z [5, 8])
  ]
  logX := [
    (.uniform .x [0, 3, 6])
  ]
  logZ := [
    (.uniform .z [0, 1, 2])
  ]
}
def word : List (Instruction 7) := [
  ⟨⟨6, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨6, by decide⟩, ⟨7, by decide⟩, by decide, .cnot⟩,
  ⟨⟨4, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨4, by decide⟩, ⟨5, by decide⟩, by decide, .cnot⟩,
  ⟨⟨4, by decide⟩, ⟨7, by decide⟩, by decide, .cnot⟩,
  ⟨⟨4, by decide⟩, ⟨8, by decide⟩, by decide, .cnot⟩,
  ⟨⟨2, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨2, by decide⟩, ⟨0, by decide⟩, by decide, .control .s⟩,
  ⟨⟨2, by decide⟩, ⟨5, by decide⟩, by decide, .cnot⟩,
  ⟨⟨2, by decide⟩, ⟨8, by decide⟩, by decide, .cnot⟩,
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, .cnot⟩,
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, .control .h⟩,
  ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, .cnot⟩,
  ⟨⟨0, by decide⟩, ⟨3, by decide⟩, by decide, .cnot⟩,
  ⟨⟨0, by decide⟩, ⟨4, by decide⟩, by decide, .cnot⟩
]
theorem accepted : EncoderCodeContract.check code word = true := by decide +kernel
#verify_clean accepted
end FormalRV.Examples.EncoderWords.Surface3
