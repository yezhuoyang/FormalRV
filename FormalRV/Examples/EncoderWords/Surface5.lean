import FormalRV.Compile.System.Physical.EncoderCodeContract
namespace FormalRV.Examples.EncoderWords.Surface5
open FormalRV.Compile FormalRV.QParamQEC.Syntax SignedEncoderTableau
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
def code : CodeBlock := {
  name := "Surface", n := 25, k := 1, d := 5
  stabs := [
    (.uniform .x [1, 2]),
    (.uniform .x [3, 4]),
    (.uniform .x [0, 1, 5, 6]),
    (.uniform .x [2, 3, 7, 8]),
    (.uniform .x [6, 7, 11, 12]),
    (.uniform .x [8, 9, 13, 14]),
    (.uniform .x [10, 11, 15, 16]),
    (.uniform .x [12, 13, 17, 18]),
    (.uniform .x [16, 17, 21, 22]),
    (.uniform .x [18, 19, 23, 24]),
    (.uniform .x [20, 21]),
    (.uniform .x [22, 23]),
    (.uniform .z [0, 5]),
    (.uniform .z [1, 2, 6, 7]),
    (.uniform .z [3, 4, 8, 9]),
    (.uniform .z [5, 6, 10, 11]),
    (.uniform .z [7, 8, 12, 13]),
    (.uniform .z [9, 14]),
    (.uniform .z [10, 15]),
    (.uniform .z [11, 12, 16, 17]),
    (.uniform .z [13, 14, 18, 19]),
    (.uniform .z [15, 16, 20, 21]),
    (.uniform .z [17, 18, 22, 23]),
    (.uniform .z [19, 24])
  ]
  logX := [
    (.uniform .x [0, 5, 10, 15, 20])
  ]
  logZ := [
    (.uniform .z [0, 1, 2, 3, 4])
  ]
}
def word : List (Instruction 23) := [
  ⟨⟨22, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨22, by decide⟩, ⟨23, by decide⟩, by decide, .cnot⟩,
  ⟨⟨20, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨20, by decide⟩, ⟨21, by decide⟩, by decide, .cnot⟩,
  ⟨⟨18, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨18, by decide⟩, ⟨19, by decide⟩, by decide, .cnot⟩,
  ⟨⟨18, by decide⟩, ⟨23, by decide⟩, by decide, .cnot⟩,
  ⟨⟨18, by decide⟩, ⟨24, by decide⟩, by decide, .cnot⟩,
  ⟨⟨16, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨16, by decide⟩, ⟨17, by decide⟩, by decide, .cnot⟩,
  ⟨⟨16, by decide⟩, ⟨21, by decide⟩, by decide, .cnot⟩,
  ⟨⟨16, by decide⟩, ⟨22, by decide⟩, by decide, .cnot⟩,
  ⟨⟨12, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨12, by decide⟩, ⟨13, by decide⟩, by decide, .cnot⟩,
  ⟨⟨12, by decide⟩, ⟨17, by decide⟩, by decide, .cnot⟩,
  ⟨⟨12, by decide⟩, ⟨18, by decide⟩, by decide, .cnot⟩,
  ⟨⟨10, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨10, by decide⟩, ⟨11, by decide⟩, by decide, .cnot⟩,
  ⟨⟨10, by decide⟩, ⟨15, by decide⟩, by decide, .cnot⟩,
  ⟨⟨10, by decide⟩, ⟨16, by decide⟩, by decide, .cnot⟩,
  ⟨⟨8, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨8, by decide⟩, ⟨9, by decide⟩, by decide, .cnot⟩,
  ⟨⟨8, by decide⟩, ⟨13, by decide⟩, by decide, .cnot⟩,
  ⟨⟨8, by decide⟩, ⟨14, by decide⟩, by decide, .cnot⟩,
  ⟨⟨6, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨6, by decide⟩, ⟨7, by decide⟩, by decide, .cnot⟩,
  ⟨⟨6, by decide⟩, ⟨11, by decide⟩, by decide, .cnot⟩,
  ⟨⟨6, by decide⟩, ⟨12, by decide⟩, by decide, .cnot⟩,
  ⟨⟨4, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨4, by decide⟩, ⟨0, by decide⟩, by decide, .control .s⟩,
  ⟨⟨4, by decide⟩, ⟨9, by decide⟩, by decide, .cnot⟩,
  ⟨⟨4, by decide⟩, ⟨14, by decide⟩, by decide, .cnot⟩,
  ⟨⟨4, by decide⟩, ⟨19, by decide⟩, by decide, .cnot⟩,
  ⟨⟨4, by decide⟩, ⟨24, by decide⟩, by decide, .cnot⟩,
  ⟨⟨3, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨3, by decide⟩, ⟨4, by decide⟩, by decide, .cnot⟩,
  ⟨⟨2, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨2, by decide⟩, ⟨4, by decide⟩, by decide, .cnot⟩,
  ⟨⟨2, by decide⟩, ⟨7, by decide⟩, by decide, .cnot⟩,
  ⟨⟨2, by decide⟩, ⟨8, by decide⟩, by decide, .cnot⟩,
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by decide, .control .h⟩,
  ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, .cnot⟩,
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, .control .h⟩,
  ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, .cnot⟩,
  ⟨⟨0, by decide⟩, ⟨5, by decide⟩, by decide, .cnot⟩,
  ⟨⟨0, by decide⟩, ⟨6, by decide⟩, by decide, .cnot⟩
]
theorem accepted : EncoderCodeContract.check code word = true := by decide +kernel
#verify_clean accepted
end FormalRV.Examples.EncoderWords.Surface5
