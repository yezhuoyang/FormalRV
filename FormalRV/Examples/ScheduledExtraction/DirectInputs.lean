import FormalRV.Compile.Extraction.DirectExtraction
import FormalRV.Examples.ScheduledExtraction.InputPrograms
import FormalRV.Examples.ScheduledExtraction.lp2_one
import FormalRV.Examples.ScheduledExtraction.lp2_two
import FormalRV.Examples.ScheduledExtraction.lp2_slow
import FormalRV.Examples.ScheduledExtraction.steane_one
import FormalRV.Examples.ScheduledExtraction.steane_two
import FormalRV.Examples.ScheduledExtraction.steane_slow

/-! Bind every complete small QEC input to all emitted rounds and the final decoder.
The existing resource/SSA certificates and this source validator concern the same raw traces.
-/
namespace FormalRV.Examples.ScheduledExtraction.DirectInputs
open FormalRV.System.SysProg FormalRV.Compile FormalRV.QParamQEC.Syntax
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace LP2One
open lp2_one
def source : File := InputPrograms.expected lp2.sourceCode 1 4
def parts := (List.range 1).map round
def decoder : SysOp := raw.get ⟨raw.length - 1, by decide +kernel⟩

theorem source_read : ArtifactRead.target QecInputs.lp2One = some source :=
  InputPrograms.lp2_one

theorem checked : DirectExtraction.check source lp2.sourceCode code timing program.env
    parts decoder raw = true := by decide +kernel

theorem complete_input_output : ∃ input,
    ArtifactRead.target QecInputs.lp2One = some input ∧
      DirectExtraction.check input lp2.sourceCode code timing program.env parts decoder raw =
        true := ⟨source, source_read, checked⟩

#verify_clean complete_input_output
end LP2One

namespace LP2Two
open lp2_two
def source : File := InputPrograms.expected lp2.sourceCode 2 4
def parts := (List.range 2).map round
def decoder : SysOp := raw.get ⟨raw.length - 1, by decide +kernel⟩

theorem source_read : ArtifactRead.target QecInputs.lp2Two = some source :=
  InputPrograms.lp2_two

theorem checked : DirectExtraction.check source lp2.sourceCode code timing program.env
    parts decoder raw = true := by decide +kernel

theorem complete_input_output : ∃ input,
    ArtifactRead.target QecInputs.lp2Two = some input ∧
      DirectExtraction.check input lp2.sourceCode code timing program.env parts decoder raw =
        true := ⟨source, source_read, checked⟩

#verify_clean complete_input_output
end LP2Two

namespace LP2Slow
open lp2_slow
def source : File := InputPrograms.expected lp2.sourceCode 1 4
def parts := (List.range 1).map round
def decoder : SysOp := raw.get ⟨raw.length - 1, by decide +kernel⟩

theorem source_read : ArtifactRead.target QecInputs.lp2Slow = some source :=
  InputPrograms.lp2_slow

theorem checked : DirectExtraction.check source lp2.sourceCode code timing program.env
    parts decoder raw = true := by decide +kernel

theorem complete_input_output : ∃ input,
    ArtifactRead.target QecInputs.lp2Slow = some input ∧
      DirectExtraction.check input lp2.sourceCode code timing program.env parts decoder raw =
        true := ⟨source, source_read, checked⟩

#verify_clean complete_input_output
end LP2Slow

namespace SteaneOne
open steane_one
def source : File := InputPrograms.expected steane.sourceCode 1 6
def parts := (List.range 1).map round
def decoder : SysOp := raw.get ⟨raw.length - 1, by decide +kernel⟩

theorem source_read : ArtifactRead.target QecInputs.steaneOne = some source :=
  InputPrograms.steane_one

theorem checked : DirectExtraction.check source steane.sourceCode code timing program.env
    parts decoder raw = true := by decide +kernel

theorem complete_input_output : ∃ input,
    ArtifactRead.target QecInputs.steaneOne = some input ∧
      DirectExtraction.check input steane.sourceCode code timing program.env parts decoder raw =
        true := ⟨source, source_read, checked⟩

#verify_clean complete_input_output
end SteaneOne

namespace SteaneTwo
open steane_two
def source : File := InputPrograms.expected steane.sourceCode 2 6
def parts := (List.range 2).map round
def decoder : SysOp := raw.get ⟨raw.length - 1, by decide +kernel⟩

theorem source_read : ArtifactRead.target QecInputs.steaneTwo = some source :=
  InputPrograms.steane_two

theorem checked : DirectExtraction.check source steane.sourceCode code timing program.env
    parts decoder raw = true := by decide +kernel

theorem complete_input_output : ∃ input,
    ArtifactRead.target QecInputs.steaneTwo = some input ∧
      DirectExtraction.check input steane.sourceCode code timing program.env parts decoder raw =
        true := ⟨source, source_read, checked⟩

#verify_clean complete_input_output
end SteaneTwo

namespace SteaneSlow
open steane_slow
def source : File := InputPrograms.expected steane.sourceCode 1 6
def parts := (List.range 1).map round
def decoder : SysOp := raw.get ⟨raw.length - 1, by decide +kernel⟩

theorem source_read : ArtifactRead.target QecInputs.steaneSlow = some source :=
  InputPrograms.steane_slow

theorem checked : DirectExtraction.check source steane.sourceCode code timing program.env
    parts decoder raw = true := by decide +kernel

theorem complete_input_output : ∃ input,
    ArtifactRead.target QecInputs.steaneSlow = some input ∧
      DirectExtraction.check input steane.sourceCode code timing program.env parts decoder raw =
        true := ⟨source, source_read, checked⟩

#verify_clean complete_input_output
end SteaneSlow

theorem fewer_source_rounds_refused :
    DirectExtraction.check LP2One.source lp2.sourceCode lp2_two.code lp2_two.timing
      lp2_two.program.env LP2Two.parts LP2Two.decoder lp2_two.raw = false := by decide +kernel

theorem wrong_decoder_rounds_refused :
    DirectExtraction.check LP2Two.source lp2.sourceCode lp2_two.code lp2_two.timing
      lp2_two.program.env LP2Two.parts
      {LP2Two.decoder with kind := .decodeSyndrome (.lit 1)}
      (LP2Two.parts.flatten ++ [{LP2Two.decoder with kind := .decodeSyndrome (.lit 1)}]) =
        false := by
  decide +kernel

theorem missing_decoder_records_refused :
    DirectExtraction.check LP2Two.source lp2.sourceCode lp2_two.code lp2_two.timing
      lp2_two.program.env LP2Two.parts {LP2Two.decoder with reads := []}
      (LP2Two.parts.flatten ++ [{LP2Two.decoder with reads := []}]) = false := by
  decide +kernel

theorem extra_source_instruction_refused :
    DirectExtraction.read
      { LP2Two.source with
        body := FormalRV.QParamQEC.Syntax.Prog.seq LP2Two.source.body (.stmt (.frame [])) } =
      none := by decide +kernel

theorem missing_output_round_refused :
    DirectExtraction.check LP2Two.source lp2.sourceCode lp2_two.code lp2_two.timing
      lp2_two.program.env (LP2Two.parts.take 1) LP2Two.decoder lp2_two.raw = false := by
  decide +kernel

#verify_clean fewer_source_rounds_refused
#verify_clean wrong_decoder_rounds_refused
#verify_clean missing_decoder_records_refused
#verify_clean extra_source_instruction_refused
#verify_clean missing_output_round_refused
end FormalRV.Examples.ScheduledExtraction.DirectInputs
