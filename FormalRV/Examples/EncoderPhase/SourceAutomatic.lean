import FormalRV.Examples.EncoderPhase.AutomaticControls
import FormalRV.Compile.System.Physical.PreparationSourceRegion

namespace FormalRV.Examples.EncoderPhase.SourceAutomatic

open FormalRV.Compile FormalRV.QParamQEC.Syntax

def receipt := (PreparationSourceRegion.read source code Baseline.timing Automatic.env
  Baseline.ops).get (by decide +kernel)

theorem source_read : PreparationSourceRegion.read source code Baseline.timing Automatic.env
    Baseline.ops = some receipt := (Option.some_get _).symm

theorem bound :
    ∃ band, source.codes = [code] ∧
      source.body.spine = [.stmt (.alloc .logical band), .stmt (.prepState .yPlus band)] ∧
      band.hi.eval Automatic.env = band.lo.eval Automatic.env + 1 ∧
      PreparationRegion.read code code.d true Baseline.timing Automatic.env receipt.1
        Baseline.ops = some receipt.2 :=
  PreparationSourceRegion.read_sound _ _ _ _ _ _ _ source_read

theorem complete : receipt.2.events.map Prod.snd = Baseline.ops := by
  obtain ⟨band, _, _, _, h⟩ := bound
  exact PreparationRegion.read_complete _ _ _ _ _ _ _ _ h

theorem no_manual_rounds_or_addresses :
    (PreparationSourceRegion.read source code Baseline.timing Automatic.env Baseline.ops).isSome ∧
    (PreparationSourceRegion.read source code SlowRoute.timing Automatic.env SlowRoute.ops).isSome ∧
    (PreparationSourceRegion.read source code SlowDecode.timing Automatic.env
      SlowDecode.ops).isSome ∧
    (PreparationSourceRegion.read source code SlowPrepare.timing Automatic.env
      SlowPrepare.ops).isSome := by decide +kernel

def differentBand : File := { source with
  body := .seq (.stmt (.alloc .logical ⟨.lit 0, .lit 1⟩))
    (.stmt (.prepState .yPlus ⟨.lit 1, .lit 2⟩)) }

def twoBlocks : File := { source with
  body := .seq (.stmt (.alloc .logical ⟨.lit 0, .lit 2⟩))
    (.stmt (.prepState .yPlus ⟨.lit 0, .lit 2⟩)) }

def extraSource : File := { source with
  body := .seq source.body (.stmt (.prepState .yPlus ⟨.lit 0, .lit 1⟩)) }

def twice : CodeBlock := {code with d := 2}

theorem source_mutations_rejected :
    (PreparationSourceRegion.read differentBand code Baseline.timing Automatic.env
      Baseline.ops).isNone ∧
    (PreparationSourceRegion.read twoBlocks code Baseline.timing Automatic.env
      Baseline.ops).isNone ∧
    (PreparationSourceRegion.read extraSource code Baseline.timing Automatic.env
      Baseline.ops).isNone ∧
    (PreparationSourceRegion.read {source with codes := []} code Baseline.timing Automatic.env
      Baseline.ops).isNone ∧
    (PreparationSourceRegion.read {source with codes := [twice]} twice Baseline.timing Automatic.env
      Baseline.ops).isNone := by decide +kernel

#verify_clean source_read
#verify_clean bound
#verify_clean complete
#verify_clean no_manual_rounds_or_addresses
#verify_clean source_mutations_rejected

end FormalRV.Examples.EncoderPhase.SourceAutomatic
