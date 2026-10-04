import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactSurface
import FormalRV.Compile.System.Physical.QecFrameControl
import FormalRV.QParamSys.FromSys

/-! Exact text association for the QEC input and direct-compiler outputs. The source syntax
below is checked against every significant line of the authored input, including its complete
program and declared code. No source or target instruction is omitted by that association. -/
namespace FormalRV.Examples.CompiledTextGuards
open FormalRV.Compile FormalRV.QParamQEC.Syntax
open FormalRV.QParamSpecSys FormalRV.System.SysProg

def code : CodeBlock := ⟨"Surface", 1, 1, 1, [],
  [⟨false, [(0, .x)]⟩], [⟨false, [(0, .z)]⟩], []⟩

def factor (kind : FormalRV.PPM.Prog.PKind) : LFactor :=
  ⟨"LogicData", .lit 0, .lit 0, kind, 0⟩
def sel (lo hi : Nat) : CSel := .bits .cRec ⟨.lit lo, .lit hi⟩ 0
def sourceSuffix : Prog := .seq
  (.guard [sel 0 2, sel 1 2] (.stmt (.frame [factor .x])))
  (.forRange "i" (.lit 0) (.var "n")
    (.guard [sel 0 1] (.stmt (.condFrame [sel 1 2] [factor .z]))))
def source : File where
  params := ["n"]
  witness := [("n", 2)]
  codes := [code]
  mergedDecls := []
  gadgets := []
  progFormals := [.fam "Surface" (.lit 1) "LogicData"]
  progQ := some (.lit 1)
  progC := some (.lit 2)
  progAnc := some (.lit 0)
  body := .seq (.stmt (.measLogical (factor .z) ⟨.lit 0, .lit 1⟩))
    (.seq (.stmt (.measLogical (factor .z) ⟨.lit 1, .lit 2⟩))
      (.seq (.stmt (.decode (.lit 1) (some (.cRec, ⟨.lit 0, .lit 2⟩)))) sourceSuffix))
  ftotals := ⟨.lit 1, .lit 2, .lit 0⟩

artifact_text_def sourceText from "FormalRV/Examples/CompiledTextGuards/tiny.qec"
sys_def fast from "FormalRV/Examples/CompiledTextGuards/fast.sysprog"
sys_def slow from "FormalRV/Examples/CompiledTextGuards/slow.sysprog"

theorem source_surface : ArtifactSurface.significantLines sourceText =
    (ArtifactSurface.targetLines source).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound sourceText source (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta sourceText
    rw [String.toList_ofList]
    decide +kernel)

def suffix : SysProg → SysProg
  | .seq _ (.seq _ (.seq _ rest)) => rest
  | _ => .skip

def env (n : Nat) : SystemInstrument.Environment := fun name ↦ if name = "n" then n else 0

#verify_clean source_surface
end FormalRV.Examples.CompiledTextGuards
