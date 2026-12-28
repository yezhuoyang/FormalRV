import FormalRV.Examples.CompilerExport.CorpusParametricFixtures
import FormalRV.Compile.Artifact.ArtifactRenderChunks

/-! Printed QEC association for the real corpus loop and gadget fixtures. -/
namespace FormalRV.CompilerExportTests.CorpusParametricSurface

open FormalRV.Compile

set_option maxRecDepth 100000

artifact_checked_text loopText of CorpusLoopMerge.qecText

artifact_render_checked loop_rows :
  (ArtifactSurface.targetLines CorpusLoopMerge.target).map String.toList
    against loopText.rows

theorem surface_loop : ArtifactSurface.checkTarget CorpusLoopMerge.qecText
    CorpusLoopMerge.target = true :=
  loopText.source ▸ ArtifactRenderChunks.target_checked loopText CorpusLoopMerge.target
    loopText.rows loopText.checked loop_rows

artifact_checked_text gadgetText of CorpusGadgetLoop.qecText

artifact_render_checked gadget_rows :
  (ArtifactSurface.targetLines CorpusGadgetLoop.target).map String.toList
    against gadgetText.rows

theorem surface_gadget : ArtifactSurface.checkTarget CorpusGadgetLoop.qecText
    CorpusGadgetLoop.target = true :=
  gadgetText.source ▸ ArtifactRenderChunks.target_checked gadgetText CorpusGadgetLoop.target
    gadgetText.rows gadgetText.checked gadget_rows

#verify_clean surface_loop
#verify_clean surface_gadget

end FormalRV.CompilerExportTests.CorpusParametricSurface
