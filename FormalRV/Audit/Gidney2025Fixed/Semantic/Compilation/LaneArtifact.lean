import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneTop
import FormalRV.Audit.Gidney2025.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.Gidney2025.Semantic.Compilation.ArtifactMeansSource

/-!
# `Gidney2025FixedLanes.qppm` is the compilation of `Gidney2025FixedLanes.prog`

The prime-lane program's logical stage is `prepare_mapped_qppm --accx-open` output, the Toffoli form
`compileKW false .autoOpen` compiles Gidney2025 with. Both sides are parses of the files on disk:
the source's gadgets and program are the lane proofs' `lGadgets` and `lProgC`; the artifact is read
by `qppm_file_def`. The kernel checks the pins (`lane_pins`):
* every gadget of the artifact is the pass chain's compilation of the source gadget of the same name,
  and its program body the compilation of the source program;
* the library is well formed with no captured global, and no source body uses a raw shift.

The library outside the gradient preparation requests no synthesis and the program one request per
gradient bit (`lane_requests`), as Gidney2025's.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025Fixed.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.Gidney2025.Compilation (ArtifactPins requests_of_countE)
open FormalRV.Audit.Gidney2025Fixed.Lanes (lGadgets lProgC)

qppm_file_def lArtifact from "FormalRV/Audit/Gidney2025Fixed/Gidney2025FixedLanes.qppm"

/-- ★★★ every gadget of the lane artifact is the compilation of the lane source's gadget -/
theorem lane_gadgets_are_the_compilation :
    compileGadgetsW false .autoOpen lGadgets = some lArtifact.gadgets := by
  qppm_kernel_rfl

/-- ★★★ the lane artifact's program body is the compilation of the lane source program -/
theorem lane_program_is_the_compilation :
    (compileKW false .autoOpen lProgC).map printed = some lArtifact.prog := by
  qppm_kernel_rfl

theorem lane_gadgets_ok : gadgetsOKB lGadgets = true := by
  qppm_kernel_rfl

theorem lane_shift_free :
    rawShiftFree lProgC = true ∧ lGadgets.all (fun d ↦ rawShiftFree d.body) = true := by
  decide +kernel

/-- ★★★ the lane artifact's pins -/
theorem lane_pins : ArtifactPins lGadgets lProgC lArtifact :=
  ⟨lane_gadgets_are_the_compilation, lane_program_is_the_compilation, lane_gadgets_ok,
    lane_shift_free⟩

/-- the lane library outside the phase-gradient preparation -/
def laneQuiet : List String :=
  (lArtifact.gadgets.map (·.name)).filter (fun n ↦ n != "gGradientPrep")

theorem lane_quiet_lib : LibRotFree lArtifact.gadgets laneQuiet = true := by
  qppm_kernel_rfl

theorem lane_program_countE :
    (countOf lArtifact.gadgets laneQuiet 64 lArtifact.prog).map CountE.norm =
      some (.call ["g", "gradBase"] [.var "gradBits", .var "gradBase"]
        (.loop "i" (.lit 0) (.var "g") (.lit 1))) := by
  qppm_kernel_rfl

/-- ★★ the instantiated lane artifact has `gradBits` synthesis requests -/
theorem lane_requests (aenv : ArrEnv) (f : Nat) (env : VarEnv) (u : String → Nat)
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    {Gp : List QParamPPMAST} (hinst : inst lArtifact.gadgets aenv f env lArtifact.prog = some Gp) :
    countAll Gp = u "gradBits" :=
  requests_of_countE _ _ _ lane_quiet_lib lane_program_countE aenv f env u hv hinst

#verify_clean lane_pins
#verify_clean lane_requests

end FormalRV.Audit.Gidney2025Fixed.Compilation
