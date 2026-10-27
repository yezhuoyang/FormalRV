import FormalRV.Shor.VerifiedShor.WindowedLoaderBitExtraction.ShiftedLayoutDisjointness
import FormalRV.Shor.VerifiedShor.WindowedLoaderBitExtraction.ParametricSelectedAddFrame
import FormalRV.Shor.VerifiedShor.WindowedLoaderBitExtraction.StateBuilderReconstruction
import FormalRV.Shor.VerifiedShor.WindowedLoaderBitExtraction.PerWindowSelectedAddFrame
import FormalRV.Shor.VerifiedShor.WindowedLoaderBitExtraction.MultiWindowSelectedAdd

/-!
# Multi-window selected add and the shifted-layout frame lemmas

This module imports the parts that lift the window-size-2 selected-add gate to multi-window inputs
and to a layout shifted by `q_start`: `ShiftedLayoutDisjointness` (readbacks and position
disjointness of the shifted layout), `ParametricSelectedAddFrame` (the `q_start`-parametric gates,
their frame lemmas and the Architecture D input), `StateBuilderReconstruction` (data preservation
and the control-false modular add), `PerWindowSelectedAddFrame` (the frame helper) and
`MultiWindowSelectedAdd` (per-window correctness on multi-window inputs). All parts share the
namespace `FormalRV.Shor.VerifiedShor.Windowed`, so importers get every declaration from this one
module.
-/
