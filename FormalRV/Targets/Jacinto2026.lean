import FormalRV.Audit.Jacinto2026.Semantic.Bindings.Source
import FormalRV.Audit.Jacinto2026.Resource.Logical.PaperModel
import FormalRV.Audit.Jacinto2026.Resource.Logical.ToffoliCount
import FormalRV.Audit.Jacinto2026.Semantic.Composition.Top
import FormalRV.Audit.Jacinto2026.Semantic.Validation.PaperPointRequires
import FormalRV.Audit.Jacinto2026.Semantic.Validation.PaperPointCompl
import FormalRV.Audit.Jacinto2026.Semantic.Composition.AdderLower
import FormalRV.Audit.Semantic.Shared.Arithmetic.MeasuredAdder.Pair
import FormalRV.Audit.Jacinto2026.Semantic.Composition.LookupLower
import FormalRV.Audit.Semantic.Shared.Lookup.FlatQROM
import FormalRV.Audit.Semantic.Shared.Lookup.PhaseLeaf
import FormalRV.Audit.Semantic.Shared.Lookup.UnaryReg
import FormalRV.Audit.Semantic.Shared.Lookup.Unlookup
import FormalRV.Audit.Semantic.Shared.Lookup.LookupAdd
import FormalRV.Audit.Jacinto2026.Semantic.Composition.UnlookupLower
import FormalRV.Audit.Jacinto2026.Semantic.Composition.LookupAddLower
import FormalRV.Audit.Jacinto2026.Semantic.Composition.Window
import FormalRV.Audit.Jacinto2026.Semantic.Composition.PassLower
import FormalRV.Audit.Jacinto2026.Semantic.Composition.Pass
import FormalRV.Audit.Jacinto2026.Semantic.Composition.MulValue
import FormalRV.Audit.Jacinto2026.Semantic.Composition.MulContract
import FormalRV.Audit.Semantic.Shared.Preparation.SemiCoset.Loop
import FormalRV.Audit.Jacinto2026.Semantic.Composition.CosetContract
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.EndToEnd
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.SpecText
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.GadgetRows.Theorem
import FormalRV.Audit.Jacinto2026.Resource.Runtime.HierarchicalRuntime

/-!
# Build target `FormalRV.Targets.Jacinto2026`

The Jacinto, Gouzien and Sangouard 2026 logical program (Gouzien–Sangouard windowed modular
exponentiation at `w_e = w_m = 5`, `c_pad = 28`): the parsed source and its reuse of the measured
Gidney adder and GE2021's `hadamards`, the exact arithmetic of the paper's space formulas and
idle-error term, the Toffoli count of the parsed source (1,591,270,802 at the monolithic point,
`Resource/Logical/ToffoliCount`), and the source row `jacinto2026` (`Semantic/Composition/Top.jc_top_semantic_full`: the
readout recovers the order with probability at least `1 − ehTail − 2^−ehB`), instantiated at the
monolithic point, where the `requires` holds and the bound is at least 0.87
(`Semantic/Validation`). The row runs through the contracts of the coset initialiser and the
windowed multiplication (`Driver/Top.jc_top_semantic`), both proved: the multiplication's
(`Driver/MulContract.jc_mult_contract`: lookup, measured adder and measured unlookup composed on
label pairs, `Shared/Lookup/LookupAdd`) and the coset initialiser's
(`Driver/CosetContract.jc_coset_contracts`: Zalka's semiclassical coset preparation,
`Shared/Preparation/SemiCoset`). The `.prog` → `.qppm` step is certified (`Semantic/Compilation`):
the mapped normaliser's inlining is mirrored and proved sound (`Inlined.inlined_gAt`), the stored
`.qppm` is the verified pass chain's output on the inlined source (`ArtifactIsTheCompilation`), the
inlined source is admitted (`Admission`), and the artifact meets the row
(`EndToEnd.artifact_meets_spec_e2e`) and its own printed row with the located logical error
(`PrintedSpec.artifact_meets_printed_spec`); under independent stochastic faults at the paper's
rates over the recorded listing's locations, a run recovers with probability at least 0.4966
(`StochasticSuccess.success_at_point`). The artifact's spec blocks are the source's, transported by
P8 (`SpecText`), and every gadget row of the artifact meets its printed located row given its source
row (`GadgetRows.Theorem`); every Toffoli takes one regular `|CCZ>` (S-CCX-open).
`Resource/Runtime/HierarchicalRuntime` pins the written runtime assumptions and bounds of the layer
hierarchy (the full program's longest path, 20.208 days against the author algebra's 20.367). This
target does not certify the
paper's distributed execution (Bell pairs, seam surgery, per-link rates), its factories or
physical resources.

Build with `lake build FormalRV.Targets.Jacinto2026`. After external source edits, use the
repository's source-aware build helper to avoid stale parser bindings.
-/
