import FormalRV.Descent.Passes.SpecText
import FormalRV.Descent.Passes.NoisyPrinted
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# The spec rows of `GE2021.qppm` are the spec rows of `GE2021.prog`, transported by P8

`ArtifactIsTheCompilation` pins the artifact's gadget and program bodies to the pass chain.  This
module pins its `spec` blocks to the source's (`Descent/Passes/SpecText.lean`).

* `specs_are_the_transport`, `source_specs_used_once`, `spec_units`: kernel theorems on the parsed
  rows of the two files (`spec_transport_def`; trusted: the parsers and the `ToExpr` reflection,
  as for `qppm_tracenorm_def`).
* `#spec_text_transport`: the same relation on the text, clause by clause.  It is an
  elaboration-time check that fails the build on a mismatch; the kernel does not evaluate it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.Compilation.SpecTransport

open FormalRV.QParamPPM FormalRV.Descent.Passes FormalRV.Descent.Passes.SpecText
open FormalRV.Audit.GidneyEkera2021.Compilation

spec_transport_def geSpecs from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  to "FormalRV/Audit/GidneyEkera2021/GE2021.qppm" logical

-- The text check: every artifact spec block is the source's block, clause by clause, up to the
-- `within` suffix, the relaxed outcome bounds and the `resource` line.
#spec_text_transport "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  to "FormalRV/Audit/GidneyEkera2021/GE2021.qppm" logical bare []

/-- ★★★ **The artifact's spec rows are the source's spec rows, transported by P8**: the artifact's
blocks, in order, are exactly what `transportAll` makes of the source rows along `geSpecs_plan`,
the program row with the logical-error term `ltermE`. -/
theorem specs_are_the_transport :
    transportAll (some ltermE) geSpecs_source geSpecs_plan = some geSpecs_artifact := by
  qppm_kernel_rfl

/-- ★★ **Every source spec row is the origin of exactly one artifact row**, and only the last
artifact row is the program's. -/
theorem source_specs_used_once :
    usedOnce geSpecs_plan geSpecs_source.length = true ∧ programLast geSpecs_plan = true := by
  decide

/-- ★★ **The artifact specifies exactly its gadgets, in order, then its program** — the gadgets
`gadgets_are_the_compilation` pins to the source's. -/
theorem spec_units :
    geSpecs_artifact.map (·.1) = geArtifact.gadgets.map (·.name) ++ ["program"] := by
  qppm_kernel_rfl

/-- The units with no source spec; their artifact blocks have no clause. -/
theorem bare_units :
    geSpecs_artifact.filterMap (fun a ↦ match a.2 with | none => some a.1 | some _ => none)
      = [] := by
  qppm_kernel_rfl

/-- Anti-vacuity: the numbers of source rows, of artifact rows, and of rows transported with a
synthesis budget. -/
theorem spec_counts :
    geSpecs_source.length = 46 ∧ geSpecs_artifact.length = 46 ∧
      (geSpecs_plan.filter (·.budget.isSome)).length = 3 := by
  decide

#verify_clean specs_are_the_transport
#verify_clean source_specs_used_once
#verify_clean spec_units
#verify_clean bare_units
#verify_clean spec_counts

end FormalRV.Audit.GidneyEkera2021.Compilation.SpecTransport
