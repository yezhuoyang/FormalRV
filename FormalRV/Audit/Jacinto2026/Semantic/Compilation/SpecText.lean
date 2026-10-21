import FormalRV.Descent.Passes.SpecText
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# The spec rows of `Jacinto2026.qppm` are the spec rows of `Jacinto2026.prog`, transported by P8

`ArtifactIsTheCompilation` pins the artifact's gadget and program bodies to the pass chain, on the
inlined source.  This module pins its `spec` blocks to the source's (`Descent/Passes/SpecText.lean`):
map inlining changes no spec block.  The source specifies five units (`hadamards`, `jcAdder`,
`jcMultiplyAdd`, `jcRecycled` and the program); the other 24 gadgets are bare.

* `specs_are_the_transport`, `source_specs_used_once`, `spec_units`: kernel theorems on the parsed
  rows of the two files (`spec_transport_def`; trusted: the parsers and the `ToExpr` reflection,
  as for `qppm_tracenorm_def`).
* `#spec_text_transport`: the same relation on the text, clause by clause.  It is an
  elaboration-time check that fails the build on a mismatch; the kernel does not evaluate it.  On
  the text the 24 unspecified gadgets are `unspecified` rows of the artifact, not units the source
  lacks: the stage's source parses every gadget.

Every row carries its own error bound (P8 v3, 2026-10-03): a gadget row `g` with formals `xs` states
`within ||Tr_anc(.)||_1 <= E_g + 2 * (L_g)`, `L_g = pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I`
(`gadgetLterm`; `2 * (L_g)` when `E_g = 0`), the program row `E + 2 * (L)` with
`L = pL * N_L + pT * N_T + pI * N_I` (`programLterm`); the outcome bounds are relaxed by `E`, then
by `L`.  A unit with no source spec is printed `ensures unspecified within E_u + 2 * (L_u)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation.SpecTransport

open FormalRV.QParamPPM FormalRV.Descent.Passes FormalRV.Descent.Passes.SpecText
open FormalRV.Audit.Jacinto2026.Compilation

spec_transport_def jcSpecs from "FormalRV/Audit/Jacinto2026/Jacinto2026.prog"
  to "FormalRV/Audit/Jacinto2026/Jacinto2026.qppm" logical

-- The text check: every artifact spec block is the source's block, clause by clause, up to the
-- `within` suffix, the relaxed outcome bounds and the `resource` line.
#spec_text_transport "FormalRV/Audit/Jacinto2026/Jacinto2026.prog"
  to "FormalRV/Audit/Jacinto2026/Jacinto2026.qppm" logical bare []

/-- ★★★ **The artifact's spec rows are the source's spec rows, transported by P8**: the artifact's
blocks, in order, are exactly what `transportAll` makes of the source rows along `jcSpecs_plan`,
every gadget row with its own logical-error term at the formals `jcSpecs_formals` reads from the
artifact, and the program row with `programLterm`. -/
theorem specs_are_the_transport :
    transportAll (some programLterm) jcSpecs_formals jcSpecs_source jcSpecs_plan = some jcSpecs_artifact := by
  qppm_kernel_rfl

/-- ★★ **Every source spec row is the origin of exactly one artifact row**, and only the last
artifact row is the program's. -/
theorem source_specs_used_once :
    usedOnce jcSpecs_plan jcSpecs_source.length = true ∧ programLast jcSpecs_plan = true := by
  decide

/-- ★★ **The artifact specifies exactly its gadgets, in order, then its program** — the gadgets
`gadgets_are_the_compilation` pins to the source's. -/
theorem spec_units :
    jcSpecs_artifact.map (·.1) = jcArtifact.gadgets.map (·.name) ++ ["program"] := by
  qppm_kernel_rfl

/-- The units with no source spec (plan slot `.bare`): each artifact block of such a unit is
`ensures unspecified within E_u + 2 * (L_u)` (`#spec_text_transport` checks the text); and no
artifact block is without a clause. -/
theorem bare_units :
    jcSpecs_plan.filterMap (fun s ↦ match s.slot with | .bare u => some u | _ => none)
      = ["gidneyForward", "gidneyForwardProp", "gidneyFirst", "gidneyInterior", "gidneyLast", "finalCxCascade", "gidneyMeasReverse", "gidneyMeasLastRev", "gidneyMeasInteriorRev", "gidneyMeasFirstRev", "jcMultiplication", "jcMultiplyAddFull", "jcLookupAdd", "jcLookup", "jcQROM", "jcCarryTail", "jcUnlookup", "jcMeasureX", "jcUnaryInit", "jcUnaryDeinit", "jcCosetInit", "jcScCtrlAddConst", "jcScUncompute", "jcScComparePhase"] ∧
    jcSpecs_artifact.filterMap (fun a ↦ match a.2 with | none => some a.1 | some _ => none)
      = [] := by
  refine ⟨?_, ?_⟩ <;> qppm_kernel_rfl

/-- Anti-vacuity: the numbers of source rows, of artifact rows, and of rows transported with a
synthesis budget. -/
theorem spec_counts :
    jcSpecs_source.length = 5 ∧ jcSpecs_artifact.length = 29 ∧
      (jcSpecs_plan.filter (·.budget.isSome)).length = 2 := by
  decide

#verify_clean specs_are_the_transport
#verify_clean source_specs_used_once
#verify_clean spec_units
#verify_clean bare_units
#verify_clean spec_counts

end FormalRV.Audit.Jacinto2026.Compilation.SpecTransport
