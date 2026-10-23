import FormalRV.Descent.Passes.SpecText
import FormalRV.Audit.Textbook.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# The spec rows of `Textbook.qppm` are the spec rows of `Shor.prog`, transported by P8

`ArtifactIsTheCompilation` pins the artifact's gadget and program bodies to the pass chain behind
control elimination.  This module pins its `spec` blocks to the source's
(`Descent/Passes/SpecText.lean`).

* `specs_are_the_transport`, `source_specs_used_once`, `spec_units`: kernel theorems on the parsed
  rows of the two files (`spec_transport_def`; trusted: the parsers and the `ToExpr` reflection).
* `#spec_text_transport`: the same relation on the text, clause by clause.  It is an
  elaboration-time check that fails the build on a mismatch; the kernel does not evaluate it.

Every row carries its own error bound: a gadget row `g` with formals `xs` states
`within ||Tr_anc(.)||_1 <= E_g + 2 * (L_g)`, `L_g = pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I`, the
program row `E + 2 * (L)` with `L = pL * N_L + pT * N_T + pI * N_I`; the outcome bounds are relaxed
by `E`, then by `L`.  The 21 controlled twins `!ctl!g` that control elimination derives have no
source spec: each is printed `ensures unspecified within E_u + 2 * (L_u)` (`bare_units`), and what
a twin means is proved on the source (`Semantic/Composition/CtrlDescend.lean`), not read from the
artifact.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Vanilla.Compilation.SpecTransport

open FormalRV.QParamPPM FormalRV.Descent.Passes FormalRV.Descent.Passes.SpecText
open FormalRV.Audit.Vanilla.Compilation

spec_transport_def vaSpecs from "FormalRV/Audit/Textbook/Textbook.prog"
  to "FormalRV/Audit/Textbook/Textbook.qppm" logical

-- The text check: every artifact spec block is the source's block, clause by clause, up to the
-- `within` suffix, the relaxed outcome bounds and the `resource` line.
#spec_text_transport "FormalRV/Audit/Textbook/Textbook.prog"
  to "FormalRV/Audit/Textbook/Textbook.qppm" logical bare []

/-- ★★★ **The artifact's spec rows are the source's spec rows, transported by P8**: the artifact's
blocks, in order, are exactly what `transportAll` makes of the source rows along `vaSpecs_plan`,
every gadget row with its own logical-error term at the formals `vaSpecs_formals` reads from the
artifact, and the program row with `programLterm`. -/
theorem specs_are_the_transport :
    transportAll (some programLterm) vaSpecs_formals vaSpecs_source vaSpecs_plan
      = some vaSpecs_artifact := by
  qppm_kernel_rfl

/-- ★★ **Every source spec row is the origin of exactly one artifact row**, and only the last
artifact row is the program's. -/
theorem source_specs_used_once :
    usedOnce vaSpecs_plan vaSpecs_source.length = true ∧ programLast vaSpecs_plan = true := by
  decide

/-- ★★ **The artifact specifies exactly its gadgets, in order, then its program** — the gadgets
`gadgets_are_the_compilation` pins to the control-eliminated unit's. -/
theorem spec_units :
    vaSpecs_artifact.map (·.1) = vaArtifact.gadgets.map (·.name) ++ ["program"] := by
  qppm_kernel_rfl

/-- ★★ **The units with no source spec are exactly the 21 controlled twins** (plan slot `.bare`):
each of their artifact blocks is `ensures unspecified within E_u + 2 * (L_u)`
(`#spec_text_transport` checks the text); and no artifact block is without a clause. -/
theorem bare_units :
    vaSpecs_plan.filterMap (fun s ↦ match s.slot with | .bare u => some u | _ => none)
      =
      ["!ctl!swapAccMult", "!ctl!ctrlCompare", "!ctl!condSub", "!ctl!MAJinv", "!ctl!majChainInv",
       "!ctl!prepConst", "!ctl!compareConst", "!ctl!UMA", "!ctl!umaChainRev", "!ctl!MAJ",
       "!ctl!majChain", "!ctl!adder", "!ctl!prepMasked", "!ctl!condAdd", "!ctl!cAddModN",
       "!ctl!modMulConst", "!ctl!modMulInPlace", "!ctl!qubitSwap", "!ctl!revRegSwap",
       "!ctl!encodeAdapter", "!ctl!modMulMCP"] ∧
    vaSpecs_artifact.filterMap (fun a ↦ match a.2 with | none => some a.1 | some _ => none)
      = [] := by
  refine ⟨?_, ?_⟩ <;> qppm_kernel_rfl

/-- Anti-vacuity: the numbers of source rows, of artifact rows, and of rows transported with a
synthesis budget (the inverse Fourier transform's and the program's). -/
theorem spec_counts :
    vaSpecs_source.length = 26 ∧ vaSpecs_artifact.length = 47 ∧
      (vaSpecs_plan.filter (·.budget.isSome)).length = 2 := by
  decide

#verify_clean specs_are_the_transport
#verify_clean source_specs_used_once
#verify_clean spec_units
#verify_clean bare_units
#verify_clean spec_counts

end FormalRV.Audit.Vanilla.Compilation.SpecTransport
