import FormalRV.Audit.Jacinto2026.Semantic.Compilation.Inlined
import FormalRV.Descent.Passes.Printed
import FormalRV.Descent.Passes.CczLeaf.Program
import FormalRV.QParamSpecPPM.Surface.FromQppm

/-!
# `Jacinto2026.qppm` is the pass chain's compilation of the inlined `Jacinto2026.prog`

The OCaml driver `prepare_mapped_qppm --ccx` writes the artifact: progc's front end with one added
step, the source normalisation of the adder's non-affine placements (`Map_inline`, mirrored and
proved sound in `Inlined`), then the verified pass chain.  Checked by the kernel
(`qppm_kernel_rfl`, no `native_decide`): the artifact's 28 gadget bodies and its program body are
the chain's output on the inlined source with the S-CCX Toffoli form (`compileKW false .plain`,
CainXu2026's form: each Toffoli through one plain `|CCZ>`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

qppm_file_def jcArtifact from "FormalRV/Audit/Jacinto2026/Jacinto2026.qppm"

/-- ★★★ **Every gadget of the artifact is the compilation of the inlined source gadget of the
same name** by the rule-based pass chain with S-CCX (`compileGadgetsW false .plain`). -/
theorem gadgets_are_the_compilation :
    compileGadgetsW false .plain jcInlinedGadgets = some jcArtifact.gadgets := by
  qppm_kernel_rfl

/-- ★★★ **The artifact's program body is the compilation of the inlined program.** -/
theorem program_is_the_compilation :
    (compileKW false .plain jcInlinedProgram).map printed = some jcArtifact.prog := by
  qppm_kernel_rfl

/-- Anti-vacuity: the artifact has all 28 gadgets. -/
theorem artifact_gadget_count : jcArtifact.gadgets.length = 28 := by
  qppm_kernel_rfl

#verify_clean gadgets_are_the_compilation
#verify_clean program_is_the_compilation

end FormalRV.Audit.Jacinto2026.Compilation
