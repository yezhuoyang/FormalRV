import FormalRV.Descent.Passes.Printed
import FormalRV.Descent.Passes.CczLeaf.Program
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.Surface.FromQppm
import FormalRV.QParamSpecPPM.Surface.KernelSyntax

/-!
# `Zhou2025.qppm` is the pass chain's compilation of `Zhou2025.prog`

Both sides are parses of the files on disk: `prog_env`/`prog_def` read the source with its `use`d
GE2021 members, `qppm_file_def` reads the artifact the OCaml compiler wrote
(`prepare_mapped_qppm --accx-open`, no mapped call to inline, so `progc`'s compilation).

The compiler on the left is the rule-based pass chain of `FormalRV/Descent/Passes`
(`docs/design/PROG_TO_QPPM_PASSES.md`) with the auto-corrected Toffoli form and its open windows
(`compileKW false .autoOpen`, S-ACCX and S-ACCX-OPEN, the form the production table
`Progc.uses_tof` gives GE2021 and Gidney2025): each Toffoli consumes one `|AutoCCZ>` state, as
Zhou et al. describe (Sec. III.7, `main.tex:162-173`: a Toffoli is a CCZ state whose measurements
decide the fix-ups), also one whose closing quarter a CX on its target cancels
(`docs/design/CCZ_SELECTION_PASS.md` §8.16).  No Toffoli is decomposed into seven `T` gates.
Both equations are checked by the kernel (`qppm_kernel_rfl`), with no `native_decide`.

* Every one of the 41 gadget bodies and the program body is what the verified rules produce from
  the source; the OCaml compiler is not trusted for it.
* No gadget body and no program body prepares an ancilla site twice or writes an outcome record
  twice, in any execution, at any parameter point (`Alloc.fits`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Zhou2025.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

prog_env zhSourceGadgets from "FormalRV/Audit/Zhou2025/Zhou2025.prog"
prog_def zhSourceProgram from "FormalRV/Audit/Zhou2025/Zhou2025.prog"
qppm_file_def zhArtifact from "FormalRV/Audit/Zhou2025/Zhou2025.qppm"

/-- ★★★ **Every gadget of the artifact is the compilation of the source gadget of the same name**
by the rule-based pass chain with the auto-corrected Toffoli form (`compileGadgetsW false .autoOpen`),
in the same order, with the same formals. -/
theorem gadgets_are_the_compilation :
    compileGadgetsW false .autoOpen zhSourceGadgets = some zhArtifact.gadgets := by
  qppm_kernel_rfl

/-- ★★★ **The artifact's program body is the compilation of the source program.** -/
theorem program_is_the_compilation :
    (compileKW false .autoOpen zhSourceProgram).map printed = some zhArtifact.prog := by
  qppm_kernel_rfl

/-- ★★ **No gadget body of `Zhou2025.qppm` reuses a resource.** -/
theorem gadgets_no_reuse (t : PPMGadget) (ht : t ∈ zhArtifact.gadgets)
    (ρ : Res) (aenv : ArrEnv) (env : VarEnv) : (claims ρ aenv t.body env).Nodup :=
  compileGadgetsW_no_reuse gadgets_are_the_compilation t ht ρ aenv env

/-- ★★ **Nor does its program body.** -/
theorem program_no_reuse (ρ : Res) (aenv : ArrEnv) (env : VarEnv) :
    (claims ρ aenv zhArtifact.prog env).Nodup :=
  printedW_no_reuse program_is_the_compilation ρ aenv env

/-- Anti-vacuity: the artifact has all 41 gadgets, the 40 GE2021 members and the driver. -/
theorem artifact_gadget_count : zhArtifact.gadgets.length = 41 := by
  qppm_kernel_rfl

end FormalRV.Audit.Zhou2025.Compilation
