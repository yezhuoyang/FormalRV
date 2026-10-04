import FormalRV.Descent.Passes.Printed
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.Surface.FromQppm
import FormalRV.QParamSpecPPM.Surface.KernelSyntax

/-!
# `Gidney2025.qppm` is the pass chain's compilation of `Gidney2025.prog`

Both sides are PARSES OF THE FILES ON DISK — `prog_env`/`prog_def` read the source (with its
`use`d shared file), `qppm_file_def` reads the artifact the OCaml compiler wrote.  Neither is a
Lean transcription.

The compiler on the left is the rule-based pass chain of `FormalRV/Descent/Passes`
(`docs/design/PROG_TO_QPPM_PASSES.md`): dictionary → Clifford merge → selection → allocation, with
the loop pitch from the verified interval analysis.  `printed` is the printer's view of a term
(verified normal form of every index, one flat `App` chain).  Both equations are checked by the
kernel (`qppm_kernel_rfl`), with no `native_decide`.

What this buys, and what it does not:
* ★ Every one of the 53 gadget bodies and the program body is exactly what the verified rules
  produce from the source; the OCaml compiler is not trusted for it.
* ★ By the allocation theorem (`Alloc.fits`, through `compileGadgets_no_reuse`), no gadget body
  and no program body of the artifact prepares an ancilla site twice or writes an outcome record
  twice, in any execution, at any parameter point.
* ⚠ It is a statement about SYNTAX and RESOURCE LAYOUT.  The channel semantics of the chain (P3–P5
  soundness composed with the per-template capsules) is the next obligation; the source rows proved
  in this audit transfer to the artifact only through it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

prog_env g25SourceGadgets from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
prog_def g25SourceProgram from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
qppm_file_def g25Artifact from "FormalRV/Audit/Gidney2025/Gidney2025.qppm"

/-- ★★★ **Every gadget of the artifact is the compilation of the source gadget of the same name**,
in the same order, with the same formals. -/
theorem gadgets_are_the_compilation :
    compileGadgets g25SourceGadgets = some g25Artifact.gadgets := by
  qppm_kernel_rfl

/-- ★★★ **The artifact's program body is the compilation of the source program.** -/
theorem program_is_the_compilation :
    (compileK g25SourceProgram).map printed = some g25Artifact.prog := by
  qppm_kernel_rfl

/-- ★★ **No gadget body of `GE2021.qppm` reuses a resource**: in every execution and at every
parameter point, its ancilla sites and its outcome records are pairwise distinct. -/
theorem gadgets_no_reuse (t : PPMGadget) (ht : t ∈ g25Artifact.gadgets)
    (ρ : Res) (aenv : ArrEnv) (env : VarEnv) : (claims ρ aenv t.body env).Nodup :=
  compileGadgets_no_reuse gadgets_are_the_compilation t ht ρ aenv env

/-- ★★ **Nor does its program body.** -/
theorem program_no_reuse (ρ : Res) (aenv : ArrEnv) (env : VarEnv) :
    (claims ρ aenv g25Artifact.prog env).Nodup :=
  printed_no_reuse program_is_the_compilation ρ aenv env

/-- Anti-vacuity: the artifact has all 53 gadgets, so `gadgets_no_reuse` is about real bodies. -/
theorem artifact_gadget_count : g25Artifact.gadgets.length = 53 := by
  qppm_kernel_rfl

end FormalRV.Audit.Gidney2025.Compilation
