import FormalRV.Descent.Passes.Printed
import FormalRV.Descent.Passes.CczLeaf.Program
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.Surface.FromQppm
import FormalRV.QParamSpecPPM.Surface.KernelSyntax

/-!
# `AliceBob.qppm` is the pass chain's compilation of `AliceBob.prog`

This module follows Gidney2025's `Compilation/ArtifactIsTheCompilation`. Both sides are parses of
the files on disk: `prog_env` and `prog_def` read the source with the members of `Gidney2025.prog`
it takes by `use`, and `qppm_file_def` reads the artifact the OCaml compiler writes
(`--accx-open`). Neither is a Lean transcription.

The compiler on the left is the rule-based pass chain of `FormalRV/Descent/Passes`
(`docs/design/PROG_TO_QPPM_PASSES.md`): dictionary, Clifford merge, selection and allocation, with
the loop pitch from the verified interval analysis and selection with the window rules `S-ACCX`
and `S-ACCX-OPEN` (`compileKW false .autoOpen`, `docs/design/CCZ_SELECTION_PASS.md` §8 and §8.16),
the Toffoli form of `Gidney2025.qppm`: every Toffoli window is one teleportation through an
`|AutoCCZ>` state. `printed` is the printer's view of a term. Both equations are checked by the
kernel (`qppm_kernel_rfl`).

* `gadgets_are_the_compilation`, `program_is_the_compilation`: each of the 52 gadget bodies and the
  program body of the artifact is what the verified rules produce from the source; the OCaml
  compiler is not trusted for it.
* `gadgets_no_reuse`, `program_no_reuse`: by the allocation theorem (`Alloc.fits`, through
  `compileGadgetsW_no_reuse`), no gadget body and no program body of the artifact prepares an
  ancilla site twice or writes an outcome record twice, in any execution, at any parameter point.
* `artifact_gadget_count`: the artifact has 52 gadgets, the 47 of `Gidney2025.prog` this program
  uses and the five written for it.

These are statements about syntax and resource layout. `ArtifactMeansSource` shows that the source
parsed here is the gadget table and the program of the source rows (`gadgets_are_the_rows`,
`program_is_the_row`), and `ArtifactMeetsSpec` composes the channel semantics of the chain with
these equations.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.AliceBob.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

prog_env abSourceGadgets from "FormalRV/Audit/AliceBob/AliceBob.prog"
prog_def abSourceProgram from "FormalRV/Audit/AliceBob/AliceBob.prog"
qppm_file_def abArtifact from "FormalRV/Audit/AliceBob/AliceBob.qppm"

/-- **Every gadget of the artifact is the compilation of the source gadget of the same name**
by the rule-based pass chain with `S-ACCX` and `S-ACCX-OPEN` (`compileGadgetsW false .autoOpen`),
in the same order, with the same formals. -/
theorem gadgets_are_the_compilation :
    compileGadgetsW false .autoOpen abSourceGadgets = some abArtifact.gadgets := by
  qppm_kernel_rfl

/-- **The artifact's program body is the compilation of the source program** by the
rule-based pass chain with `S-ACCX` and `S-ACCX-OPEN` (`compileKW false .autoOpen`). -/
theorem program_is_the_compilation :
    (compileKW false .autoOpen abSourceProgram).map printed = some abArtifact.prog := by
  qppm_kernel_rfl

/-- **No gadget body of `AliceBob.qppm` reuses a resource**: in every execution and at every
parameter point, its ancilla sites and its outcome records are pairwise distinct. -/
theorem gadgets_no_reuse (t : PPMGadget) (ht : t ∈ abArtifact.gadgets)
    (ρ : Res) (aenv : ArrEnv) (env : VarEnv) : (claims ρ aenv t.body env).Nodup :=
  compileGadgetsW_no_reuse gadgets_are_the_compilation t ht ρ aenv env

/-- **Nor does its program body.** -/
theorem program_no_reuse (ρ : Res) (aenv : ArrEnv) (env : VarEnv) :
    (claims ρ aenv abArtifact.prog env).Nodup :=
  printedW_no_reuse program_is_the_compilation ρ aenv env

/-- Anti-vacuity: the artifact has all 52 gadgets, so `gadgets_no_reuse` is about real bodies. -/
theorem artifact_gadget_count : abArtifact.gadgets.length = 52 := by
  qppm_kernel_rfl

#verify_clean gadgets_are_the_compilation
#verify_clean program_is_the_compilation
#verify_clean gadgets_no_reuse
#verify_clean program_no_reuse
#verify_clean artifact_gadget_count

end FormalRV.Audit.AliceBob.Compilation
