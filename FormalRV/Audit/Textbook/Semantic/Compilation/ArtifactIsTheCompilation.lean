import FormalRV.Examples.Shor.ArtifactIsTheCompilation

/-!
# `Textbook.qppm` is the compilation of the audit's program

The audit's program `Textbook.prog` is the distance-27 surface code and a `use` of
`Examples/Shor/Shor.prog`; its logical-measurement stage `Textbook.qppm` is the artifact the OCaml
compiler wrote for it.  Both are read here from the files on disk (`prog_env`/`prog_def` read the
source with its `use`d file, `qppm_file_def` the artifact) and pinned to the two objects the
proofs of `Examples/Shor` and of `Semantic/` are about:

* `source_is_shor`: the audit's source has the gadgets and the program of `Shor.prog`;
* `artifact_is_shor`: `Textbook.qppm` has the gadgets and the program body of `Shor.qppm` (the two
  files differ in their header's code line, witness line and fault lines only);
* hence `artifact_is_the_compilation`: `Textbook.qppm` is `(P6 ∘ P5 ∘ P4 ∘ P3) ∘ P2b` of the
  audit's source, the rule-based pass chain behind the control-elimination pass, with every
  equation checked by the kernel (`Examples/Shor/ArtifactIsTheCompilation.lean`).

As there, this is a statement about syntax and resource layout: no gadget body and no program
body prepares an ancilla site twice or writes an outcome record twice, at any parameter point.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b
open FormalRV.Audit.Vanilla.CtrlDescend (shSlots shAnc)
open FormalRV.Examples.Shor.Compilation (sourceGadgets sourceProgram artifact elaborated)

namespace FormalRV.Audit.Vanilla.Compilation

prog_env vaSourceGadgets from "FormalRV/Audit/Textbook/Textbook.prog"
prog_def vaSourceProgram from "FormalRV/Audit/Textbook/Textbook.prog"
qppm_file_def vaArtifact from "FormalRV/Audit/Textbook/Textbook.qppm"

/-- ★ **The audit's source is `Shor.prog`**: the same gadgets and the same program. -/
theorem source_is_shor :
    vaSourceGadgets = sourceGadgets ∧ vaSourceProgram = sourceProgram := by
  constructor <;> qppm_kernel_rfl

/-- ★ **The audit's artifact is `Shor.qppm`**: the same gadgets, in the same order, and the same
program body. -/
theorem artifact_is_shor :
    vaArtifact.gadgets = artifact.gadgets ∧ vaArtifact.prog = artifact.prog := by
  constructor <;> qppm_kernel_rfl

/-- ★★★ **Every gadget of `Textbook.qppm` is the compilation of the gadget of the same name of the
control-eliminated unit**: the 25 source gadgets, then the 21 `!ctl!` twins. -/
theorem gadgets_are_the_compilation :
    compileGadgets elaborated.1 = some vaArtifact.gadgets := by
  rw [artifact_is_shor.1]
  exact FormalRV.Examples.Shor.Compilation.gadgets_are_the_compilation

/-- ★★★ **The program body of `Textbook.qppm` is the compilation of the control-eliminated
program.** -/
theorem program_is_the_compilation :
    (compileK elaborated.2).map printed = some vaArtifact.prog := by
  rw [artifact_is_shor.2]
  exact FormalRV.Examples.Shor.Compilation.program_is_the_compilation

/-- ★★★ **`Textbook.qppm` is `(P6 ∘ P5 ∘ P4 ∘ P3) ∘ P2b` of the audit's source.** -/
theorem artifact_is_the_compilation :
    compileWithCtrl shSlots shAnc (vaSourceGadgets, vaSourceProgram) =
      some (vaArtifact.gadgets, vaArtifact.prog) := by
  rw [source_is_shor.1, source_is_shor.2, artifact_is_shor.1, artifact_is_shor.2]
  exact FormalRV.Examples.Shor.Compilation.artifact_is_the_compilation

/-- ★★ No gadget body of `Textbook.qppm`, twin or not, reuses a resource. -/
theorem gadgets_no_reuse (t : PPMGadget) (ht : t ∈ vaArtifact.gadgets)
    (ρ : Res) (aenv : ArrEnv) (env : VarEnv) : (claims ρ aenv t.body env).Nodup :=
  compileWithCtrl_gadgets_no_reuse artifact_is_the_compilation t ht ρ aenv env

/-- ★★ Nor does its program body. -/
theorem program_no_reuse (ρ : Res) (aenv : ArrEnv) (env : VarEnv) :
    (claims ρ aenv vaArtifact.prog env).Nodup :=
  compileWithCtrl_program_no_reuse artifact_is_the_compilation ρ aenv env

/-- Anti-vacuity: 46 gadgets, of which 21 are twins. -/
theorem artifact_gadget_count :
    vaArtifact.gadgets.length = 46 ∧
      (vaArtifact.gadgets.filter (fun g => isCtl g.name)).length = 21 := by
  constructor <;> qppm_kernel_rfl

#verify_clean source_is_shor
#verify_clean artifact_is_shor
#verify_clean artifact_is_the_compilation

end FormalRV.Audit.Vanilla.Compilation
