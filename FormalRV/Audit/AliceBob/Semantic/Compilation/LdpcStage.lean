import FormalRV.Audit.AliceBob.Semantic.Compilation.PrintedSpec

/-!
# `AliceBobLdpc.qppm` is `AliceBob.qppm`

The program of the LDPC-cat chip, `AliceBobLdpc.prog`, is a header and one `use`: the header names
the code of the chip's repetition layer (`RepCat13`, distance 13, where `AliceBob.prog` names
`RepCat15`), and every gadget and the main program are those of `AliceBob.prog`. Its measurement
stage `AliceBobLdpc.qppm` is the text of `AliceBob.qppm` but for that first line.

This module reads the two files of the LDPC-cat chip and shows that they hold what the files of
the repetition-cat chip hold:

* `ldpc_source_gadgets`, `ldpc_source_program`: the parsed source is the parsed source of
  `AliceBob.prog`;
* `ldpc_artifact_gadgets`, `ldpc_artifact_program`: the parsed artifact has the gadgets and the
  program body of `AliceBob.qppm`;
* `ldpc_row`, `ldpc_row_defs`, `ldpc_noise`: its printed `spec program:` row, the `define` table
  the row is read in and its printed noise specification are those of `AliceBob.qppm`.

So each statement of this folder about `abArtifact`, its row and its noise specification is a
statement about the LDPC-cat chip's stage: `ldpc_gadgets_are_the_compilation` and
`ldpc_program_is_the_compilation` state the first two. A header's code is not read by the
measurement stage: it names the blocks of the encoded stage.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.AliceBob.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

prog_env ldpcSourceGadgets from "FormalRV/Audit/AliceBob/AliceBobLdpc.prog"
prog_def ldpcSourceProgram from "FormalRV/Audit/AliceBob/AliceBobLdpc.prog"
qppm_file_def ldpcArtifact from "FormalRV/Audit/AliceBob/AliceBobLdpc.qppm"
qppm_tracenorm_def ldpcRow from "FormalRV/Audit/AliceBob/AliceBobLdpc.qppm" for "program"
qppm_noise_def ldpcNoise from "FormalRV/Audit/AliceBob/AliceBobLdpc.qppm"

/-- The gadgets of `AliceBobLdpc.prog` are those of `AliceBob.prog`. -/
theorem ldpc_source_gadgets : ldpcSourceGadgets = abSourceGadgets := by
  qppm_kernel_rfl

/-- The main program of `AliceBobLdpc.prog` is that of `AliceBob.prog`. -/
theorem ldpc_source_program : ldpcSourceProgram = abSourceProgram := by
  qppm_kernel_rfl

/-- The gadgets of `AliceBobLdpc.qppm` are those of `AliceBob.qppm`. -/
theorem ldpc_artifact_gadgets : ldpcArtifact.gadgets = abArtifact.gadgets := by
  qppm_kernel_rfl

/-- The program body of `AliceBobLdpc.qppm` is that of `AliceBob.qppm`. -/
theorem ldpc_artifact_program : ldpcArtifact.prog = abArtifact.prog := by
  qppm_kernel_rfl

/-- The printed `spec program:` row of `AliceBobLdpc.qppm` is that of `AliceBob.qppm`. -/
theorem ldpc_row : ldpcRow = abRow := by
  qppm_kernel_rfl

/-- The `define` table of `AliceBobLdpc.qppm` is that of `AliceBob.qppm`. -/
theorem ldpc_row_defs : ldpcRow_defs = abRow_defs := by
  qppm_kernel_rfl

/-- The printed noise specification of `AliceBobLdpc.qppm` is that of `AliceBob.qppm`. -/
theorem ldpc_noise : ldpcNoise = abNoise := by
  qppm_kernel_rfl

/-- **Every gadget of `AliceBobLdpc.qppm` is the compilation of the source gadget of the same
name** by the rule-based pass chain (`compileGadgetsW false .autoOpen`). -/
theorem ldpc_gadgets_are_the_compilation :
    compileGadgetsW false .autoOpen ldpcSourceGadgets = some ldpcArtifact.gadgets := by
  rw [ldpc_source_gadgets, ldpc_artifact_gadgets]
  exact gadgets_are_the_compilation

/-- **The program body of `AliceBobLdpc.qppm` is the compilation of the source program.** -/
theorem ldpc_program_is_the_compilation :
    (compileKW false .autoOpen ldpcSourceProgram).map printed = some ldpcArtifact.prog := by
  rw [ldpc_source_program, ldpc_artifact_program]
  exact program_is_the_compilation

#verify_clean ldpc_source_gadgets
#verify_clean ldpc_source_program
#verify_clean ldpc_artifact_gadgets
#verify_clean ldpc_artifact_program
#verify_clean ldpc_row
#verify_clean ldpc_row_defs
#verify_clean ldpc_noise
#verify_clean ldpc_gadgets_are_the_compilation
#verify_clean ldpc_program_is_the_compilation

end FormalRV.Audit.AliceBob.Compilation
