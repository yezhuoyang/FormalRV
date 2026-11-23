import FormalRV.Audit.AliceBob.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.QParamSpecPPM.Surface.TraceNormSurface
import FormalRV.QParamSpecPPM.Surface.NoiseSurface

/-!
# The cat-form stages: `AliceBobCat.qppm` and `AliceBobLdpcCat.qppm` are the AND form's compilation

The chips' encoded stages are lowered from a second measurement stage beside `AliceBob.qppm`, the
cat form: `AliceBobCat.prog` is a header (`code RepCat15 d=15`) and one `use` of `AliceBob.prog`,
and `AliceBobCat.qppm` is what `prepare_mapped_qppm --and-open` prints for it (each Toffoli as an
AND into its target through one `|CCZ>` and three `|Y+>`, with the cat form's Clifford rules;
`docs/design/CCZ_SELECTION_PASS.md` §8.17). The LDPC-cat chip's pair, `AliceBobLdpcCat.prog`
(`code RepCat13 d=13`) and `AliceBobLdpcCat.qppm`, is the same text but for the header.

This module reads the four files (`prog_env`, `prog_def`, `qppm_file_def`, `qppm_tracenorm_def`,
`qppm_noise_def`) and shows, by kernel reduction:

* `cat_source_gadgets`, `cat_source_program`: the cat source is the source of `AliceBob.prog`;
* `cat_gadgets_are_the_compilation`, `cat_program_is_the_compilation`: each of the 52 gadget bodies
  and the program body of `AliceBobCat.qppm` is what the verified rules produce from the source
  under the Toffoli form `.andOpen` (`compileGadgetsW false .andOpen`, `compileKW false .andOpen`);
  the OCaml compiler is not trusted for it;
* `cat_gadgets_no_reuse`, `cat_program_no_reuse`: no body of the artifact prepares an ancilla site
  twice or writes an outcome record twice, in any execution, at any parameter point;
* `ldpc_cat_source_gadgets`, `ldpc_cat_source_program`, `ldpc_cat_artifact_gadgets`,
  `ldpc_cat_artifact_program`, `ldpc_cat_row`, `ldpc_cat_row_defs`, `ldpc_cat_noise`: the LDPC-cat
  chip's files hold what the repetition chip's cat files hold, so the two compilation statements
  hold for it (`ldpc_cat_gadgets_are_the_compilation`, `ldpc_cat_program_is_the_compilation`).

These are statements about syntax and resource layout; the channel of the AND form is the chain's
(`CczLeaf/AndEndpoint`, `CczLeaf/AndElim`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.AliceBob.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

prog_env catSourceGadgets from "FormalRV/Audit/AliceBob/AliceBobCat.prog"
prog_def catSourceProgram from "FormalRV/Audit/AliceBob/AliceBobCat.prog"
qppm_file_def catArtifact from "FormalRV/Audit/AliceBob/AliceBobCat.qppm"
qppm_tracenorm_def catRow from "FormalRV/Audit/AliceBob/AliceBobCat.qppm" for "program"
qppm_noise_def catNoise from "FormalRV/Audit/AliceBob/AliceBobCat.qppm"

/-- The gadgets of `AliceBobCat.prog` are those of `AliceBob.prog`. -/
theorem cat_source_gadgets : catSourceGadgets = abSourceGadgets := by
  qppm_kernel_rfl

/-- The main program of `AliceBobCat.prog` is that of `AliceBob.prog`. -/
theorem cat_source_program : catSourceProgram = abSourceProgram := by
  qppm_kernel_rfl

/-- **Every gadget of `AliceBobCat.qppm` is the compilation of the source gadget of the same name**
by the rule-based pass chain under the Toffoli form `.andOpen` (`compileGadgetsW false .andOpen`),
in the same order, with the same formals. -/
theorem cat_gadgets_are_the_compilation :
    compileGadgetsW false .andOpen catSourceGadgets = some catArtifact.gadgets := by
  qppm_kernel_rfl

/-- **The program body of `AliceBobCat.qppm` is the compilation of the source program** under
`.andOpen` (`compileKW false .andOpen`). -/
theorem cat_program_is_the_compilation :
    (compileKW false .andOpen catSourceProgram).map printed = some catArtifact.prog := by
  qppm_kernel_rfl

/-- **No gadget body of `AliceBobCat.qppm` reuses a resource**: in every execution and at every
parameter point, its ancilla sites and its outcome records are pairwise distinct. -/
theorem cat_gadgets_no_reuse (t : PPMGadget) (ht : t ∈ catArtifact.gadgets)
    (ρ : Res) (aenv : ArrEnv) (env : VarEnv) : (claims ρ aenv t.body env).Nodup :=
  compileGadgetsW_no_reuse cat_gadgets_are_the_compilation t ht ρ aenv env

/-- **Nor does its program body.** -/
theorem cat_program_no_reuse (ρ : Res) (aenv : ArrEnv) (env : VarEnv) :
    (claims ρ aenv catArtifact.prog env).Nodup :=
  printedW_no_reuse cat_program_is_the_compilation ρ aenv env

/-- Anti-vacuity: the artifact has all 52 gadgets. -/
theorem cat_artifact_gadget_count : catArtifact.gadgets.length = 52 := by
  qppm_kernel_rfl

/-! ## The LDPC-cat chip's cat stage -/

prog_env ldpcCatSourceGadgets from "FormalRV/Audit/AliceBob/AliceBobLdpcCat.prog"
prog_def ldpcCatSourceProgram from "FormalRV/Audit/AliceBob/AliceBobLdpcCat.prog"
qppm_file_def ldpcCatArtifact from "FormalRV/Audit/AliceBob/AliceBobLdpcCat.qppm"
qppm_tracenorm_def ldpcCatRow from "FormalRV/Audit/AliceBob/AliceBobLdpcCat.qppm" for "program"
qppm_noise_def ldpcCatNoise from "FormalRV/Audit/AliceBob/AliceBobLdpcCat.qppm"

/-- The gadgets of `AliceBobLdpcCat.prog` are those of `AliceBob.prog`. -/
theorem ldpc_cat_source_gadgets : ldpcCatSourceGadgets = abSourceGadgets := by
  qppm_kernel_rfl

/-- The main program of `AliceBobLdpcCat.prog` is that of `AliceBob.prog`. -/
theorem ldpc_cat_source_program : ldpcCatSourceProgram = abSourceProgram := by
  qppm_kernel_rfl

/-- The gadgets of `AliceBobLdpcCat.qppm` are those of `AliceBobCat.qppm`. -/
theorem ldpc_cat_artifact_gadgets : ldpcCatArtifact.gadgets = catArtifact.gadgets := by
  qppm_kernel_rfl

/-- The program body of `AliceBobLdpcCat.qppm` is that of `AliceBobCat.qppm`. -/
theorem ldpc_cat_artifact_program : ldpcCatArtifact.prog = catArtifact.prog := by
  qppm_kernel_rfl

/-- The printed `spec program:` row of `AliceBobLdpcCat.qppm` is that of `AliceBobCat.qppm`. -/
theorem ldpc_cat_row : ldpcCatRow = catRow := by
  qppm_kernel_rfl

/-- The `define` table of `AliceBobLdpcCat.qppm` is that of `AliceBobCat.qppm`. -/
theorem ldpc_cat_row_defs : ldpcCatRow_defs = catRow_defs := by
  qppm_kernel_rfl

/-- The printed noise specification of `AliceBobLdpcCat.qppm` is that of `AliceBobCat.qppm`. -/
theorem ldpc_cat_noise : ldpcCatNoise = catNoise := by
  qppm_kernel_rfl

/-- **Every gadget of `AliceBobLdpcCat.qppm` is the compilation of the source gadget of the same
name** under `.andOpen`. -/
theorem ldpc_cat_gadgets_are_the_compilation :
    compileGadgetsW false .andOpen ldpcCatSourceGadgets = some ldpcCatArtifact.gadgets := by
  rw [ldpc_cat_source_gadgets, ldpc_cat_artifact_gadgets, ← cat_source_gadgets]
  exact cat_gadgets_are_the_compilation

/-- **The program body of `AliceBobLdpcCat.qppm` is the compilation of the source program** under
`.andOpen`. -/
theorem ldpc_cat_program_is_the_compilation :
    (compileKW false .andOpen ldpcCatSourceProgram).map printed = some ldpcCatArtifact.prog := by
  rw [ldpc_cat_source_program, ldpc_cat_artifact_program, ← cat_source_program]
  exact cat_program_is_the_compilation

#verify_clean cat_source_gadgets
#verify_clean cat_source_program
#verify_clean cat_gadgets_are_the_compilation
#verify_clean cat_program_is_the_compilation
#verify_clean cat_gadgets_no_reuse
#verify_clean cat_program_no_reuse
#verify_clean cat_artifact_gadget_count
#verify_clean ldpc_cat_source_gadgets
#verify_clean ldpc_cat_source_program
#verify_clean ldpc_cat_artifact_gadgets
#verify_clean ldpc_cat_artifact_program
#verify_clean ldpc_cat_row
#verify_clean ldpc_cat_row_defs
#verify_clean ldpc_cat_noise
#verify_clean ldpc_cat_gadgets_are_the_compilation
#verify_clean ldpc_cat_program_is_the_compilation

end FormalRV.Audit.AliceBob.Compilation
