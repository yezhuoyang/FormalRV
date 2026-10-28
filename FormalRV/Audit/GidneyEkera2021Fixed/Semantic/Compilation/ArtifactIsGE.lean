import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.StochasticSuccess

/-!
# `GE2021Fixed.qppm` is `GE2021.qppm`

`GE2021Fixed.prog` is GE2021's program under a declared distance-31 surface code: its text is the
line `code surface d=31` and a `use` of `FormalRV/Audit/GidneyEkera2021/GE2021.prog`. Its logical stage
`GE2021Fixed.qppm` is `prepare_mapped_qppm --accx-open` output, the Toffoli form `progc` compiles GE2021
with (`compileKW false .autoOpen`); its text is GE2021's `.qppm` after the same `code` line.

Every reader below parses the files on disk. The `code` line is a header the logical readers do not
keep, so each parse is GE2021's own, by `rfl`:
* the source's gadgets and program are GE2021's (`source_gadgets_eq`, `source_program_eq`);
* the artifact, its printed `program` row with its definitions, and its `noise` block are GE2021's
  (`artifact_eq`, `row_eq`, `row_defs_eq`, `noise_eq`).
So every theorem of `GidneyEkera2021/Semantic/Compilation` about `geArtifact`, `geRow` and `geNoise`
(the artifact is the pass chain's compilation of the source, it is admitted from its gadget
contracts, it meets its printed row, and under independent stochastic faults its printed `success`
and `shots` lines hold) is a theorem about `GE2021Fixed.qppm` (`artifact_is_the_compilation`).

What differs between the two constructions is below this layer: the code distance the `.qec`
stage is lowered at, the parameter point and the machine (`Resource/Inputs`), and with them the
time of a run and the rates of the locations (`StochasticSuccess`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021Fixed.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.GidneyEkera2021.Compilation (geSourceGadgets geSourceProgram geArtifact geRow
  geRow_defs geNoise gadgets_are_the_compilation program_is_the_compilation)

prog_env fxSourceGadgets from "FormalRV/Audit/GidneyEkera2021Fixed/GE2021Fixed.prog"
prog_def fxSourceProgram from "FormalRV/Audit/GidneyEkera2021Fixed/GE2021Fixed.prog"
qppm_file_def fxArtifact from "FormalRV/Audit/GidneyEkera2021Fixed/GE2021Fixed.qppm"
qppm_tracenorm_def fxRow from "FormalRV/Audit/GidneyEkera2021Fixed/GE2021Fixed.qppm" for "program"
qppm_noise_def fxNoise from "FormalRV/Audit/GidneyEkera2021Fixed/GE2021Fixed.qppm"

/-- The source's gadgets are GE2021's. -/
theorem source_gadgets_eq : fxSourceGadgets = geSourceGadgets := rfl

/-- The source's program is GE2021's. -/
theorem source_program_eq : fxSourceProgram = geSourceProgram := rfl

/-- The parsed artifact is GE2021's. -/
theorem artifact_eq : fxArtifact = geArtifact := rfl

/-- The artifact's printed `program` row is GE2021's. -/
theorem row_eq : fxRow = geRow := rfl

/-- The row's definitions are GE2021's. -/
theorem row_defs_eq : fxRow_defs = geRow_defs := rfl

/-- The artifact's `noise` block is GE2021's. -/
theorem noise_eq : fxNoise = geNoise := rfl

/-- **`GE2021Fixed.qppm` is the pass chain's compilation of `GE2021Fixed.prog`**, with `S-ACCX` and
`S-ACCX-OPEN`: every gadget and the program body (GE2021's theorems, through the equalities). -/
theorem artifact_is_the_compilation :
    compileGadgetsW false .autoOpen fxSourceGadgets = some fxArtifact.gadgets ∧
      (compileKW false .autoOpen fxSourceProgram).map printed = some fxArtifact.prog := by
  rw [source_gadgets_eq, source_program_eq, artifact_eq]
  exact ⟨gadgets_are_the_compilation, program_is_the_compilation⟩

end FormalRV.Audit.GidneyEkera2021Fixed.Compilation

#verify_clean FormalRV.Audit.GidneyEkera2021Fixed.Compilation.artifact_eq
#verify_clean FormalRV.Audit.GidneyEkera2021Fixed.Compilation.row_eq
#verify_clean FormalRV.Audit.GidneyEkera2021Fixed.Compilation.noise_eq
#verify_clean FormalRV.Audit.GidneyEkera2021Fixed.Compilation.artifact_is_the_compilation
