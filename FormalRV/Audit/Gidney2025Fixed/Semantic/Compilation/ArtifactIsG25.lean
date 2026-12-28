import FormalRV.Audit.Gidney2025.Semantic.Compilation.StochasticSuccess

/-!
# `Gidney2025Fixed.qppm` is `Gidney2025.qppm`

`Gidney2025Fixed.prog` is Gidney 2025's program under a declared distance-27 surface code: its
text is the line `code surface d=27` and a `use` of `FormalRV/Audit/Gidney2025/Gidney2025.prog`. Its
logical stage `Gidney2025Fixed.qppm` is `prepare_mapped_qppm --accx-open` output, the Toffoli form
`compileKW false .autoOpen` compiles Gidney2025 with; its text is Gidney2025's `.qppm` after the
same `code` line (byte for byte).

Every reader below parses the files on disk. The `code` line is a header the logical readers do
not keep, so each parse is Gidney2025's own, by `rfl`:
* the source's gadgets and program are Gidney2025's (`source_gadgets_eq`, `source_program_eq`);
* the artifact, its printed `program` row with its definitions, and its `noise` block are
  Gidney2025's (`artifact_eq`, `row_eq`, `row_defs_eq`, `noise_eq`).
So every theorem of `Gidney2025/Semantic/Compilation` about `g25Artifact`, `g25Row` and `g25Noise`
(the artifact is the pass chain's compilation of the source, it meets its printed row, and under
independent stochastic faults its printed `success` and `shots` lines hold) is a theorem about
`Gidney2025Fixed.qppm` (`artifact_is_the_compilation`).

What differs between the two constructions is not in this text: the parameter point (Ekerå–Håstad
`s = 1`: `mx = 2028`, `my = 1005`, `W1 = 506` windows and a residue system of 50,064 primes), the
code distances the `.qec` stage is lowered at, the machine, and with them the time of a run, the
event a run is judged by (single-shot recovery) and the rates of the locations.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025Fixed.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.Gidney2025.Compilation (g25SourceGadgets g25SourceProgram g25Artifact g25Row
  g25Row_defs g25Noise gadgets_are_the_compilation program_is_the_compilation)

prog_env g25fSourceGadgets from "FormalRV/Audit/Gidney2025Fixed/Gidney2025Fixed.prog"
prog_def g25fSourceProgram from "FormalRV/Audit/Gidney2025Fixed/Gidney2025Fixed.prog"
qppm_file_def g25fArtifact from "FormalRV/Audit/Gidney2025Fixed/Gidney2025Fixed.qppm"
qppm_tracenorm_def g25fRow from "FormalRV/Audit/Gidney2025Fixed/Gidney2025Fixed.qppm" for "program"
qppm_noise_def g25fNoise from "FormalRV/Audit/Gidney2025Fixed/Gidney2025Fixed.qppm"

/-- The source's gadgets are Gidney2025's. -/
theorem source_gadgets_eq : g25fSourceGadgets = g25SourceGadgets := rfl

/-- The source's program is Gidney2025's. -/
theorem source_program_eq : g25fSourceProgram = g25SourceProgram := rfl

/-- The parsed artifact is Gidney2025's. -/
theorem artifact_eq : g25fArtifact = g25Artifact := rfl

/-- The artifact's printed `program` row is Gidney2025's. -/
theorem row_eq : g25fRow = g25Row := rfl

/-- The row's definitions are Gidney2025's. -/
theorem row_defs_eq : g25fRow_defs = g25Row_defs := rfl

/-- The artifact's `noise` block is Gidney2025's. -/
theorem noise_eq : g25fNoise = g25Noise := rfl

/-- **`Gidney2025Fixed.qppm` is the pass chain's compilation of `Gidney2025Fixed.prog`**, with
`S-ACCX` and `S-ACCX-OPEN`: every gadget and the program body (Gidney2025's theorems, through the
equalities). -/
theorem artifact_is_the_compilation :
    compileGadgetsW false .autoOpen g25fSourceGadgets = some g25fArtifact.gadgets ∧
      (compileKW false .autoOpen g25fSourceProgram).map printed = some g25fArtifact.prog := by
  rw [source_gadgets_eq, source_program_eq, artifact_eq]
  exact ⟨gadgets_are_the_compilation, program_is_the_compilation⟩

end FormalRV.Audit.Gidney2025Fixed.Compilation

#verify_clean FormalRV.Audit.Gidney2025Fixed.Compilation.artifact_eq
#verify_clean FormalRV.Audit.Gidney2025Fixed.Compilation.row_eq
#verify_clean FormalRV.Audit.Gidney2025Fixed.Compilation.noise_eq
#verify_clean FormalRV.Audit.Gidney2025Fixed.Compilation.artifact_is_the_compilation
