# Jacinto, Gouzien and Sangouard 2026: logical resource proofs

[Back to resource findings](../README.md)

| Module | Statement |
|---|---|
| [PaperModel.lean](PaperModel.lean) | Exact arithmetic on the paper's stated formulas. Space: the compact-layout processor size of App. H reproduces the three published sizes 89,781, 91,917 and 91,389 (`published_processor_sizes`), the corrected optimum's 91,501 at `d = 37` (`corrected_processor_size`), and the 34,018,414 total of `tab:resource` (`published_total_pbell_low`, with the code-only factory extension); `4n + 3c_pad + w_e − 1 = 8283` logical qubits in 377 processors of 22 (`published_logical_and_processors`). Idle error: the per-qubit, per-round term of Eq. (1) is below 2⁻⁵⁴ at `d = 35` (`idle_d35_below_half_ulp`) and above it at `d = 33`, and the all-qubit term `1 − (1 − x)^8283` at `d = 35` lies between 1.7 × 10⁻¹³ and 1.75 × 10⁻¹³ (`idle_all_qubits_d35_positive`, `idle_all_qubits_d35_upper`, from the first two Bonferroni bounds `one_sub_pow_bounds`). Bell pairs per seam per round: 70 at `d = 35`, 74 at `d = 37`. |

These are statements about rationals. The claim that the author code evaluates the idle term to
exactly 0 rests on the binary64 format (a number within 2⁻⁵⁴ of 1 rounds to 1), which Lean does not
model here; the OCaml replay shows the effect directly
(`compiler/analysis/system_sensitivity/jacinto_model.ml`, [AuthorModel.json](../Reports/AuthorModel.json),
`underflow`).

No Lean count of the authored source's gates exists yet. The source's Toffoli count, derived from
the gadget bodies, is in [Validation.md](../Reports/Validation.md).
