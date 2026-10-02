# One admitted data width — 2026-09-18

The capacity review found a second resource omission, independent of parameter capture. Starting
from the real three-block Steane example, changing only `prog_q` to one, or removing that duplicate
header in the public AST API, left its typed `Steane[n]` data family unchanged. At `n=3`, R2 emitted
25 measurements instead of 61: maintenance of two live blocks was omitted again. The exact old
QEC/system outputs are frozen in `Examples/DataCapacity/Before`. The missing-header text records
the API input; it is not claimed to be accepted by the stricter standalone QEC text parser.

## Fix and pass boundary

`Qec_data_capacity.admit` produces an opaque admitted register interface. Its typed data family
supplies the authoritative block count. If a separate program width is present, the two expressions
must agree syntactically or after the existing arithmetic folding; no witness equality is used.
Multiple data families remain refused. A genuinely untyped library can retain an unknown width,
which is distinct from a declared empty register.

R1 checks its resulting declaration before returning. R2 consumes the admitted interface for the
root family, every gadget's maintenance width, the program's maintenance width and physical data
totals. The diagnostic for incomplete library maintenance uses this same interface. The old two
independent reads of `prog_q` are removed. No extra call arguments or expanded loops are introduced.

The missing duplicate header now produces **exactly the same complete system AST** as the correctly
sized input: 61 measurements and 21 physical data qubits. A redundant `n+0` header also gives that
same output. Contradictory small, zero and enlarged headers are rejected. The recovered system
text is byte-identical to `GlobalCapacity/Renamed.sysprog`.

## Proof and certification

`QecDataCapacity.typed` binds the returned interface to the actual typed declaration and proves
agreement with each redundant header for every parameter/table environment. `physical_exact`
derives physical data qubits as block count times the declared code's physical size.
`missing_typed` proves that a missing duplicate header preserves the typed capacity.
`checkFile` requires a known capacity; an untyped unknown-width library cannot acquire this
resource certificate. It does not silently turn an unknown width into zero.

`NativePlanArtifact.DataCertificate` extends the previous certificate, and exported
`data_files_checked` includes the new obligation together with the existing source/code/text,
coverage, extraction, recursion and global-binding checks. The actual-file audit independently
parses the old short-header QEC and shows that admission rejects it, preventing a vacuous
negative control based on a parser failure.

This is a resource-relevant implementation and proof improvement. Whole-program allocation
composition, remaining protocol/profile connections and the full release gate are still open.

## Focused validation

The capacity regression, actual surgery fixture, scalar-scope suite, QEC text round-trip/refusal
suite and source-pass suite pass. The capacity regression checks equality of the entire recovered
system AST, not just a numerical census. New corpus checking is incremental: the previous 594
checks are existing evidence; this change separately checks the new admission obligation against
18 freshly emitted target ASTs. All 18 pass. Source, target, source text, QEC text, normalized source,
plans and emitted QEC files are unchanged from the earlier checked corpus. It does not describe
those 18 checks as another complete 594-check run.

`lake build FormalRV.Examples.DataCapacity.Audit` completed successfully. Its eight clean checks
include successful parsing followed by rejection of the historical short-header file, missing
header recovery, conflicting widths, known empty versus unknown capacity, physical data size,
and the strengthened actual-file certificate. The generic module's six theorems and the artifact
certificate projection also passed their clean checks. Only standard Lean axioms are used.
Logs are in `compiler/_scratch/header-capacity/{audit-final,probe,native-regression}.log`.
The recovered system file is checked by the example review script to prevent regeneration drift.
