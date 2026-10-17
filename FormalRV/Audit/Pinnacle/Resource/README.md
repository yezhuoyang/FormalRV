# Pinnacle: resource audit milestone

[Paper guide](../README.md) · [Milestone and source ledger](Reports/FirstMilestone.md)

The OCaml implementation in [pinnacle.ml](../../../../compiler/analysis/system_sensitivity/pinnacle.ml) replays the resource equations in Sections V–VI of Pinnacle v2. The generated [AuthorModel.json](Reports/AuthorModel.json) records all parameters and assumptions, a fixed-parameter parallelism sweep, two integer-prime-count conventions, and a serial-only search over the published algorithmic ranges.

The [finite GB code catalog](Inputs/README.md) is a separate implementation milestone. It represents all five actual Table I codes with the existing code declarations and checker, including complete logical pairing. It establishes neither code distance nor the paper's sparse logical measurement gadgets.

At a 1-us code cycle it finds a 93,600-qubit, 28.71-day serial witness for physical error 1e-3, and a 52,659-qubit, 15.29-day serial witness for physical error 1e-4. These are **conditional equation results**, not admitted schedules or proof of the paper's global optimum. The paper's rounded 94-kqubit and 53-kqubit month entries are consistent with them.

From `compiler/`, with the repository's OCaml 5 / Dune environment:

```text
dune exec analysis/system_sensitivity/pinnacle_cases.bc
dune exec analysis/system_sensitivity/export_pinnacle.exe -- ../FormalRV/Audit/Pinnacle/Resource/Reports/AuthorModel.json
```

The checks cover the five published processing-block sizes, distinct processing/engine code distances, factory cycle duration, ten subroutine rows, memory-sharing and batch boundaries, prime-count rounding, stable small-error evaluation, invalid-input rejection and a published equation discrepancy. See the report for the missing QEC construction and system-service obligations. There is no VM verdict in this branch.
