# Audit artifact cleanup

The distance-3 physical surrogates named `CainXu2026`, `Gidney2025` and
`GE2021` have been deleted, with their provisional machine/specification
inputs. The incomplete `90_CainXu2026` and `91_CainXu2026_P1160` architecture
exercises, unused drafts, retired compiler experiments, dependent experimental
Lean modules, obsolete generators and temporary build logs were also removed.
`REMOVED_ARTIFACTS.json` records the deleted paths, reasons and pre-deletion hashes.

The three logical paper programs and their reusable proofs remain. Actual QEC
inputs under `SystemPaperInputs` use LP24, BB18, surface d=7 for cultivation,
surface d=25 or surface d=27 as appropriate. These physical components do not
constitute complete paper implementations. Missing full programs are reported
as missing by the readiness tools.

The active GE2021 readout resource contract was renamed to
`GidneyEkera2021/GE2021.readout_resource.prog`; its bytes and proof obligations
were preserved. The textbook Shor input and historical readout fixture were
moved to `FormalRV/Examples`; their active source bindings were updated.

All authored `.prog`, `.qppm`, `.qec` and `.sysprog` files are comment-free.
The compiler emits diagnostics separately and strips comments at its artifact
write boundary. It refuses the default surface-code setting for a paper input
without an explicit source code declaration. Recheck with:

```
python scripts/rewriters/clean_program_comments.py
python -m unittest ftq_vm.test_paper_architecture_inputs ftq_vm.test_resource_paper_scale ftq_vm.test_paper_code_constructions
```

Compiler build, atomic artifact I/O checks, source quantum-emission checks,
packed code checks, 26 scheduling cases and 12 paper-input/code tests passed.
The six actual surface-code components, LP24/BB18 at one and repeated rounds,
and full-width GE2021 readout were rechecked after comment removal with unchanged
resource results. The LP24/BB18 audit rejected fourteen invalid variants.
No full Lean rebuild was performed; removed-module imports were checked.

The independent literal VM also replayed all 4,452,382 instructions of the existing GE2021 masked component after comment removal. Its operation count, call count, qubit peak and reservation horizon agree with the prior run; the source receipt has been refreshed.
