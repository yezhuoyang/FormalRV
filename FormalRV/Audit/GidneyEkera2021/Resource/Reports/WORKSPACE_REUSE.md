# GE2021 sequential lookup workspace repair

The staged authored repair uses one lookup workspace for successive windows.
It uses existing `.prog` syntax and compiles through the public OCaml QPPM and
QEC tools. The canonical program remains unchanged while another task rebuilds
its source-bound Lean proofs. This is an executable component result and a
staged source repair, not a new full-paper resource admission or formal proof.

Review the [source patch](WORKSPACE_REUSE_SOURCE.patch),
[hash-bound receipt](WORKSPACE_REUSE_AUDIT.json), and
[reproduction tool](../Tools/check_workspace_reuse.py).

## What changes

`gLaRwAtLoaded` already uncomputes its lookup output, releases its power products,
resets its measured ancillas, and reverses its copied addresses. The next
sequential window can therefore use that returned-zero workspace. The paper's
lookup-addition description likewise returns to a state ready for another
lookup-addition (`Library/1905.09749/source/main.tex`, lines 784–794).

The patch changes eight body addresses, the `zoneBase` definition, and 24
workspace-size occurrences in layout, pre/postconditions and the qubit formula.
The source-window index, table offsets, advancing classical records, arithmetic
circuits, register widths and exponent conditions are preserved. No QParamQEC
primitive is added. Generated program stages are emitted by OCaml.

At the selected RSA-2048 geometry, a zone has 84 logical slots and there are
425 sequential windows. Reusing it removes `(425 - 1) * 84 = 35,616` slots.

| Source-derived initial data allocation | Separate zones | Shared zone |
|---|---:|---:|
| Logical data slots | 54,358 | 18,742 |
| Physical data qubits at distance 27 | 39,626,982 | 13,662,918 |

These values cover initial resident data only. They do not include the complete
temporary allocation, factory or decoder schedule, and do not establish that
the whole program fits the fixed 20,000,000-qubit machine. The five earlier
paper-point entry-contract conflicts remain; see
[the input audit](EXECUTION_INPUT_AUDIT.json).

## Executable checks

The independent component interpreter consumes the production OCaml parser's
actual circuit tree. It retains complex amplitudes, correlated spectator bits,
and explicit measurement branches. Eight methods check:

- Two complete lookup windows sharing scratch across all 1,024 outcomes.
- Nonlinear power-product release in two cells, each with all 1,024 outcomes.
- The parsed repair without test-side address remapping.
- Actual 425-window paper-scale addresses, including the final window.
- Rejection of missing resets, wrong phase corrections and reused records.

This bounded quantum simulation is not a paper-scale simulation or a proof of
the OCaml lowering. The fresh full QPPM and distance-27 QEC each reproduce
byte-for-byte. Eight CLI methods also pass, including the explicit source-path
entry point, include handling, destination preservation and the default verified
normalizer's check path. The system-compilation and actual VM outcomes are
recorded separately in the JSON receipt.

The complete system compilation passed in **757.599 seconds**, emitting
**80,982,786 bytes**. With the staged minimum layout, the native VM reports
`WITNESS` for 14 still-missing scalar inputs, after its initial-data capacity
gate. It does not execute the body. With the same SysProg and an over-capacity
control input, it reports `QUBIT_CAPACITY` at 20,000,115 qubits. These outcomes
verify that the initial-data rejection has been removed at the staged layout;
neither is a positive full-resource result.

## Reproduce

Build `bin/prepare_qppm.exe`, `bin/prepare_qec.exe`, `bin/qec_sys.exe`,
`bin/main.exe` and `test/prog_channel_export.exe` with dune in the
`compiler/_build_three_paper_preflight` build directory. Then, from the repo root:

```powershell
python FormalRV/Audit/GidneyEkera2021/Resource/Tools/check_workspace_reuse.py --stage
python FormalRV/Audit/GidneyEkera2021/Resource/Tools/check_workspace_reuse.py --compile
python FormalRV/Audit/GidneyEkera2021/Resource/Tools/check_workspace_reuse.py --tests
```

The compile step records two generations of each QPPM/QEC stage and one complete
SysProg compilation. It uses the [saved machine and system inputs](../../../Resource/PaperInputs/GE2021/WorkspaceReuse/README.md), copied exactly from the original run.
The receipt lists every command. After successful system generation, the input checker runs the complete
SysProg on the native VM with the staged minimum layout, then an over-capacity
negative control. Missing execution inputs must still be refused.

```powershell
python FormalRV/Audit/GidneyEkera2021/Resource/Tools/check_workspace_reuse.py --vm
python scripts/check_audit_layout.py
```

The checker requires the saved generation and system receipts; it does not
silently replace a different artifact or certify an unrecorded compiler run.

## Integration boundary

Canonical shared-source SHA-256 remains
`9fd396af9c5ca85ac97cc3bb017abbfebfeebbe6e664349749c5f5f7ed703577`.
The staged shared source is
`0f65aaa4d0a60a8f117f57c2a7ff5995987cbdd293ff48604c5ee97c03b832cd`.
The source was briefly changed and immediately restored when the other task
reported active GE compilation. That task was notified and will require its
fresh source-aware audit; the broad build alone is not accepted as binding
evidence.

Existing Lean declarations are preserved. Their current moving-zone pins and
loop invariants require a coordinated update before this patch is installed.
In particular, the rebind must carry the same clean workspace through successive
cells while keeping their measurement bands disjoint. Old cached proofs do not
certify this staged source. Full-paper validations remain **0/3**.
