# GE2021 RSA-2048-width resource probe

This is a readout-only experiment at RSA register width. The saved bound excludes the rest of Shor's algorithm and must not be quoted as full-paper time or space.

[Current GE2021 findings](../../../../GidneyEkera2021/Resource/README.md) · [Component inputs](../README.md)

<details>
<summary>Recorded experiment and reproduction details</summary>

This directory contains the **distance-27 readout component at the actual
RSA-2048 register width**, not a complete Shor execution or a paper comparison.
Reproduce the VM verdicts with `dune runtest --root ftq_vm/ocaml`
(`ftq_vm/ocaml/test/cases/resource_paper_scale.cases`).

The witness comes from `ge2021_scale` in `scripts/vm_audits/audit_resource_paper_scale.py`,
which loads only `eh_rsa` and `compute_deviation_properties` from the
original Library estimator. At the selected RSA-2048 row (window widths 5,
runway separation 1024, deviation offset 4), it derives:

| Quantity | Value |
| --- | ---: |
| RSA input bits | 2,048 |
| Exponent bits | 3,029 |
| Padding | 38 |
| Runway piece length | 1,062 |
| Register pieces | 2 |
| Existing QPPM readout layout slots `pieceCount*(2*pieceLen+1)` | 4,250 |
| Surface data qubits per block | 729 (distance 27) |
| Resident data qubits in this standalone harness | 3,098,250 |

`readout_rsa2048.sysprog` instantiates the existing compiled parametric readout
with this witness. Its instructions, machine and budgets are byte-for-byte
unchanged outside the witness line. This is legitimate parameter instantiation
of the distance-27 file, **not relabeling a distance-3 implementation**.

The current OCaml bound is 3,098,934 physical qubits and 174,536,864,438,750 ns
reservation horizon, with compositional resource validation in about half a
second. The conservative count
represents approximately 2.97 trillion instructions without expansion.
Six mutations independently lower qubits, gate slots, decoder slots, classical
bandwidth, routing bandwidth and preparation bandwidth below the reservations;
all are rejected. Factory-slot controls are in the separate native mutation
suite because this readout makes no magic-state requests.

The machine's unresolved service values remain explicit engineering assumptions.
No values were increased to make this probe fit. These are deliberately
conservative scheduling bounds, not optimized paper predictions.

**Validation scope:** the report is `RESOURCE_VALIDATED`, with allocation,
release, exclusive qubit use, all machine capacities and upper budgets checked
through gadget/loop contracts. It does not certify quantum semantics, classical
record causality/SSA, declarative protocol interfaces or lower bounds. This standalone harness
does not include the full algorithm's other resident registers, arithmetic or
factories. Neither its time nor its qubit bound is a full-paper result.

`ftq_vm/test_resource_paper_scale.py` checks the legacy paper inputs against the Library code roles and
workload parameters. All are rejected for full-paper comparison. GE2021 requires
distance-27 computation and distance-15 factory stages; Gidney2025 needs
distance-25 hot plus yoked cold storage; Cain–Xu requires its declared LP/BB
architecture (or an explicit realization of its rate-based parallel design).
Neither matching code headers nor this scaled component establishes the full
paper workload.

</details>
