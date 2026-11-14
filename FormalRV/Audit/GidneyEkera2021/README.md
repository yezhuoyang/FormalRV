# Gidney–Ekerå 2021

**From “8 hours, 20 million noisy qubits” to an explicit program and machine schedule.** The audit reconstructs windowed modular arithmetic, coset encoding, carry runways, lookup/unlookup and readout from the [paper](https://arxiv.org/abs/1905.09749).

[Resource findings and all gaps](Resource/README.md) · [Semantic proofs](Semantic/README.md) · [All three audits](../README.md)

## The optimization in one picture

An addition need not wait for a carry to cross all 2,048 bits. Carry runways split work into pieces, with padding controlling arithmetic error:

```text
serial:    [---------------- one long carry ----------------]
runways:   [---- piece 0 ----]   [---- piece 1 ----]
                         parallel when resources permit
```

The compiler must establish disjoint workspaces and sufficient capacity before overlapping the pieces. In the recorded schedule, enabling independent trips reduced its adder component from 0.765 s to 0.384 s per lookup-addition. This is a measured compiler improvement; the paper's 10 µs reaction-time assumption still needs a complete supporting schedule. [Evidence](Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md#4-gap-map)

## What the audit currently establishes

| Layer | Status of the recorded evidence |
|---|---|
| Source and logical-measurement artifact | Hoare proofs and a source-to-artifact compilation link, conditional on the parsed requirements. |
| Physical listing | The listing of record, on the machine behind the title estimate under the seven-audit standard ([machine](Resource/Inputs/Standard/README.md): 19,248,768 qubits), takes **14.17 days per attempt**, compared with the paper model's **5.05 hours per attempt**. The title includes retries. |
| Independent replay | **RESOURCE_VALIDATED** by the independent VM in its default mode with `--require-specs`, at the compiler's figures: 1,224,263,449,561,664 ns and a peak of **17,737,805 / 19,248,768 qubits** ([paper point](Resource/Reports/PaperPoint)). |
| Complete paper conclusion | Open: machine assumptions, timing attribution, proof/resource parameter alignment and success with physical noise. |

These figures describe one compiled schedule, not an optimal one. The [resource guide](Resource/README.md) explains every gap and the qualifications on the VM run.

## Explore or reproduce

Read the [authored source](GE2021.prog) (a `use` of the [shared gadget library](../SharedGadgets/README.md), which Zhou2025, Jacinto2026 and Beverland2022 reuse), [logical artifact](GE2021.qppm), [code-level artifact](GE2021.qec) or [timed listing](GE2021.sysprog) through their `sources` lists. From the repository root:

```powershell
python3 scripts/build/build_hoare.py --list --target FormalRV.Targets.GidneyEkera2021
python3 scripts/regenerate_paper_listings.py --papers GE2021 --out compiler/_scratch/readme-ge2021-20261007
```

The first command lists source-binding modules selected for refresh. The second command compiles the listing of record again (about 25 minutes and 9 GB after building the compiler); it does not overwrite the paper artifact, and its output has the md5 the paper point records in `listing.ref.json`. The earlier 16.30-day listing has its own [provenance and replay recipe](Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md#9-reproducing).
