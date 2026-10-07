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
| Physical listing | The 2026-10-04 candidate has a **16.30-day bound per attempt**, compared with the paper model's **5.05 hours per attempt**. The title includes retries. |
| Independent replay | The report records acceptance in actual-services mode and a peak of **16,096,437 / 22,325,184 qubits**. Its 2026-10-07 update makes admission provisional on outstanding record-causality checks. |
| Complete paper conclusion | Open: machine assumptions, timing attribution, proof/resource parameter alignment and success with physical noise. |

These figures describe the recorded candidate, not an optimality result or a freshly replayed result. The [resource guide](Resource/README.md) explains every gap and the qualifications on the VM run.

## Explore or reproduce

Read the [authored source](GE2021.prog), [logical artifact](GE2021.qppm), [code-level artifact](GE2021.qec) or [timed listing](GE2021.sysprog) through their `sources` lists. From the repository root:

```powershell
python scripts/build/build_hoare.py --list --target FormalRV.Targets.GidneyEkera2021
python scripts/regenerate_paper_listings.py --papers GE2021 --out compiler/_scratch/readme-ge2021-20261007
```

The first command lists source-binding modules selected for refresh. The second command is an expensive fresh compilation after building the compiler. It does not overwrite the paper artifact, and current options differ from the recorded 16.30-day run. Use the [saved provenance and replay recipe](Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md#9-reproducing) for that historical comparison.
