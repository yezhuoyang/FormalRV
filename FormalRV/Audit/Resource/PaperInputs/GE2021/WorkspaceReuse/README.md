# GE2021 workspace-reuse compilation inputs

These inputs reproduce a particular workspace-reuse candidate. They are authored machine assumptions and budgets, not independently proved full-program contracts.

[Current GE2021 findings](../../../../GidneyEkera2021/Resource/README.md) · [Input history](../README.md)

<details>
<summary>Recorded experiment and reproduction details</summary>

These are byte-identical copies of the machine and system budgets used by the
complete staged workspace compilation. They are saved here to make that run
reproducible after disposable compiler scratch is removed.

- `input.machine`: fixed 20,000,000-qubit, 28-factory test profile. Primitive
  latencies, bandwidths and the factory internal contract are explicit engineering
  assumptions; they are not all recovered from the paper.
- `input.sysspec`: candidate upper budgets and existing helper interfaces. These
  are compiler inputs, not independently established resource certificates.

The [workspace audit](../../../../GidneyEkera2021/Resource/Reports/WORKSPACE_REUSE.md)
records what was compiled and what the VM actually checked. No full-paper
resource admission is claimed. The authored source candidate and all generated
stages stay in `compiler/_scratch/three_paper_pipeline/workspace_reuse`; the
reviewable source patch is kept with the resource report.

</details>
