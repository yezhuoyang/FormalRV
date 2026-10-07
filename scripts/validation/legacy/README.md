# Historical numerical checks

[Documentation guide](../../../docs/README.md) · [Current paper audits](../../../FormalRV/Audit/README.md)

These scripts were retained from `.recycle_design` because existing proof or
design documentation cites them, or because another retained check needs them.
Invoke them from the repository root using their new paths.

They test the model and source revision described in their own headers. Moving
them does not make them current paper resource certificates or formal proofs.
Local sibling imports were preserved, and repository-root lookups were adjusted.

Other unused exploratory validators, patching scripts and temporary Lean drafts
were removed from the project during cleanup. For current full-paper results, use the individual paper pages in the
[audit index](../../../FormalRV/Audit/README.md). The shared
[PaperInputs](../../../FormalRV/Audit/Resource/PaperInputs/README.md) area also contains
component experiments; their success does not establish a whole-paper result.

For example, agreement between a numerical matrix calculation and a gadget identity
checks that numerical case. It does not establish every parameter value, validate a
physical schedule, or replace a Lean theorem. Read each script’s header for inputs
and scope before rerunning it; generated output belongs in `compiler/_scratch/`.
