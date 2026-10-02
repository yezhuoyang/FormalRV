# GE2021 Hadamard leaf logical columns


## GE2021 Hadamard leaf semantic preflight, 2026-09-18

The candidate `HoareHadamardsSemantic` proves the complete source-owned quantum,
classical and outcome columns, including physical validity, by consuming the existing
coherent `hadamards_block` under every amplitude binder and the row's own guard.
Its parsed-call theorem binds that result to the actual lowered Hadamard gadget;
`parsed_body_call_free` checks that the source body has no nested gadget calls.
The read-only check passed three clean, one dependency and one contract-use gate.

Evidence: `tmp/ge-hadamards-semantic-preflight-checked/validation.json`. No source,
circuit, bound or precondition changed. This is a semantic wrapper and audit improvement,
not a newly discovered paper or transcription bug. It is not yet installed or in the
validated aggregate. Normal module validation, a fresh census and strict closure review
remain pending; no exact closed-row count or completed-paper claim is made.


## Hadamard semantic wrapper installed and aggregate-checked, 2026-09-18

The complete logical source columns and parsed call binding are installed and included in the
source-aware aggregate and fresh census. The proof consumes the existing coherent Hoare row;
the parsed body is checked to have no nested gadget calls. Strict closure review and the
paper-level caller chains remain separate obligations. No complete-paper count increases.
Evidence: `tmp/readout-canonical-migration/canonical-installation/validation.json`.
