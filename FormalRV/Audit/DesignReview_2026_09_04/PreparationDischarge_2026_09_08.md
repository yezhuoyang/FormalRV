# CainXu preparation and IQFT discharge — 2026-09-08

## Which assumptions are removed

The conditional top theorem already consumed the source-bound preparation,
modular-exponentiation, IQFT, and measurement contracts. Some implementations
were available in the shared GE2021 backbone but had not been supplied to that
chain. The new endpoint
`HoareSemanticChain.parsed_program_semantic_with_preparation_iqft_proved` removes
the preparation and IQFT correctness premises. Its remaining circuit-correctness
premises are the parsed modular-exponentiation row and semantic measurement row.
The actual modular-exponentiation call must also lower successfully.

The conclusion remains the actual parsed program's `SemanticAt`: valid output,
all five cleanup bands, and the existing nonzero-event probability lower bound
of 1/16. There is no new success-probability premise or assumed state handoff.
The contract-only theorem is retained so reviewers can inspect composition
separately from implementation discharge.

## Proof reuse

`HoarePreparationDischarge.coset_rows` and `hadamards_rows` decode the actual
source guards at each amplitude instance and reuse
`HoareCoherentPrepRows.cosetPrepFromZero_coherent_correct` and
`hadamards_coherent_correct`. The maintained bidirectional row transports handle
the source definitions and the `kOff`/`k` parameter-name difference. The proofs
do not reconstruct preparation semantics or assume another gadget's correctness.

`preparation_rows` supplies the two distinct coset calls and the Hadamard call
at the caller's actual argument contexts. Their source guards remain implications
inside the guarded rows; the existing parent proof still derives their admission.
`coset_parsed_contract` and `hadamards_parsed_contract` also bind the guarded
coherent specs to actual parsed gadget calls, with arbitrary caller arrays.
Their universal Hoare adapters are now also proved: `coset_parsed_block` and
`hadamards_parsed_block` conclude each actual parsed call's `Block`, with no
callee-correctness premise. The existing full-input rule upgrades the prepared
rows after proving that the source input names every spectator wire. The coset
proof transports wire sets using the existing definition/context congruences;
rebinding `kOff` to `k` does not change those input wires.

`HoareIQFTContract.iqft_rows` exposes the existing IQFT proof at each guarded
amplitude instance. Its old universal `iqft_block` reuses that helper, preserving
its original signature and avoiding a second implementation proof. The new top
endpoint supplies this row and the proved preparation rows to the unchanged
canonical composition theorem.

## Validation

The preparation discharge module, including both universal source-bound blocks,
passes its complete direct check in `cx-preparation-discharge-check-3.log`, exit 0.
The earlier prepared-only check also passed; the first universal-block attempt
failed on a wire-set equality and was fixed using the maintained congruences.
The IQFT helper and refactored
universal block pass `cx-iqft-discharge-check-1.log`, exit 0. Clean-proof and
dependency gates pass. The new top endpoint also passes in
`tail-preparation-final-aggregate-1.log`: its clean-proof gate, two remaining
contract-use checks, and implementation-discharge dependency gate all accept.
The complete aggregate passes all **4,425 jobs, exit 0**, including the
Gidney2025 dependents, in that same log.

No CainXu `.prog` source, outcome, or grammar was changed. Its source SHA256 stays
`B856A95CA17E2C9251447EB33C519BF22A2A02F03FD39794873E8D08E967C744`.
No `.qppm`, `.sysprog`, or compiler artifact is part of this work.

## Remaining boundaries and accounting

This closes two additional canonical gadget `Block` obligations and connects
three actual preparation call sites using already proved semantics.
IQFT implementation correctness was already proved;
this continuation supplies it to the top chain. These are not new quantum
algorithms or newly formalized primitive semantics. Recursive obligations inside
the preparation and arithmetic gadgets still need their own source-spec coverage.

CainXu still needs the coherent modular-exponentiation implementation and semantic
measurement-row discharge before this endpoint becomes unconditional under the
top source guard. Gidney2025's deferred-phase correction, coherent intermediate
contracts, table connections, and final approximation/success proof remain open.
The half-gadget target is not claimed complete.

The measurement interface needs a source repair before universal discharge:
`cxExpMeasure` and the shared GE row name only the exponent and quantum copy in
their `assumes`; they omit the initial physical classical-record band. The existing
`BasisMeasBasis.emCellCom` toggles that band rather than overwriting it. Its proved
`emAct` sends an input with exponent bit 0, copy bit 0, and record bit 1 to exponent
bit 1. The local guard admits the separated one-bit layout `expWire=0, recBase=1,
cb=2, dim=3`. Thus a universal semantic row cannot assume an arbitrary old record.
The top proof already supplies clean measurement records, but the callee row must
state that fact explicitly and its consumers must retain it. Physical record
bounds also need to be part of the local guard. This is an interface defect in
the current `.prog` translation; the remaining measurement premise must not be
advertised as a proved implementation. No source measurement repair is claimed
in this checkpoint.

The repair should update the canonical CainXu row and the shared GE2021 row
together, then update `HoareExpMeasureRow.assumesWriter` and the existing source
pins/transports. Keep the exponent and quantum-copy assertions and the probability
one outcome. Add the zero physical record band to the input and its extent to
the guard. Reuse `emCellCom`, `emCell_basis`, the existing measured-pair/support
rules, and the canonical loop rule; do not replace the channel with a new ideal
measurement. The existing top chain already derives measurement geometry and
fresh input cells. Its conditional source-row dependency must remain visible
while the implementation is discharged.
