# Reverse-loop record provenance

Targeted Lean validation passed **3,858 jobs, exit 0**, in
`g25-record-provenance-targeted-2.log`. All 11 frozen input hashes match.
The checked parser/spec survey passed for all three canonical `.prog` files.
The previous 4,505-job `Audit.Hoare` checkpoint predates this source change;
that full aggregate was not rerun. `ParserCheck` has a separate Shor round-trip
failure, detailed below.

The old `gUnloop3Round` vent read the final comparison-release record from its
own `gUnloop3HalfA`. The deferred helper phase belongs to the outer helper
`mxDescending` in the matching forward `gLoop3` iteration instead. The fix
changes the actual `.prog` call to that earlier record address. No gadget
signature, circuit grammar, record allocation, resource count, or `.qppm` changes.

The new proof extracts both calls from `gGadgets`, evaluates their arguments
through the parsed parent parameter lists, and checks the complete record band.
For reverse iteration `u`, the forward iteration is `W3a - 1 - u`.
The relative address subtracts the intervening reverse rounds, fourth loop,
and third-loop allocation from the reverse base plus the forward offset.
The proof establishes that natural-number subtraction gives exactly the
earlier address, with no assumed integer cancellation law.

The record checker also exposed a limitation: a consumer's endpoint adds its
width after the supplied address. If that address contains subtraction, the
existing comparison loses its common base and incorrectly reports an unrelated
address. `relativeSpine` retains a symbolic obligation for this case. It never
proves symbolic containment; closed addresses still undergo numeric range checks.
The regression checks include below-band and above-band rejection.

The checker remains an approximate diagnostic, not a proof of record production.
The provenance theorem establishes the actual relation to the forward
producer independently. This change does not supply a general borrowed-record
effect interface. The two rejected explicit/derived-base attempts are retained
in the build logs and scratch history, not as alternate source definitions.

Additional review findings recorded during validation:

- `ParserCheck` fails the existing `ShorLegacy.prog` text round-trip check. All its
  record-consumer controls ran successfully. The modified coverage function is
  not used by the round-trip function; the failure must not be described as a
  passing whole parser suite. Focused controls now live in `ParserRecordReadCheck`.
- `SemanticProof` and `Resource/Bindings` each own parsed `gGadgets`/`gDefs`, and
  their imports pull example resource/semantic developments into binding checks.
  A later cleanup should give the source AST one lightweight owner and keep
  resource and quantum proofs downstream. No binding relocation is included here.
- Editor diagnostic requests while imports were rebuilding launched repeated
  `lake setup-file` builds into the same cache. Only the duplicate builds for the
  new record-source proof were stopped. Final verification must use a single
  dependency build, then direct checks against its completed imports.

Still open: the reverse arithmetic establishes the correlated input required by
the coherent vent row; coherent prime and tail implementation; the full outcome
bound; and complete recursive source contracts and their semantic use. Address
provenance alone must not be counted as closing any of those parent contracts.

## Checked proof and remaining interface

`HoareUnloop3RecordSource.lean` extracts the statements and parameter lists from
`SemanticProof.gGadgets`. `enter_eval` reuses `Contract.CircIR.eval_subst` to relate
the address environments to literal substitution. `readout_arguments` and
`vent_arguments` evaluate the actual forward and reverse paths, `same_record_band`
covers every bit, and `record_band_bounds` proves containment in the forward
allocation. `comparison_record_is_wrong` refutes the old address on every
executed reverse trip. This finding concerns the local `.prog` translation.

`actual_vent_cancels` includes actual-call lowering, the source row's unit name,
the forward-record identity, and a Hoare triple using the exact parsed vent
assertions. It consumes `HoareVentCancellation.cancel` and the shared
`HoareVent.call_lower`; the dependency gate checks all eight required proof owners.
Only the standard Lean axioms occur.

The theorem still takes the vent's parsed requires clause and its incoming
phase-bearing assertion. Their establishment by the parent is open.
`gUnloop3Round` itself still lacks a source contract. No new missing source row
or complete recursive parent contract is counted as closed by this application.
The inventory remains GE2021 33 reachable/0 missing, CainXu2026 50/25,
and Gidney2025 50/22. Those are source-presence counts, not semantic proof counts.

Reproduce the targeted check with `lake --no-cache build
FormalRV.Audit.Gidney2025.HoareUnloop3RecordSource
FormalRV.QParamSpec.ParserRecordReadCheck
FormalRV.Audit.Gidney2025.Resource.OnePrime` on one command line.
After `.prog` changes, refresh source bindings with `scripts/build/build_hoare.py`.
The full main audit imports both new modules, but its aggregate recheck remains
separate from this completed targeted validation. Detailed machine-readable
results are in `g25-record-provenance-validation-status.json` and
`FullChainValidation.json`.
