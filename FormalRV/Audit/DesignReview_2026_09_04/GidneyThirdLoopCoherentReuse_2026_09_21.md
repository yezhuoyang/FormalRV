# Coherent third-loop proof reuse, 2026-09-21

The full parsed third-loop body now has a coherent implementation theorem:
`HoareLoop3ParentCoherent.parsed_body`. It sequences the actual initialization,
every inner and outer iteration, the swap/readout cleanup, and the final Z-readout.
The implementation premises are discharged by existing source-bound proofs.
The theorem retains the actual saved measurement phases and the discarded scratch.
Its table and layout assumptions come from the parsed `gLoop3` precondition;
each input label satisfies the existing input assertion and exponent bound.

## Reuse and organization

Previously checked initialization, cleanup, outer-family, and phase-product proofs
are recovered from the archived development with their namespaces preserved.
Canonical counterparts are imported instead of copied into production.
The cleanup uses the existing three-cascade swap proof. The new connections
discharge its premises, compose the coherent parent, prove the final readout
preserves the family, and identify its record order using the existing permutation.

Seven additive modules group this mathematics by subject. Existing production
proof bodies, public statements, and docstrings are unchanged. The aggregate gains
one import. There is no new Hoare framework, interpreter, or proof-use policy.
All new Lean lines are at most 100 characters, and the import graph has no cycles.
The separately checked narrower A2 import list is not installed in this checkpoint.

## Scope and remaining work

The authored `gLoop3` assertion was already proved at its basis-input strength.
This stronger coherent implementation result supports the remaining whole-program
outcome; it does not add another completed source specification. Reverse-loop phase
cancellation, prime-loop composition, the fixed-instance table relation, and the
actual approximation bound remain open. The final success target remains `1/8`.
The two readout declaration-scope defects remain explicitly open and unrepaired.
The reviewed minimum remains 64/152: GE2021 13/36, CainXu2026 5/64, Gidney2025 46/52.
This count is not a percentage of mathematical work completed.

## Validation

The aggregate passed 4,949 jobs and 6,828 clean checks. The fresh census
inspected 32,810 theorem declarations and matched 332 source
bindings. Fresh top-level source checks passed. All 1,544 source inputs
and 3 metadata files were rehashed across the canonical tree,
build snapshot, and frozen copy. The source-aware refresh from the preceding
Fourier checkpoint remains applicable because every `.prog` source is unchanged.

Evidence: `compiler/_scratch/gidney-loop3-reuse-20260921/validation.json`,
`census-validation.json`, the reuse provenance reports, and `candidate-validation.json`.
