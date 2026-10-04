# Prepared-port bounds checkpoint — 2026-09-17

Resource deliverable: R3, especially the distinction between a temporary block index and
the physical parent block it denotes after loop relocation.

## Compiler-derived obligation

`rules1.ml` starts every loop body with logical cursor zero and an increased producer depth.
Inherited prepared ports keep their original producer depth. Comparing every port with the
current cursor is therefore wrong: a valid outer port may appear in a fresh inner context
whose cursor is zero. Conversely, agreeing on an operand and its metadata does not prove
that either names a reserved block.

`NativePlanPortBounds` walks the actual finite native plans with enclosing allocation frames.
It checks both entry and exit states. A prepared port must satisfy `patch+1 <= capacity` in
its producer scope. The current depth uses the state's current logical cursor; an older depth
uses the enclosing scope's cursor saved when entering the loop. A missing scope is refused.
Uncertain entries remain lookup barriers, as required by `NativePlanOperands`.

`file_lookup_reserved` derives a bound for every successfully resolved port in every visited
state of an accepted whole-file certificate, for every parameter/table environment. No
caller-supplied port-bounds proof or execution history is required. `enclosing_port_separated`
uses that bound to show an old port cannot equal a newly rebased allocation starting at the
same enclosing capacity. These facts concern allocation; they do not prove magic fidelity.

The exporter adds `port_bounds_checked` and `source_port_bounds_checked`. All previous theorem
interfaces remain projections. The new gate retains every earlier source/record/resource
gate and the original/normalized source AST equality requirement.

## Actual nested Example

`NestedPortBounds.qppm` prepares a T state, enters a loop and prepares Y+, then enters a
second loop and prepares CCZ. It measures the outer T port, the intermediate Y+ port and the
third CCZ port together. In the innermost native context their `(patch, depth)` values are
`(0,0)`, `(0,1)` and `(2,2)`. After emission their block addresses are:

- T: `0`.
- Y+: `4*i+1`.
- Third CCZ port: `4*i+3*j+4`.

The actual loops each have one iteration; the address-distinctness proof holds for all
natural values of the two indices. The emitted family reserves five encoded blocks.
`addressed_parents_distinct` checks that the actual emitted factors name three distinct
parent blocks. `extraction_covers_all_three_parents` proves that the actual extraction band
contains exactly `code.d * code.stabs.length * distinctParents = 3*6*3 = 54` records.
This connects the scoped allocation issue to the code-dependent resource conclusion.

The negative controls move both operand addresses and matching prepared-port metadata by
100 blocks. Earlier **local** coverage, operand, measurement and cursor checks still pass;
the independent port bound rejects them. This is not a claim that the preceding whole-file
checker accepts a broken context seam. A separate control rejects checking the inherited
ports with no enclosing frames. The regression also retains ordinary calls, guards,
recursive summaries and the earlier single-loop mixed-parent Example.

## Validation and limits

- `compiler/_scratch/native-port-bounds-build.log`: generic Lean bounds and clean-axiom checks.
- `compiler/_scratch/native-port-bounds-native.log`: native plan regression, including the
  six-node single-loop and nine-node nested-loop Examples.
- `compiler/_scratch/native-port-bounds-fresh.log`: 17 freshly exported certificates.
- `compiler/_scratch/native-port-bounds-final.log`: the current generic proofs, new concrete
  proof controls and all nine native-plan control suites.

Final results: all 17 fresh source-linked certificates and the native plan regression exit
0. All nine control suites build successfully (4079 jobs including cached dependencies;
exit 0). The five generic bounds theorems and seven concrete control theorems pass the
clean-axiom gate. No `sorry`, custom axiom or `native_decide` was introduced. The review
script's syntax check passes; its regeneration/freshness/build paths include the new Example.

No incorrect production lowering was found in this batch. The exporter now requires a
previously unconnected allocation invariant, and the new Example verifies its effect on
actual parent/extraction counts. Unknown bounds remain conservatively refused.

General preservation of distinct-parent counts through arbitrary composed relocation,
recursive admission/local-probe adequacy, and the final whole-artifact resource composition
remain open. The scoped finite-state bound is established; a complete dynamic allocation
history theorem is not claimed. Source data validity and opaque service implementation
assumptions retain their earlier boundaries. No new noise/FT proof is required.
