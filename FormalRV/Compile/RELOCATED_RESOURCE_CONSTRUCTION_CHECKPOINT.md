# Constructing the relocated resource loop — 2026-09-19

This closes the concrete R3 construction gap for the existing `ReservationLoop` example.
The previous `Constructed` result constructed only the relative body. `Emitted` separately
proved the whole file by writing out its allocation windows. The new `Relocated` result
constructs the whole-file certificate using native leaf admission and checked placement.

## Shared construction

`NativeResourceRelocation` constructs surgery, T/Y+/CCZ preparation and symbolic-rotation
receipts after `ProgramRelocation.program`, with arbitrary offsets, enclosing frames,
parameter values and synthesis tables. It constructs decoding and allocation together.

The resource frame adds the physical, logical, syndrome and record offsets independently.
Only the allocation bands are compared with that frame. Logical operands and imported
selectors retain their depth-sensitive relocation rules; the proof does not equate their
relocation with an unconditional frame shift. This distinction matters when a loop uses
both a previously prepared block and a newly allocated block.

All seven generic clean gates pass. No checker was weakened and no new axiom was introduced.

## Actual emitted program

`Examples/ResourceComposition/Relocated.lean` checks the actual native placement equation,
constructs the relocated CCZ/surgery/rotation body, and uses the admitted native pitch to
bound each iteration's variable workspace. Unused space between the actual demand and
the pitch is handled by the existing reservation rule. The zero-trip case is included.

The initial surgery and T preparation are then composed with that loop. `file` constructs
the actual whole-file decoding/allocation certificate. `accepted` proves that the public
resource producer succeeds for every natural loop bound and rotation exponent, arbitrary
tables and arbitrary call fuel. `certificate` joins this with the existing exact source/QEC
artifact certificate. Only the existing header-admission and final declared-capacity facts
are reused from `Emitted`; its handwritten body/file allocation proofs are not inputs.

The normal build passes (3,989 jobs), with all eleven example clean gates:
`compiler/_scratch/m5-native-relocation-closed.log`. Earlier failed drafts are superseded
by this successful build. The root and both normal/direct review lists include the example.

## Release review and remaining scope

The first full release review passed the native suite and original Lookup replay, then
stopped on a stale `EmittedExtraction/RelocatedAlias.lean` artifact. Its QEC output was
identical; its proof export still used the old compact text-checking format. The release
review was restarted with regeneration. Native tests, artifact regeneration and the full
51-source QEC audit passed: all 36 required positive QEC artifacts remain fresh. The system
stage passed its first two inputs, then was deliberately stopped during Cuccaro to profile
its slow release-bound calculation. This is an incomplete release run, not a passing gate.
The regenerated `RelocatedAlias` proof and the new resource construction subsequently pass
their joint normal build (3,996 jobs), including actual-file freshness and all clean gates:
`compiler/_scratch/m5-relocation-integration.log`.

The isolated baseline measured `ccMAJ` release-bound construction at 14.703 CPU seconds
and roughly 479 million allocated words; the original run also spent substantial time in
later gadget release bounds. Two candidate fold reorderings passed small value comparisons
but did not improve the actual example (one measured 29.813 seconds for `ccMAJ`). Both were
reverted. Production `include_release_completion` is unchanged by this follow-up. No resource
check or release event was removed for performance. `local_clock_scaling` now retains 1,050
hand-calculated checks for empty loops, guard-contained releases, delayed releases and
loop closure, plus a 128-release dominated-clock control; these pass on the restored code.

Relevant logs: `m5-release-after-scope.log`, `m5-release-regenerated.log`,
`m5-cuccaro-profile.log`, `m5-release-horizon-controls-final.log` under `compiler/_scratch`.
The interrupted optimization profiles are diagnostic evidence only, not completed compilation.

This is not the general induction over every admitted native plan. Nested control/call
construction, recursive frame composition, additional source loop alpha-normalization,
remaining selected-service connections and the full release gate remain open. The estimate
stays 96%; completing this concrete case does not justify declaring M5 closed.

The [native range follow-up](NATIVE_RANGE_CONSTRUCTION_CHECKPOINT.md) supersedes the
per-example iteration bookkeeping with a shared checked constructor, and records the
subsequent narrow release-horizon cache repair and complete native/QEC regression results.
