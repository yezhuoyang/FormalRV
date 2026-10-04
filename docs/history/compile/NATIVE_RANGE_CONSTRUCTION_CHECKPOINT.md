# Native range construction and release-bound cache — 2026-09-19

Progress remains **96% estimated**. This closes reusable ordinary-range construction, not
the induction for all native plans or the complete system release gate.

## Shared proof used by the actual artifact

`NativeResourceLoops.range` consumes the existing native `loopCheck`, its selected pitch,
executable freshness checks for the entry resources and lower bound, the child certificate
at its actual relocation, and a continuation certificate. It constructs the emitted range's
decoding and allocation certificate together. No action tree, per-iteration disjointness
proof, or numeric resource-window premise is supplied by the caller.

The proof derives pitch invariance under the loop binder from the accepted symbolic bound
walk, including normalized pitches that are not syntactically identical to its output.
It accounts for unused pitch with `ReservationTraversal.reserve`. Nonzero lower bounds,
zero trips, arbitrary tables, all four resource spaces and arbitrary outer call frames are
covered. Freshness remains an explicit computable check; connecting it to the general
compiler-context induction remains work, not an assumed theorem.

`Examples/ResourceComposition/Relocated.lean` now uses this constructor for the actual native
CCZ/surgery/symbolic-rotation loop. Its prior start/room theorem signatures are retained, but
their proofs use the generic results. Its whole-file resource acceptance and exact-artifact
certificate still cover all natural parameters and arbitrary table environments.

Validation: normal Lean build succeeds (3,990 jobs), all six generic and eleven example
`#verify_clean` gates pass. Log: `compiler/_scratch/m5-generic-loop-example.log`.
No checker or existing theorem statement was weakened; no new axiom or proof placeholder.

## Actual compiler performance repair

`Rules2.include_release_completion` now uses the existing identity-keyed fold cache inside
its bounded calculation. The immutable release timestamps share large clock prefixes;
the old structural cache repeatedly compared those prefixes. Both dynamic cache settings
are restored after the call, including exceptions. Arithmetic rewrites, release events,
refusals and resource checks are unchanged.

The Cuccaro `ccMAJ` release-horizon stage changes from 14.703 to 3.657 CPU seconds and from
479,255,750 to 18,914,159 allocated words. The same run measures `ccUMA` at 1.375 seconds
(previously 4.782) and `ccMAJinv` at 1.250 seconds (previously 4.750). These are stage
measurements, not an end-to-end speed claim. The prior two unsuccessful fold reorderings
remain reverted.

`local_clock_scaling` retains the 1,050 independent hand-calculated release-bound cases and
128 earlier-release control, and now also compares exact output syntax with the old cache
policy. The full native suite passes on the final code (exit 0), including those comparisons,
all source-pass and recursion checks, input/output interface controls, and the shared-renderer
regressions. Log: `compiler/_scratch/m5-generic-loop-native-suite.log`.

The fresh full QEC corpus audit passes: all 36 required positive outputs are byte-identical,
and all 15 historical controls are preserved. Log: `compiler/_scratch/m5-generic-loop-corpus.log`.

The profiled Cuccaro QEC output is byte-identical to the registered QEC. The system run was
deliberately interrupted in a later release-scope bound after several minutes; it is **not**
a completed system compilation. A broader experiment also used the identity cache during
local scope completion. It passed numerical controls but slowed the subsequent `ccMAJ`
horizon to 34.765 seconds, so that experiment was completely reverted. Representation
sharing affects later performance; a cache policy should not be generalized from one stage.
Only the narrow horizon change remains, matching the code that passed the full native suite.
Final rebuild and targeted controls after restoration: `m5-generic-loop-final-native-build.log`
and `m5-generic-loop-final-native-test.log`, under `compiler/_scratch`.

Profiling logs: `m5-physical-horizon-profile.log` (retained narrow change) and
`m5-physical-scope-profile.log` (rejected broader experiment). Neither interrupted profile
is a full release pass or evidence of an end-to-end speedup.

Remaining boundary: structural induction for nested relocated control and recursive calls,
general source loop normalization, remaining selected-service/source connections, and the
fixed system release matrix. The successful range constructor does not discharge these.
