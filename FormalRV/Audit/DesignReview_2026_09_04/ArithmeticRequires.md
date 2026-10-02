The source arithmetic prefix previously had an exact channel theorem whose
caller supplied its numeric geometry, truth-table bounds, and phase-table law.
Those conditions were explicitly present in the authored top requirement, but
the missing decoder left the public source endpoint unnecessarily conditional.

`HoareArithmeticRequires.lean` reads the actual draft top requirement. Its
preparation conditions come from `HoarePreparationRequires`; its width and zone
expressions use the maintained `HoareSourceLayoutValue` owner. The measurement
count is proved equal to the record band actually consumed by the loop. The
global source truth-table bound is specialized to the exact nested-loop indices.
The authored modular table formula is evaluated through `HoareTableRequires`.
The phase law is supplied by the separately checked `HoareTopPhaseRequires`.

The full endpoint uses the real caller-expression evaluator. Its only binding
premises identify the scalar context, physical dimension, and the two arrays
with the runtime inputs. In particular, `cb = ctrl + 1` comes from the actual
parsed arithmetic argument; it is not a separately chosen record location.
Preparation establishes the scratch, control, and fresh-record state internally.

This proves the exact first-five-statement channel, with the existing finite
coherent family, arithmetic action, and mixed measured records. It does not
claim the terminal IQFT/readout success bound or replace the remaining ideal
modular-action and accumulated-error arguments.

The numeric and modular layer passed all eight clean gates on a direct Lean
check (`arithmetic-requires-numeric-final.log`, exit 0). The first numeric check
found only a normalization mismatch between an explicit source stride and the
existing `zoneSpan` abbreviation; making that equality explicit closed it.
The complete module now passes all ten clean gates, including the actual parsed
prefix endpoint (`arithmetic-requires-complete.log`, direct Lean exit 0). Earlier
full retries exposed missing namespace opens in the large output statement;
unresolved terms caused expensive elaboration instead of a useful immediate
failure. All statement names now resolve to their existing owners, and the
caller argument rewrite uses a shallow typed list. The final check keeps the
original heartbeat budget. Ordinary integration also passed all ten gates in
`source-requires-terminal-build.log` (3,880 jobs).
