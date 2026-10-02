`HoareSourceState.prefix_iqft_state_of_requires` now passes a direct Lean check
with its original public interface. Its companion support theorem is unchanged.
Both clean gates are accepted in `source-state-repair4.log`, exit 0, with no
warnings. Root owns ordinary integration and the final fresh source check.

The failed approach rewrote the scalar caller-value function inside an exposed
coherent sum. The finite index type depends on `cm` and exponent width; ordinary
simplification normalized many fields but deliberately left those dependent
indices unchanged. That prevented the existing initial-family equality from
matching. It was an interface/elaboration problem, not a different quantum state.

The repaired proof applies the maintained generic parsed-prefix theorem directly
at the bound values. Caller bindings establish its actual argument values and
`PrefixParameters`; the existing requires decoders establish every numeric and
table premise. Thus the coherent family is constructed at its final index type
from the start. The existing initial-family identity and `superOf_eq_ket` then
package it as the existing `arithmeticKet` abbreviation. An explicit record-band
length equality packages its mixed saved records. The maintained IQFT mix and
conjugation theorems complete the exact state equation.

No public signature, source text, basic semantics, state definition, support
theorem, normalization premise, or correctness premise was changed or added.
The repair introduces no duplicate interpreter or alternate circuit path.
