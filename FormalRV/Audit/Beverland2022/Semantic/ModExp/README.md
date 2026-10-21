# Loaded multiplication

[LoadedMultiplication.lean](LoadedMultiplication.lean) proves the contract and coherent
marginal action of the actual parsed two-pass multiplication call. It derives the
action from explicit layout, lookup-table bounds, and the unlookup-table identity.
There is no premise asserting that the call or whole program is correct.

The action is the existing `rmQN T` table-driven arithmetic. The table bridge extracts
the actual authored table clause and its nonnegative offset-exponent guard from the
parsed top precondition. It reuses the GE2021 table decoder to identify `T` with the
straddled modular table, including windows crossing the two exponent registers.
The same parsed requirement supplies the lookup word-size bound and the `Tbar`
unlookup identity consumed by the coherent call theorem. These are proved source
input facts, not separate table-correctness oracles.

Under explicit scalar layout and number conditions, the existing `stepT` word map
sends every pair of coset indices satisfying the `GoodIx` room condition into the
next ideal residue set. A separate theorem identifies the terminal reference residue
with the intended two-register modular label. These statements do not yet compose
the full coherent channel: the complete circuit theorem still needs the existing
bad-index error bound transported through the recycled measurement schedule.

The conclusion traces out the call's fresh internal measurement records. It retains
all other wires and their coherence. The whole recycled loop, its classical feedback
invariant, the global approximation bound, and its final factoring event are not yet
established here.
