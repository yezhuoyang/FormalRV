# Loaded multiplication

[LoadedMultiplication.lean](LoadedMultiplication.lean) proves the contract and coherent
marginal action of the actual parsed two-pass multiplication call. It derives the
action from explicit layout, lookup-table bounds, and the unlookup-table identity.
There is no premise asserting that the call or whole program is correct.

The action is the existing `rmQN T` table-driven arithmetic. The bounds and unlookup
identity do not establish that `T` contains the intended modular-multiplication values;
that table-content instantiation is still required.

The conclusion traces out the call's fresh internal measurement records. It retains
all other wires and their coherence. The single-piece paper parameter instantiation,
the whole recycled loop, and its final factoring event are not yet established here.
