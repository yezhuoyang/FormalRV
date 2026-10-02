# Loop resource allocation repairs

The Lean pending compiler now allocates ascending iteration `i` at
`base + (i − lo) * bodyPitch`, matching its `(hi − lo) * bodyPitch` cursor advance.
The literal-zero lower bound retains the previous AST shape. Both ascending loop
constructors, their derivation graph, and their compilation certificates use the
same helper. Source loop bounds, binders, and body structure remain present.

The compiler preserves a symbolic body footprint when it does not mention the
loop binder. Only structurally closed expressions are evaluated into literals;
`loopPitch_eval` proves that folding preserves their meaning in every environment.
`loopLayoutOK` also requires the lower bound and incoming resource base not to mention the new binder, so
embedding `i − lo` inside the body cannot capture a caller variable. The existing
free-variable evaluation theorem proves all three guarded expressions remain stable
under the new binding (`accepted_layout_invariant`).

`LoopOrdinal.lean` checks actual output for nonzero and symbolic lower bounds,
empty ranges, nested uniform symbolic loops, resource freshness, and unchanged
loop syntax. The original `[1,2)` Hadamard followed by another Hadamard allocated
`[3,4,5,3,4,5]`; it now allocates `[0,1,2,3,4,5]`. The nested example
`(for i in [1,3): for j in [0,n): H 0); H 0` at `n=2` now allocates `[0,...,14]`.
The clearly named legacy fixtures retain the repeated-address witnesses,
including reconstruction of the old nested zero pitch from its counting pass.

**Precise acceptance scope:** if a loop's body footprint depends on that loop's
binder, the Lean compiler returns `none`. It also returns `none` for a lower bound
or incoming resource base that refers to the binder. The regression proves these refusals. No endpoint-bound
heuristic or guessed pitch is used. Supporting arbitrary varying footprints needs
a separately justified allocation bound or prefix-sum layout. These conservative
refusals do not constitute a universal SSA or whole-compiler correctness proof;
local allocation, input, frame, and error premises still have to be established
for each certificate.

The production OCaml compiler already uses symbolic bounded footprints and the
iteration ordinal. It now also refuses self-referential lower bounds with an
explanation to rename the binder. `compiler/test/loop_allocation.ml` checks the
same lower-bound cases, nested symbolic allocation, ancilla identity and record
uniqueness, and capture refusal. OCaml's broader endpoint-bound implementation
has not been proved equivalent to Lean's conservative acceptance guard.

Validation: `semantic-verification-final-build.log` (Lean, standard axioms only),
`loop-allocation-ocaml-check.log`, and `outcome-emitter-ocaml-check.log`.
