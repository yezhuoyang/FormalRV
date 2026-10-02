# Generated resource columns and SSA writes

The resource emitter now has a structural correctness proof, and actual PPM write addresses
have a reusable SSA checker with a soundness theorem. These are shared compiler infrastructure,
with an instantiation against the saved Cain/Xu exponent readout. They do not establish full
Examples/Shor semantic coverage or every specification column.

## What is proved

`ResourceIndexSoundness.index_value` proves the existing `GExpr` to `SExpr` resource translation.
It covers natural subtraction, division and remainder by zero, powers, arrays, conditionals and
shadowed loop parameters. Record-dependent resource expressions remain refused.

`ResourceDerivationSoundness.derive_value` proves the existing `ResourceExpressions.derive`
against `ResourceUsage.reserved`. The theorem covers every supported resolved instruction,
sequence, conditional, embedding, parameter branch and all three loop constructors. Loop bodies
are evaluated at their actual binder values. Both parameter branches are reserved. Pending
synthesis and unexpanded calls are refused; neither can receive a zero-cost certificate.

`GeneratedResourceColumn.correctAt` generates and proves all seven count/layout expressions
(`meas`, `frame`, `magicT`, `ancilla`, `record`, `parity`, `embedding`), the `upper` bound marker,
and the binding of `synthEps` to the explicit compiler expression. It reuses the existing
`AuthoredResourceColumn.CorrectAt`; it does not introduce another resource interpretation.
The compiler still proves that its actual approximation error is bounded by `synthEps`.

`SavedResourceCertificate.Stage.resource_column` attaches those fields and write uniqueness to
the same actual synthesis/scoping stage used by both compilation producers. Its ancilla width
is the width returned by that scoper. It also derives the bound for any selected execution.
`Stage.reviewed_resource_error` connects the resource compiler expression to the reviewed
quantum row through the existing additive error theorem.

`SSAReservation.conditions_sound` proves that the generated local address equations imply
globally unique written handles, within the reserved namespace. It inspects actual instruction
destinations in separate `anc`, `m` and `c` namespaces, including every dynamic loop occurrence.
The proof handles descending traversal and varying body widths bounded by the symbolic pitch.
The client supplies arithmetic checks, not a `Nodup` premise or a replacement occurrence tree.
`Verified.ssa` additionally requires supported instructions and starts each namespace at zero.

## Actual Cain/Xu artifact

`GuardedReadoutResourcesSSA` reads the unique four-field `cxExpMeasure` resource row from
`Audit/CainXu2026/CainXu2026.qppm` using the existing file/specification readers. It proves all
four written operation fields against the actual saved gadget for symbolic parameters. With
`N = numMults*wExp`, the reservation is `7*N` measurements, `9*N` frames, zero T states and zero
compiler error. The zero compiler error is already a separate compilation theorem.

The actual printed namespaces reserve `3*N` ancillas, `6*N` internal outcomes, and `N` source
records. Their written addresses are unique for every parameter valuation. Ancillas and `m`
start at zero; the selected gadget receives the source-record window starting at its explicit
`cb` parameter. Setting `cb=0` proves the zero-origin form. The two-iteration semantic witness
from the earlier compilation proof also satisfies these namespace checks with its supplied
record window. Its source-record placement is not silently changed to obtain that witness.

The channel interpretation separately uses `9*N` private records because each prepared ancilla
also needs a reset record. These are not the six emitted `m` outcomes. The saved legacy row has
four operation fields; this work does not pretend it already contains the other five fields.

## Regressions

- A symbolic descending preparation loop passes SSA.
- Reusing handle zero on a second loop iteration is rejected.
- Aliasing the two reserved parameter-branch allocations is rejected.
- Outcome-conditioned allocation is included in the reservation.
- Unresolved calls and synthesis requests are rejected by resource derivation.
- A generated column with compiler error `1/64`, source error `1/32` and continuity `2`
  retains total target error `5/64`; replacing the total by compiler error alone is rejected.

## Validation

Validated at **2026-09-09 01:19:03 UTC**: all 9,162 aggregate jobs passed, all 33 new exports
were accepted with standard axioms only, and all 949 actual target inputs matched the checkout
and private snapshot. See `ResourceSSA.validation.json`; this checkpoint's build/source
records are preserved under `ReusableCompilation.before-local-resource-context.*`.
The previous checkpoint is preserved under `ReusableCompilation.before-resource-ssa.*`.

The broader 2,287-input manifest records three checkout changes outside the target dependency
closure: `FormalRV.lean`, `Audit/Hoare.lean` and
`Audit/GidneyEkera2021/HoareContractChainMeasured.lean`. The complete-manifest freshness check
reports those changes; the target validation passes because no target or private input changed.
No mismatch was removed or waived from either report.

## Work still required for the requested full coverage

See [AccessFullSpec.md](AccessFullSpec.md) for the subsequent definite-assignment, full-assertion,
and capacity-admission proofs. Its saved Cain/Xu client uses the same semantic stage. The
remaining whole-program and retained-call/legacy-row obligations are still explicit there.

These proofs do not close the entire Examples/Shor request. The semantic producer still needs
the remaining guarded branch, descending/embedding, prepass and synthesis-in-merged-run paths,
and actual whole-program source-spec instantiations. The new SSA result proves unique writes;
definite assignment of reads and complete classical-support obligations remain separate.
The original resource-expression theorem used total `IndexContext` agreement. That restriction
is closed by the follow-up in `LocalResourceContext.md`, which reuses semantic parameter
bindings and permits extra real-valued error inputs. Emitted resource functions over retained
gadget calls also need their definition/fuel correspondence connected to the resolved counter.
Capacity admission remains explicit; generated embedding arithmetic alone does not prove fit.

Full nine-field saved-row coverage requires regenerating and checking the rows that still
contain legacy four/five-field resource columns. No original `.prog` or `.qppm` was rewritten
by this milestone, and no whole-Shor semantic theorem is claimed.
