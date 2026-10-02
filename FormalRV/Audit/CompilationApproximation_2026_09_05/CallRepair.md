# Call substitution and placement repair

The production compiler still preserves parametric loops and calls. The changes are in the
existing source elaborator and PPM substitution/inlining adapters.

* `QParamPPMAST.substE` removes a loop's bound formal from its substitution. If another actual
  argument contains that name, it alpha-renames the loop before substituting the argument. Bounds
  are substituted in the enclosing scope. Every index, predicate, resource endpoint, and nested
  call placement participates in substitution.
* `freshScalar` chooses an identifier longer than every forbidden identifier. The kernel checks
  `freshScalar_not_mem` and `underBinder_avoids` for arbitrary names, including identifiers that
  look like previously generated names.
* The existing PPM inliner accepts either operand order of a shift, including `shift(offset)`
  when `offset` is a variable. It protects an enclosing placement's free names while the allocator
  distributes that placement into loop bodies. Pauli frames are still applied locally.
* `Circ.instantiate` freezes the free scalar parameters of a nonidentity `MapExpr` in the caller's
  environment before placing a callee. The map's bound local index remains symbolic. The previous
  implementation froze call arguments but let the placement expression be captured by a callee
  loop binder.

`Substitution.lean` checks the production transformation on all three loop forms, nested shadowing,
loop-bound scope, pre-existing fresh-looking names, nested calls, nested call placement, and
explicitly compiled reverse gadget definitions.

`CallCapture.lean` keeps the former incorrect expansion as an explicit legacy fixture and proves
its different quantum channel. It separately pins the repaired source and target adapters and
proves their channel equality for arbitrary caller wire values and matrix dimensions, both for
captured arguments and captured placement offsets. The original concrete zero-error obligation
now succeeds without a residual frame obligation.

The exact source call-step specifications in `QParam/Elab.lean` now mention the frozen map. Keeping
the old raw-map equations would reassert the demonstrated bug. The identity-call statements are
unchanged; the general unitary and lowering lemmas retain their statements and have repaired proof
bodies. `Circ.expand` and `expand1` remain symbolic operations and are not the source semantics
used by the approximation theorem.

This repair does not implement reversal by reversing PPM measurement instructions. A marked
reverse call resolves against its separately compiled reverse gadget definition.
