# Terminal handoff continuation — 2026-09-08

## Checked result and its limits

`CainXu2026.HoareMeasuredPrefix.parsed_measured_prefix_from_contracts` now connects
the seven source stages through exponent measurement. It consumes preparation,
modexp, coherent IQFT and exponent-measurement contracts. Starting from the parsed
top `assumes`, it proves every exponent-word probability equals the Fourier
arithmetic reference probability, and proves the exponent register is cleared.

This is **not** a full program theorem. `measuredPrefix` groups the existing
six-stage prefix with the actual seventh source statement. The eighth statement,
the complete top `ensures`, the named event and its 1/16 bound, and recursive
composition of all reachable gadgets are not closed by this theorem.

Gidney2025 now derives the complete `scatterBand` and `gGradientPrep` guards from
its actual top guard. This extends caller admission; it does not prove the
arithmetic state handoff, prime/table laws, Fourier measurement action or final
1/8 bound. Its full chain remains open.

No actual gadget implementation was newly proved in this continuation. Do not
count admission lemmas, source pins, support lemmas or contract consumers toward
the requested half of the reachable gadget implementations.

## What changed

- The existing shared family owner exports `familyKet_mem_of_zero`, a wire-membership
  fact for its coherent sum. This avoids duplicating the private sum-size AST in
  consumers.
- CainXu's source tensor owner proves `writer_names_nonrecord`; `HoareOutputNaming`
  lifts it to the actual coherent output. All discarded wires lie in old arithmetic
  records. In particular, neither future measurement records nor the copy register
  can be silently forgotten by the handoff.
- `HoareModExpInputLayout.TopGeometry` exposes the already decoded numeric layout.
  The original `geometry_of_top` statement is preserved and reuses this result.
- `HoareTerminalAdmission` derives the shared terminal geometry, interprets `ctrlWire`
  at the shared interface, fixes the measurement reader's record base at zero, and
  admits every binder instance of the parsed measurement row.
- `HoareTerminalClean` uses the existing arithmetic-family and IQFT spectator-support
  theorem, then the existing positive-state reset/frame rules. It derives clean
  copy and record bands on the actual prefix output from the retained-state equality.
- `HoareTerminalMeasured` consumes the measurement row using the existing
  `record_marginal_of_basis_rows` and `cleanup_of_basis_rows`. It transports all
  exponent probabilities through the retained-state comparison.
- `HoareTerminalLowering` evaluates the actual parsed measurement arguments and
  proves that stage lowers to the shared measured loop, for arbitrary caller arrays.
- `HoareMeasuredPrefix` joins the parsed prefix and measured stage on the same run.
  The dependency gate checks all four contract groups are used, and rejects reliance
  on GE's whole-program theorem or the IQFT implementation proof.
- Gidney2025's `HoarePreparationAdmission` derives the mask and gradient preparation
  guards at the corresponding parameter values, reusing its existing layout decoder.
- The new endpoints are imported by `Audit.Hoare`.

## Review findings retained

1. **Interface visibility:** private sum-bound AST definitions prevented downstream
   simplification. A public semantic fact in the existing owner is preferable to
   copied syntax or exposing every private definition.
2. **Information loss at a postcondition:** an exponent-only retained-state theorem
   does not by itself preserve future scratch/record initialization. The required
   ownership and positivity steps are now explicit and checked.
3. **Basis-only measurement facts require a lifting rule:** coherent inputs cannot
   be handled by pretending a basis row specifies a unitary channel. The maintained
   measurement rule uses positivity, command well-formedness, locality and the
   deterministic basis rows; the new proof consumes that rule.
4. **Record coordinates:** the program passes a physical record wire; a second
   rebasing by the spec reader would read the wrong band. `measurementCtx` has
   reader base zero, and its physical index is obtained from the parsed call.
5. **Natural subtraction in source expressions:** the source's flattened record
   offset and the resource expression have different subtraction grouping. Their
   equality uses the existing `k + 1 ≤ 2^k` fact before reassociation. Blind ring
   normalization of truncated subtraction would be invalid.
6. **Dependent matrix dimensions:** the caller-renamed value map has definitionally
   equal dimensions but needs an explicit matrix type at multiplication boundaries.
   The new proofs retain those annotations rather than duplicate vector definitions.
7. **Status accounting:** neither stage counts nor accepted helper theorems imply
   recursive gadget closure. Both full-chain flags and the half-implementation flag
   remain false in the validation record.

## Validation

`lake build FormalRV.Audit.Hoare` completed with exit 0, **4,215 jobs**.
Log: `terminal-handoff-aggregate-build.log`.

All newly introduced theorem gates accept only the standard Lean axioms. The
source-bound measured-prefix dependency gate consumes `hprep`, `hmod`, `hiqft`,
and `hmeas`. The new files contain no `sorry`, custom `axiom` or `native_decide`.
Neither canonical `.prog` was edited in this continuation. No `.qppm` or `.sysprog`
was touched. Source hashes are recorded in `TerminalHandoffValidation.json`.

## Next concrete work

1. Carry the remaining CainXu scratch cells through terminal measurement and final
   work readout, using the same support and locality rules, and identify the complete
   parsed top `ensures`.
2. Decode CainXu's factor roots, prime tests, finite period guard and padding budget
   into the existing numeric success theorem. Reuse GE's number-theory decoder by
   extracting narrow field-level helpers; preserve its existing public statements.
   Do not assume the final success probability.
3. Translate the actual named record event and assemble all eight parsed stages.
4. Close Gidney2025's arithmetic caller admission and state handoffs. Its top guard
   still lacks the connection to all prime/table and discrete-log instance laws used
   by the arithmetic and final-event claims. Audit these laws before source repairs;
   do not make a false or vacuous claim pass by assuming an entire outcome.
5. After the outcome dependencies are complete, discharge and inventory actual
   gadget implementations through the shared path, including recursive children.
