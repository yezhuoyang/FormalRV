# Fourth-loop lookup repair and inline add-back

Historical lookup-repair checkpoint. The lookup evaluator and regression are now validated in the modular checkpoint; see [the current notes](FourthLoopModular_2026_09_11.md).
The prior 4,583-job arithmetic checkpoint records the previous source bytes.

## Certified transcription error and repair

The old `lookup4Val` summed separately reduced and truncated bit contributions.
The cached author implementation computes the whole window first, then reduces
modulo the CRT period product and factorization modulus, then truncates.
Truncation and these reductions do not distribute over the bit sum.

Lean certified the old parsed source at width 2, prime index 0, window index 1,
address 3: it returned **326302**. Whole-window truncation returns **326301**.
`loop4-lookup-old-counterexample.json` records the successful check against source
SHA-256 `350DE115CE995570E0D2A6DCE29E0EDE5AC08D5B93FD7725A121C7FDDE3186B9`.

The `.prog` now defines the whole-window positive contribution directly. The
unused `lk4` recurrence and its obsolete bitwise evaluator proofs were removed.
The maintained `HoareContributionValues.lookup4_app_value` feeds the existing
window, prime-prefix and accumulator evaluator proofs. `HoareContributionBounds`
still proves the uniform bound, including exhausted-fuel behavior. These are
proofs about the existing expression evaluator, with no new semantics.

Only the lookup definitions and adjacent explanatory comments changed in
`Gidney2025.prog`; all gadget bodies and spec rows are byte-preserved.
`loop4-lookup-source-preservation.json` records exact reversal and the new hash
`B2E892B41A76336F011B0A1D8294AA53FE2A4D58AB3D5BAC9B5781C3366E55EE`.

`HoareLookup4Regression.parsed_value` pins **326301** to the corrected parsed
definition at every sufficient fuel. It also proves the bitwise expression
differs and the author's negative table value is **403994** modulo **730295**.
The modular inverse certificate uses mathlib's proof-producing modular-power
routine and passes the clean-proof verifier; it does not use `native_decide`.
The direct combined check is recorded in `loop4-lookup-direct-check.json`.

## Actual inline fixup

`HoareLoop4AdderReadout.fixup_source_shape` selects the actual five statements:
copy the wrap bit, call `conditionalAddPNC` at the source offset, apply H, measure
the flag, and reset it from its persistent record. `fixup_lower` identifies their
command with the existing placed add-back command, retaining absolute records.
Its isolated check uses the exact current declarations and existing primitives.

`parsed_pair_fixup` is intended to consume that existing child chain after the
proved arithmetic/readout precondition handoff. The shared arithmetic lemma
`HoareModAddBackChain.result_encoded_subtraction` checks the intended addition:
if the contribution is `x`, its subtraction operand is zero when `x=0`, otherwise
`2^(f+1)-trunc+x`. Under `acc+x<trunc≤2^f`, subtraction plus fixup yields `acc+x`.
The caller derives this budget from the actual parsed source lookup and guard.
The complete caller checks remain pending in the aggregate.

The preceding ANF lookup still needs to establish this encoded word. This has
not been replaced by a correctness assumption or counted as a complete gadget
implementation. Later comparison, phase correction, release, and preservation
of all caller registers still need composition.

## Additional specification and documentation gaps

The current source uses a no-wrap accumulator budget. At the modulus determined
by its lookup constants, `765770679491 >> 20 = 730295`, the loop requirement
`acc0 + W4*730294 < trunc` excludes every `W4≥2`; the step requirement forces
`acc=0`. New admission checks record these consequences. Thus the existing
nine-window satisfiability witness, which uses a larger independent `trunc`, is
not evidence that the author's parameter configuration satisfies these guards.

The author's implementation explicitly accumulates modulo `truncated_modulus`.
A complete paper-level correspondence needs modular accumulator specifications,
their invariant and coherent outcome argument; stronger no-wrap assumptions
must not be presented as a proof for the author's general configuration.
This gap belongs to the formal source specification, not a demonstrated bug in
the author's algorithm. The no-wrap requirements have not yet been changed.

The cached author code also has a sign documentation discrepancy:
`src/facto/algorithm/prep/_precompute_table4.py` stores the modular negative,
`_execution_config.py` returns and serializes that table directly, but its
`table4.dat` documentation describes the positive contribution. The executed
loop subtracts the stored negative, so the implementation establishes which
sign the circuit proof must use. No author-code files were modified.

## Remaining objective and validation

No new source row or complete standalone gadget implementation is counted.
The fresh checked-parser inventory remains Gidney 50 reachable / 5 missing,
CainXu 50 / 22, GE2021 33 / 0. The full Gidney coherent outcome and complete
recursive contract coverage/use remain open.

The current refresh is `loop4-lookup-source-refresh-1.log`. The successful parser
survey is `loop4-lookup-source-survey.json`, equal to the maintained inventory.
Do not report the previous aggregate pass as validating this source revision.
