# GE segmented QROM bridge

The source's `segWord` is now connected to the existing QROM matrix/channel proof.
The work is in `Audit/GidneyEkera2021/HoareSegCoh.lean`. It uses the original
`segChan_run_gen`, `leafMatG`, `leafComG`, `xorBand`, `ctlMat`, `wordMap`, and
source-call lowering. No interpreter or replacement channel was introduced.

## What was proved

- `segWord_definition` pins the actual parsed arithmetic definition.
- `segWord_value` evaluates that definition at an arbitrary context, from the
  five natural-valued parameter lookups and positive segment length. It reuses
  the existing `valN_*`, `evalF_sum_nat`, and `bit_value_gen` rules.
- `encoded_testBit`, `encoded_bit_at`, and `encoded_bit_off` establish the
  sparse integer encoding, including zero holes. The proof uses the existing
  `add_two_pow_eq_xor` theorem: injectivity prevents a carry at each inserted bit.
- `encoded_xor` and `encoded_low` show that encoding commutes with XOR and
  discards exactly the bits above the logical word width.
- `leafMatG_basis_segmented` handles the actual segmented target addresses. It
  does not assume that the segmented map is a straight or uniformly strided map.
- `leafMatG_is_encoded_ctlMat` identifies the existing leaf matrix with the
  existing controlled contiguous XOR map of the encoded integer.
- `segmented_channel` instantiates the existing recursive measured-QROM proof
  at that encoded word. It allows the target region before the address workspace.
  Its vector is an arbitrary coherent superposition, with explicit clean
  ancilla and record projectors.
- `parsed_call_channel` identifies this result with the actual source call at
  fuel `6*d+8`. The caller's array environment is threaded through the whole
  elaboration and lowering, including the table offset and table base.
- `parsed_call_eval` is the common source transport used by the specializations.
  It proves groundness at that fuel, then uses the existing `elab_ge_of_ground`
  theorem for every larger circuit fuel. Repeated source-lowering proofs were
  replaced by calls to this one theorem.

## Zero-table specialization

The source permits a table of all zero words. That is a mathematically meaningful
case for a whole-program counterexample to an overly broad success specification.

`zero_leaf_eval` proves that every zero-table leaf is the identity on every input
matrix. `zero_table_channel` and `parsed_call_zero_table` then show that the
recursive measured circuit leaves all data amplitudes unchanged and produces
only its independent uniform record mixture. This statement needs no target-map
injectivity or target-region bound, since no leaf gate is emitted. It retains all
address, ancilla, control, record, and fresh-record assumptions required by the
existing recursion proof.

`parsed_call_zero_table_sum` gives the finite-mixture form requested by the
whole-program lane. It permits arbitrary complex coefficients and proves the
same identity for `sum_i alpha_i * |v_i><v_i|`, with each component's new ancilla
and record bands clean. Its proof uses the existing linear channel and `mix`
rules; it does not assume positivity or normalized coefficients.

`parsed_call_zero_table_XCov` frames a previous record wire through the actual
source call when it lies above the control, within the dimension, and outside
the current record band. `parsed_call_zero_table_old_records` lifts the result
to an arbitrary list of such previous records, using the existing `cEval_mix`
theorem. This keeps earlier measurements available for the next program step
without re-expanding their branches.

`zero_table_pair` obtains the full off-diagonal matrix action by polarization of
the already proved coherent-vector channel. `parsed_call_zero_table_pair` binds
it to the source at any fuel at least `6*d+8`. The strongest endpoint is
`parsed_call_zero_table_on_cells`: for an arbitrary density matrix supported on
clean ancilla and fresh-record cells, the actual call returns the existing
uniform record mixture of that same matrix. Other wires may contain arbitrary
coherences or earlier measurement history. The proof reuses the new canonical
`Hoare.eval_eq_of_pair_on_cells` in `Hoare/PairSupport.lean`; that adapter uses
the existing `expand_outerOf` and `entries_of_stab`, and accepts a linear target
map. There is no new channel evaluator or assumption of diagonal input states.

These lemmas are intended for the actual source-level program proof/counterexample
being developed in parallel. The pure vectors may already include arbitrary
coherence in other work or record wires. Freshness is still a caller obligation.

## Concrete source admissibility

`ZeroTableWitness.lean` supplies a single environment for the program and its
parsed specification. It uses `N = Ninv = 15`, `bits = cm = gSep = pieceLen = 4`,
`wExp = wMul = W = 1`, and six multiplication windows. The root parameters are
`ehD = 8`, `ehM = 4`, and `ehL = 1`; the required roots are 5 and 3. The circuit
width is 72 and its 207 record slots end exactly at dimension 279. The lookup
and phase arrays are both zero. The file evaluates the actual `geTopReq.requires`
and exposes its full `SpecBlock.pre`, rather than restating those requirements
as a handwritten predicate. All three checks passed.

This admissible point and the individual channel identities are ingredients for
the separate whole-program investigation. They do not alone certify a final
program counterexample or a Shor success bound.

## Dependency design issue

`Semantic/SegCohTransport.lean` imports all of `Examples/Lookup/Rows` for only its
final `geSeg_straight_prepared` specialization. The source transport preceding
that theorem needs only `SegCohShared`, `SegCohLowering`, and `SegCohAssemble`.
This couples the corrected segmented semantics to the old straight-layout row
closure. An unavailable `SegCohInclusion` object consequently prevented checking
the new bridge although its required channel dependencies had already built.
A repository search found no consumer of `geSeg_straight_prepared` outside its
declaration. It is a candidate for deletion or isolation in an optional module;
this pass did not edit that shared transport file.

The suffix had a separate dependency problem: `HoareProgram` imported the full
IQFT proof only to access the draft bindings. This was repaired in
`HoareBindings.lean`, which owns `draftGadgets`, `draftRead`, `draftDefs`, and the
definition/gadget equality pins. It imports only the canonical resource binding
module and retains the old namespace for compatibility. `HoareProgram` now
imports this light owner. State/resource pins comparing against the existing
`geIQRReq` remain beside that heavy IQFT proof. The new binding module's two
proof gates passed directly.

## Measurement suffix follow-up

`ZeroTableOutcome.lean` connects the actual two final draft calls to the shared
N15 environment. Its input cells require zero exponent wires `[59,65)` and zero
exponent-measurement records `[264,270)`. Work data, copy targets, older records,
and terminal work-readout slots can be arbitrary. The proof uses the canonical
`emLoop_zero_input` and `roLoop_frame`; it does not replace the measured channel
with a diagonal-state approximation. The new zero first-word support theorem
passed the initial joint check.

The checked event endpoint extracts the actual parsed `outcomes` predicate,
whose first word is the surface band `[192,197)` and whose full event window has
extent 198. An accepted reading is orthogonal to any matrix supported on zero
physical first-word cells `[264,269)`. This is proved using the existing band
projector basis action and cell projector action. All ten proof gates passed a
direct Lean file check with no warnings or errors. `suffix_event_mass_zero`
proves that the exact source event has mass zero; `suffix_not_outcomes` refutes
the actual parsed lower bound of `1/8` for every matrix satisfying the suffix
input cells. This is a suffix theorem. The whole program prefix must still
establish the stated input cells before it gives a full-program counterexample.

## Actual zero-table modular-exponentiation loop

`ZeroTableLoop.lean` retains the parsed structure: six multiplications, two
passes per multiplication, and four loaded lookup/add cells per pass. Its
source call uses the shared N15 dimensions and literal parameters. The exact
channel invariant is a record mixture of the initial matrix, scaled by
`(1/16)^i`, together with clean persistent work cells and all as-yet-unused
records. Each step consumes precisely the four records beginning at `72+4*i`.
The 48th step therefore leaves the final measurement region `[264,279)` clean.

Composition uses the canonical `Hoare.Triple.range` and `Hoare.Triple.seq` rules
and the checked loaded-cell channel; it does not introduce another interpreter
or replace coherent states by diagonal distributions. Source elaboration and
lowering environments are kept separate because the nested `m` and `k` binders
are present during elaboration but absent at the caller's lowering boundary.
The exact lowering adapter belongs beside the loaded-cell source proof.

All nineteen gates passed the final direct file check with no warnings or
errors, including the exact channel, canonical Hoare loop invariant, three
source shape equations, and three lowering theorems. The parent's ordinary
assembly build independently passed all nineteen gates. The interfaces are
`command_lower F env venv` at source fuel `F+50` and `command_eval F env ρ hρ`,
returning the exact record mixture and final clean-cell support. Direct evidence
is recorded in `ge-zero-loop-direct-final.log`; ordinary build evidence is in
`success-final-assembly-build.log`. All proof axioms are the standard
`propext`, `Quot.sound`, and `Classical.choice` only.

The source-normalization problem was excessive unfolding across a checked call
boundary. Broad `rfl'` attempted to reduce full circuits because arithmetic such
as `0 + (m+pass)%2*9` is propositionally, rather than definitionally, normalized.
The corrected proof uses existing `unrollAsc_congr`, sequential congruence, and
`elab_call_idM`. The callee body stays abstract while the source argument list is
normalized. A small explicit intermediate list pins the actual sixteen values;
kernel reduction establishes the source-to-list equation and ordinary `simp`
establishes the arithmetic normalization. No quantum command is re-expanded.

## Remaining prepared-row endpoint

The general parsed `PreparedAt` row is not yet claimed. Its exact remaining work is:

1. Evaluate the `ensures` expression
   `segWord(W, xorLow(W, y, u*T[tOff+base+k]), posStride, segLen, segStride)`.
   Reuse the existing recursive `xorLow_body` proof by definition-environment
   congruence on the closed names `xorLow` and `bit`, then the new sparse encoding
   lemmas. Do not re-prove recursive XOR arithmetic.
2. Normalize the actual four-band writers to the existing
   `SegCohGenLayout.gBasisAt` form at width `segExtent` and encoded word value.
   `gBasisAt` itself is independent of geometric ordering. Its old source-specific
   read lemmas assume targets follow ancillas, so those assumptions cannot be
   imported unchanged into the actual GE caller.
3. Establish the pre-vector's ancilla/record support and prove that the channel
   realiser maps it to the parsed post-vector. The new channel already handles
   the quantum recursion and measurement, including coherence.
4. Apply `ListDriver.satisfiesKetStab_of_branches` with the source's four named
   bands disjoint from the record band. Do not replace band stabilization by full
   state equality: measured record wires are a mixture.

There is also a specification-evaluation fuel requirement. `xorLow` recurses in
`W`; the new enclosing `segWord` call consumes another fuel step. A theorem fixed
at fuel 64 therefore needs a word-width bound, while a theorem for cryptographic
widths must choose adequate specification fuel. A circuit-fuel bound does not
automatically provide a specification-fuel bound.

## Validation

All 21 `HoareSegCoh` proof checks passed against the original source imports, with
no warnings or errors. The new canonical `eval_eq_of_pair_on_cells` helper also
passed. Since its existing object file predated the edit, the exact helper source
and exact `HoareSegCoh` source were checked together through Lean stdin, for 22
accepted gates. `PairSupport.lean` independently passed a direct file check with
all five of its gates. The ordinary aggregate build remains the parent task's
responsibility; no object files were written manually.

The N15 witness passed its direct file check with all three gates and no warnings
or errors. It proves the actual record origin, complete parsed `requires`, and
complete `SpecBlock.pre`. The root arithmetic reuses `Nat.sqrt_eq`; all floor
division is evaluated through the existing `Int.fdiv` definition.

The new `HoareBindings` module passed both gates directly. `HoareProgram` passed
all five gates after importing that lighter binding owner. `ZeroTableOutcome`
passed all ten gates directly, including the source lowering, parsed predicate
and width pins, Born event mass, and failed parsed outcomes assertion. The mass
proof does not assume a probability statement or normalize an astronomical
matrix: it uses the existing projector action symbolically.

## Final assembly review

Read-only review of `ZeroTableCounterexample`, `ZeroTableConclusion`, their
preparation and outcome owners, and the parsed bindings found no unsupported
probability premise or mismatched source environment. `parsed_counterexample`
explicitly names the requested draft's parsed gadget environment and program.
Its assumptions are discharged: all numeric `requires` clauses hold at the
shared N15 environment, the input is exactly the parsed all-zero preparation,
and its trace is one. Nat-valued circuit arrays and complex-valued specification
arrays both denote the same two zero tables.

The actual prefix supplies the loop's clean workspace. All 48 loop steps are
composed through the existing Hoare rules and yield record flips only in
`[72,264)`. The conclusion proof moves these disjoint flips through the exponent
Hadamards and applies the proved inverse-QFT action, preserving the unused final
measurement records. The actual final measurement/readout suffix forces the
first event word to zero. The parsed success predicate explicitly excludes
that value, and its probability comparison uses real `1/8`, not an integer
truncation. Although this non-implication source has a trivially true
`requires.guard` inside the legacy `specOutcomesOf` wrapper, the final theorem
also proves its entire `requires` independently; the refutation is not relying
on a missing precondition.

The precise claim is a counterexample to the current source contract, which
admits zero lookup and phase tables without requiring their intended modular
arithmetic relation. It is not a refutation of the published Shor/Ekerå–Håstad
algorithm with correctly encoded arithmetic, and it does not claim that every
possible classical factor-recovery event has probability zero. It proves zero
mass for the particular event actually written in this `.prog` file and
therefore disproves that file's stated outcome lower bound.
