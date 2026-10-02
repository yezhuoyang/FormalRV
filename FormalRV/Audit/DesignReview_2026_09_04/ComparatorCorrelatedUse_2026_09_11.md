# Comparator contract use with correlated inputs (2026-09-11)

**The actual fourth-loop comparator call now has a contract-derived rule that preserves
spectator cross terms. Audit.Hoare passes 4,607 jobs, exit 0, with 1,182 frozen inputs.**
The source contract is consumed by the proof; no comparator-correctness hypothesis remains
at this boundary. Establishing the incoming representation from the preceding lookup and
composing the surrounding conditional are still open.

Evidence: `tmp/comparator-correlated-use-validation.json`,
`tmp/comparator-correlated-use-inputs.json`, `tmp/comparator-correlated-use-aggregate.log`.
The four new modules pass 22 clean-proof checks and 9
dependency gates. Every frozen input hash and the complete import closure match after the build.
All five canonical `.prog` hashes are unchanged, so the prior 37-reader source refresh applies.
The focused fourth-loop target also passes 4,027 jobs. No `.qppm` or compiler files were changed.

## The interface gap and its resolution

The comparator's coherent source assertion fixes its owned marginal to a pure ket density.
A lookup can correlate the operand with its address, which lies outside the comparator's owned
wires. The operand marginal may then be mixed. A direct application of the source Block at one
amplitude table is not a valid proof of the joint state transformation. Fresh carries and records
alone do not establish that pure-state precondition.

The new rule uses the source Block at every amplitude table and derives its off-diagonal action
by polarization. It first obtains the equation for independent ket and bra amplitudes. It then
removes resets of untouched, initially zero spectators from the source marginal equation.
Finally, the maintained two-sided locality theorem commutes arbitrary spectator operator
products through the actual command and its remaining record resets. Linearity extends these
equations to finite sums, retaining cross terms between different spectator assignments.

This is a theorem about the existing channel and assertion meanings, not a new semantics or
an assumption that coherent input is a diagonal mixture.

## Checked implementation

- `QParamSpec/Hoare/CoherentPairs.lean` contains the shared polarization identity and
  `BlockAt.pair_of_linear_kets`. The latter consumes actual parsed assumes/ensures, checks
  their vector interpretations against linear maps, and checks the fixed postcondition
  discard set. The identity was moved from GE2021's private segmented-lookup proof; that
  existing proof now imports and reuses it. There is no parallel copy.
- `QParamSpec/Hoare/CoherentFrame.lean` proves that already-fixed spectator resets can be
  omitted and that independent finite products of spectator pads pass through the channel.
  The proof reuses `ComAvoids`, `c_eval_pad_two_sided_of_avoids`, `resetChain` and `forgetRest`.
  Neither product is required to be unitary, diagonal, or equal to the other.
- `Gidney2025/HoareCompareCoherentUse.lean` packages the vector already computed by the
  maintained source-writer proof as a linear amplitude map. `pair_of_source_rows` consumes
  only supplied parsed Blocks: its dependency gate explicitly excludes the comparator's
  raw channel and raw coherent-family theorem. The actual `source_pair` supplies those
  Blocks using the maintained implementation proof. `retained_pair`, `framed_pair` and
  `framed_sum` preserve the spectator subsystem while forgetting fresh comparator records.
  `released_mem` proves that the computed discard set is exactly `[cb, cb+n)`.
- `Gidney2025/HoareLoop4CompareCoherent.lean` binds the finite-sum rule to the actual extracted
  and shifted fourth-loop call, including its successful lowering. Width, placement and
  record-capacity conditions follow from the parsed parent requires. The gate requires the
  actual lowering, parent guard, source Block, polarization and spectator-frame dependencies.

## Review findings and restrictions to preserve

1. **Basis support is insufficient for this caller.** It cannot establish the comparator's
   phase relation across different operand and address labels. The new interface retains
   independent bra/ket tables and spectator products instead of equating marginals separately.
2. **The discard set is part of the proof contract.** Using the source postcondition's whole
   complement after attaching spectator operators would erase the correlations being proved.
   The reset-filter lemma removes only resets proved to fix the prepared pair; locality then
   keeps the spectator subsystem. The exact remaining record interval is independently checked.
3. **Polarization needs genuine amplitude quantification.** Its four instances include the
   sum of two amplitude tables and a complex-weighted sum. Both source ket interpretations
   must be linear. A source guard that admitted only selected or normalized tables would need
   a separate justification before using this rule. The comparator's guards are independent
   of amplitudes and already supplied for every table.
4. **A raw implementation theorem is not a source-contract application.** The extraction
   theorem has only source Blocks as its implementation premise. Its dependency gate prevents
   silently replacing the row with the stronger raw comparator channel. The concrete endpoint
   supplies these Blocks with the existing implementation, so the dependency remains explicit.
5. **Representation and execution remain separate.** The new endpoint accepts finite sums of
   framed source pairs. No theorem here claims that the preceding lookup has already produced
   this representation, or that the record-controlled branch necessarily executes. A generic
   completeness theorem for all clean matrices is also not claimed.
6. **Reuse the maintained algebra.** The former private GE polarization lemma is shared now;
   the Kraus and reset locality infrastructure is reused. No new evaluator, quantum primitive,
   parser, source-language feature, axiom, admitted proof, or independent comparator proof was
   introduced. This continuation does not establish a new bug in the published paper.
7. **The parent source rows still need a phase-bearing contract.** In the canonical source,
   `gLoop4Step` (line 1208) and `gLoop4` (line 1251) quantify individual accumulator/residue
   values and use bare basis writers. They do not quantify a coherent amplitude table like
   `gidneyCompare` does at line 2182. Closing these existing parent basis rows cannot by itself
   establish their action on coherent superpositions of accumulator/residue values. The full
   outcome path must expose the needed coherent parent obligations in `.prog`, using the
   existing language, and prove them; they must not be silently added only to a Lean endpoint.

## Remaining work

The next concrete handoff is to express the preceding lookup's joint address/operand state,
including prior measurement records, as the framed source pairs accepted by the new comparator
rule, and prove that equality. Then compose the comparator, X-readout, phase corrections and
record conditional using the canonical Hoare rules. The marginal composition must also prove
that subsequent commands do not read the discarded comparator records; reuse the maintained
`Triple.of_marginal_row` and locality rules rather than assuming an exact whole-state output.
Full fourth-step/loop composition and the
reverse `gUnloop3Step` comparator caller remain open.

Full recursive source-contract coverage and use and Gidney2025's coherent outcome are still
unfinished. Missing source rows remain Gidney2025 5, CainXu2026 21, GE2021 0. These are source-row
presence counts, not counts of all unproved implementations or caller applications. No new
complete gadget is counted here, and the half-of-actual-gadgets goal has not been re-audited.
The aggregate continues to check the existing CainXu and GE2021 canonical program endpoints.
