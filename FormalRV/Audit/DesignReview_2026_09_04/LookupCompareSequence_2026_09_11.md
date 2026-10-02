# Coherent lookup-to-comparator composition (2026-09-11)

**The adjacent lookup and comparator inside the actual fourth-loop branch now compose
through canonical `Triple.seq`, consuming both parsed `.prog` gadget contracts.**
The comparator's input is derived from the lookup output and its preserved frame. It is
not an independent comparator-correctness or state-handoff assumption.

`Audit.Hoare` passes **4,612 jobs**, exit 0, with **1,187 frozen inputs** and exact import
closure matching. The five new modules and updated comparator caller pass
39 clean-proof checks and 15 dependency gates. The validator
checks every named gate, all frozen hashes, and successful aggregate completion.
Evidence: `tmp/lookup-compare-sequence-validation.json`,
`tmp/lookup-compare-sequence-inputs.json`, `tmp/lookup-compare-sequence-aggregate.log`.

All five canonical `.prog` hashes match the preceding checkpoint, so its 37-reader refresh
remains applicable. No `.qppm`, compiler, grammar or circuit-body changes were needed.
The existing CainXu and GE2021 canonical semantic endpoints remain in the aggregate check.

## Exact result and boundary

`HoareLoop4LookupCompare.parsed_sequence` extracts the two consecutive statements from
the parsed fourth-loop body. `source_shape` checks their identity, and `lower` checks their
elaboration at a common fuel and actual caller placement. The endpoint derives geometry
from `gLoop4Step.requires`, binds the caller array to the source `Tanf`, and proves a triple
from an arbitrary admitted coherent family to the same family after lookup and comparison
phase, modulo the two gadgets' released records.

The incoming family may correlate its address, target word, residue and spectator wires.
It supplies the lookup's clean input assignment and the actual existing caller frame for
each label. Amplitudes are arbitrary complex values; labels need not map injectively to
basis states. The lookup writes the source ANF/XOR result into the read operand. The
comparator contributes its proved carry-comparison phase for that result and the retained
target operand. Every cross term between different labels is preserved.

This closes this **two-call coherent handoff**, not the entire fourth-loop conditional.
The preceding arithmetic prefix still needs to establish the admitted coherent family;
its existing cell-support theorem alone is insufficient. The branch's record predicate,
subsequent X-readout, phase corrections, releases and uncopy are outside this theorem.
No result here assumes that the conditional always executes.

## Proof path

1. `QParamSpec/Hoare/BasisSpectator.lean` constructs every basis spectator assignment using
   products of the existing padded X matrices. Independent bra and ket products are allowed.
   `adjointFactors_prod` reuses mathlib's matrix product-adjoint theorem. This discharges the
   representation witness previously demanded from callers; it adds no quantum semantics.
2. `Gidney2025/HoareCompareInput.lean` uses the previous polarization and spectator-frame
   rules to derive comparator action for arbitrary admitted basis pairs and coherent families
   **from `HoareCompareContract.block_at`**. Carries, flag and fresh records remain explicit.
3. `HoareLookupCoherentUse.lean` checks the linear interpretation of the actual lookup source
   ket, then consumes its Blocks at independent amplitude tables through the shared
   `BlockAt.pair_of_linear_kets`. Its contract-only extraction gate excludes the raw lookup
   channel theorem. The concrete result supplies the Blocks with the maintained lookup proof.
   Initially zero, untouched spectators are removed from the discard set before framing.
4. `HoareLookupInput.lean` constructs arbitrary spectator assignments for the lookup and
   lifts its parsed contract to full basis pairs and coherent families. `restore` is a basis
   description using the existing source writer on owned wires and the caller assignment
   elsewhere; it is not another circuit evaluator. Dirac amplitudes use the actual source
   packed index and the existing checked injectivity lemma.
5. `HoareLoop4LookupCompare.comparator_input` proves the lookup output has the comparator's
   read word, retained target word, zero carries, zero flag and all fresh comparator records.
   `frame_preserved` and the maintained frame-disjointness theorem retain spectators.
6. `lookup_released_bounds` proves all lookup-discarded wires lie in its fresh record interval.
   `comparator_avoids_lookup_records` proves the actual comparator avoids them. The shared
   reset commutation and absorption rules establish `comparator_marginal_frame`.
7. `parsed_sequence` applies `Triple.seq` and `Triple.of_marginal_row`. Its dependency gate
   requires both parsed Blocks, the source extraction/lowering, input derivation, old-record
   locality, and the actual parent requirement. The aggregate imports this endpoint.

## Design findings and cleanup

- **Do not replace coherent assertions with cell support when a later gadget observes phase.**
  The previous lookup cell theorem establishes clean wires but does not determine off-diagonal
  terms. The new adapter consumes the original amplitude-quantified source row instead.
- **Do not require a pure marginal of an entangled operand.** An address-controlled lookup
  can leave the comparator operand correlated with its address. Applying a single pure
  operand row directly would be invalid. Polarization plus local spectator extension supplies
  the joint action without this assumption.
- **A marginal source contract does not specify the discarded record distribution.** The old,
  unused `HoareLoop4Compare.parsed_family` wrapper bypassed the source Block and called the raw
  full-channel comparator theorem. It is replaced by explicitly named
  `parsed_family_marginal`, which consumes the source contract. The maintained raw comparator
  theorem is still available in `HoareCompareSweep`; no stronger claim is silently assigned
  the old theorem name. The caller had no downstream users of the removed wrapper.
- **Record locality is a real composition obligation.** Freshness at input does not justify
  forgetting old records before a later command. The new sequence proves avoidance and reset
  absorption. Future readout/conditional proofs must check this separately for their commands.
- **Keep packed source indices and arbitrary spectator labels separate.** Source Dirac
  extraction needs the source address/word packing lemma. The caller family itself does not
  need an injective label map; summing all cross terms handles collisions correctly.
- **Parent source specifications remain too weak to express the final coherent use.**
  `gLoop4Step` and `gLoop4` still use basis writers under fixed value binders. The needed
  amplitude-bearing parent obligations must be explicit in `.prog` using existing syntax.
  The new two-call theorem is an adapter derived from existing coherent child specs; it is
  not a hidden substitute for those missing parent source obligations.
- This continuation identifies and repairs proof-interface gaps. It does not establish a
  new bug in the published Gidney paper or introduce another basic semantic framework.

## Remaining work

Prove the coherent preceding prefix and the enclosing record-controlled branch, then compose
the X-readout and phase correction/release tail. Strengthen and discharge coherent parent
source rows, complete the fourth-loop invariant and reverse `gUnloop3Step` caller, and carry
these results through the higher callers to Gidney2025's full outcome.

Missing source rows remain **Gidney2025 5 / CainXu2026 21 / GE2021 0**. These count absent rows,
not unproved implementations or unconsumed child contracts. Complete recursive coverage/use
remains open. This continuation closes a caller composition, so it counts no newly complete
gadget and does not claim the half-of-actual-gadgets threshold has been re-audited.
