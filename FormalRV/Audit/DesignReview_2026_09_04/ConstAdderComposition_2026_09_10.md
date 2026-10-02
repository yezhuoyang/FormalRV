# Constant-addition contracts and composition — 2026-09-10

The canonical Gidney2025 `.prog` now has proved source rows for `addConstNoCarry`
and `conditionalAddPNC`. Both proofs consume the actual preparation, adder, and
unpreparation source contracts through canonical `Triple.seq`. The intermediate
state handoffs are supplied, including the target, clean carries, clean records
before the adder, and preservation of the separate control flag.

The targeted check passed **3,872 Lean jobs**, exit 0, in
`const-add-chain-check-7.log`. The full **`Audit.Hoare` check passed 4,523 jobs**,
exit 0, in `const-add-final-aggregate-check-2.log`, after refreshing all
33 reachable readers of the Gidney source directory. All **35 selected frozen
inputs** still match. The first aggregate failure and its binding ownership fix
are recorded below and in `FullChainValidation.json`. The reader refresh is
recorded in `const-add-fresh-aggregate-check-1.log`; the final recheck also includes
the explicit empty-outcome column check.

## Exact proof ownership

| File | Responsibility |
| --- | --- |
| `Gidney2025/HoarePrepCallCells.lean` | Instantiates the existing `prepConst` / `prepMaskedP` source Blocks at the caller's current read word and flag; interprets their postconditions; preserves untouched target/carry/record cells using maintained gate actions |
| `Gidney2025/HoareConstAddChain.lean` | One shared three-call chain for both wrappers; uses `HoareAddNoCarry.block` at the prepared addend; supplies both intermediate state handoffs and flag preservation; clears the temporary read rail |
| `Gidney2025/HoareConstAddSource.lean` | Binds the two new rows, derives implementation geometry from their parsed guards, interprets all binders and writers, and supplies the actual parsed wrapper lowerings |
| `Gidney2025/SemanticProof.lean` | Reuses the canonical gadget and numeric definition bindings; retains its existing public names and theorem statements |

The `sequence` dependency gate requires both preparation Blocks, the adder Block,
the frame proof and canonical sequence rule. The endpoint gate additionally
requires both new source rows, guard interpretation and both actual lowerings.
Both gates explicitly exclude `MxLC_addConstNoCarry` and `MxLC_condAddPNC`:
the wrapper implementation is proved by composition here, rather than imported
as a whole-wrapper hypothesis. Existing adder arithmetic and measurement
semantics remain the implementation backbone.

`source_coverage` checks the actual immediate calls and their arities against
the three child source rows, each with both assumes and ensures. This is not a
claim that all deeper arithmetic callers are closed.

## State handoffs

For an unconditional constant `d`, the read rail begins at zero. The first
preparation establishes `d % 2^W`; the adder changes target `x` to
`(x + d) % 2^W`, preserves the read rail and clears the carries; the last
preparation restores the read rail to zero. The controlled case uses `s*p`
with `s < 2`, retaining the flag throughout. The release records are explicitly
clean at entry and are omitted from the final postcondition because they become
mixed.

Both rows quantify over every target word, and the controlled row also quantifies
over both flag values. Their Blocks apply to arbitrary caller matrices satisfying
the stated support assertions. They do not establish relative phases between
different target/flag binders. That stronger coherent interface remains necessary
for the final Gidney outcome.

## Review findings and design decisions

1. **No inferred scratch initialization.** Read and carry rails and the adder's
   complete `W-1` record band are explicit zero inputs. An omitted scratch
   assertion would make the three-call proof unusable for arbitrary callers.
2. **The control must survive the adder.** The controlled source row places the
   flag outside the full data interval and outside the release records, and
   requires it to fit in the physical dimension. Merely separating it from the
   preparation's read wires would not justify preservation across the adder.
   The guard permits the flag on either side of the record band.
3. **Do not require the constant to fit.** Preparation uses only the low `W`
   bits. The proof therefore admits arbitrary natural constants and proves the
   arithmetic postcondition modulo `2^W`; it does not add a needless `d < 2^W`
   or `p < 2^W` assumption. The small admission witnesses deliberately use `5`
   at width `2`, where the constant is larger than the modulus.
4. **Support and coherent correctness differ.** The complete internal support
   chain is proved; the coherent outcome and higher caller state relations are
   still open. A positive row count must not be reported as a phase proof.
5. **Use source contracts in dependency checks.** Repeating the already available
   whole-wrapper mixture argument would not demonstrate consumption of child
   source rows. The new proof gates explicitly enforce this distinction.
6. **Fuel normalization is an interface detail.** At zero auxiliary fuel,
   `0 + (W+1)` is propositionally equal to `W+1` but does not always reduce
   definitionally. Explicit normalization prevents expensive elaboration failures.
   Numeric binder bounds use the shared `valN_*` lemmas instead of broad coercion
   simplification.
7. **Keep modular arithmetic in `Nat` before casting.** A bare complex type
   annotation around an arithmetic expression can select complex operations
   instead of a cast of the intended natural result. The value theorem now
   explicitly types the modular result as `Nat` before casting it to `ℂ`.
8. **A source file needs one binding owner.** The first ordinary aggregate failed
   in `HoareCascadeContract.operand_values`: its semantic definition environment
   differed from the resource/arithmetic environment. A diagnostic comparison
   found that the cached `SemanticProof.gDefs` lacked `relV`, `vMLast`, `vMInt`,
   `vMFirst`, and `vRevSeg`; these had been added in the previous continuation.
   `SemanticProof` now aliases the canonical `ResourceProof.gGadgets` and `gDefs`
   instead of separately parsing them. The import graph check excludes a cycle.
   Comparing dependency closures shows that the binding module itself is the
   only added local dependency of `SemanticProof`; its other prerequisites were
   already reachable. The audit's compilation/locality dependencies come from
   the existing prime-exit handoff, rather than this ownership fix.
   Existing names and semantic statements are retained. This removes two duplicate
   IO readers and gives their consumers an ordinary Lean dependency on one owner.
   External `.prog` reads still require the source-refresh build script.
   The refreshed `HoareCascadeContract` subsequently passed its clean-proof and
   dependency gates; no change to its theorem statements or proof body was needed.
9. **Pin all source columns that the adapter claims to cover.** The exact
   assertion pins already check that both writers have no classical clauses or
   ignored error fields. The parsed endpoint now also returns a proof that the
   outcome column is `none`, and its dependency gate requires that pin. A future
   probability claim must therefore trigger a proof update; it cannot be silently
   ignored by the existing state-only Block adapter. These rows still do not
   establish the relative phases required by higher coherent callers.

No program/gadget body, numeric definition, grammar, QPPM file, compiler file, or
basic semantic definition was edited in this continuation. These are repository
contract and proof-interface improvements, not evidence of a published algorithm
being incorrect.

The checked parser confirms unchanged gadgets, programs and numeric definitions
in `const-add-source-preservation.log`. A separate comparison confirms that every
previous active source line, including all existing spec rows, is unchanged after
removing just the two new spec blocks and comments. The validation freeze includes
the canonical binding ownership repair as well as the new contracts.

## Remaining work

The checked source inventory is GE2021 **33 / 0**, CainXu **50 / 22**, and
Gidney2025 **50 / 7** (reachable gadgets / missing source rows). The remaining
Gidney source holes are `gQftStage`, `gUnloop3Rounds`, `gidneyModAddSub`,
`gidneyModAddBackRec`, `gUnloop3Round`, `gUnloop3HalfA`, and `gUnloop3HalfB`.

The new wrappers have complete internal support handoffs. Their higher callers,
remaining recursive contracts and coherent phase relations still need discharge.
Gidney2025's full coherent outcome remains unproved, including the documented
tail record/table selection and Fourier/success-bound obligations. CainXu's and
GE2021's earlier canonical endpoints remain subject to their parsed requirements;
complete recursive coverage/use is still a separate obligation.

## Reuse points for the next continuation

- Use `HoareConstAddSource.block` or `parsed`, with `masked = false` for
  `addConstNoCarry` and `true` for `conditionalAddPNC`. The shared chain already
  derives the prepared addend bound, target update, scratch restoration and flag
  frame. Do not reprove these by expanding the wrapper or importing its old
  whole-wrapper mixture theorem.
- `gidneyModAddSub` is a one-call wrapper around `gidneyAddNoCarry(bits+1, cb)`.
  Its missing source row should reuse `HoareAddNoCarry.block`, derive that child's
  guard at the actual call, and bind the wrapper lowering. It needs no new adder
  semantics. A source-coverage check alone would not close this obligation.
- `gidneyModAddBackRec` can consume the new controlled-addition support contract.
  Its persistent measurement record at `cb+rOff` still needs an explicit input
  condition and a proved postcondition. Its higher coherent caller also needs
  the measured record/data phase relation; support cleanup does not supply it.
- For coherent arithmetic callers, first write the required amplitude/record
  relation in the source row, then use the existing pair or family channel
  lemmas. The new universal basis binders do not determine off-diagonal matrix
  terms between different words or flags. Do not infer coherence from the word
  "universal" in the Block theorem.
