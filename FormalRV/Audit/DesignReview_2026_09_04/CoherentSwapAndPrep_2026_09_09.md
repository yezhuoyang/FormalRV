# Coherent swaps and preparation contracts

Scope: canonical CainXu2026 and Gidney2025 `.prog` sources. This continuation
strengthens the two existing swap rows and adds Gidney2025's two preparation rows.
**The final combined targeted validation passed: 3,881 jobs, exit 0.**

## Coherent swaps

The old swap rows quantified two basis words. They proved local support but did
not constrain relative phases between different input pairs. Both rows now use
an amplitude binder over all packed pairs, and explicitly exchange the two words
inside that same coherent sum. The gadget bodies and formal parameters are unchanged.

`Gidney2025/HoareCascadeFamily.lean` adapts the existing parsed coherent cascade
contract to an arbitrary finite family. It uses `collectAmplitude` and
`sum_collectAmplitude` from the existing shared interface. Repeated packed keys
are summed as complex amplitudes, including interference and cancellation.
No injectivity assumption or probability mixture replaces the coherent input.

`Audit/HoareSwapChain.lean` supplies the shared algebra and canonical sequential
chain. Its three intermediate families are `(x,y)`, `(x,y XOR x)`, `(y,y XOR x)`,
and `(y,x)`, with unchanged amplitudes. Reversing the cascade exchanges the physical
band order; both the full vector and retained wire set are proved equal. XOR
cancellation is proved at every occupied family index, under its actual word bound.

`Audit/HoareSwapContracts.lean` owns the two source bindings, numeric interpretation,
source guard, and actual lowering. Each paper supplies its proved cascade row at
all three calls. The dependency gates require the coherent family adapter and
`Triple.seq`. The superseded basis-only swap chain and its one-amplitude adapter
have been removed from this module.

The local marginal contracts do not by themselves establish the surrounding
callers' complete correlated states. In particular, a higher caller involving
entangled additional registers still needs its full state handoff and any required
frame argument. The current chain closes the three calls inside each swap; it does
not close `gUnloop3Round`, multiplication preparation, or the full Gidney2025 outcome.

## Constant preparations

The missing Gidney2025 rows are written for the actual stride-three read register.
`prepConst` specifies XOR by the constant; `prepMaskedP` specifies XOR by the
flag-selected constant and retains the flag. Both are universal local basis-support
contracts, proved by `HoarePrepContracts.lean` from the maintained arithmetic action
and the shared `CellStep`/`Block` interface. They do not yet assert coherence between
different basis binders or close the caller compositions that surround the adder.

Important review findings:

- These preparations toggle bits; they do not overwrite an arbitrary input with a
  constant. A zero-input-only description hides why the second call uncomputes the
  first. The new contracts state the general XOR behavior explicitly.
- The masked flag must be distinct from every target read wire. Same-index or
  width-only admission is insufficient. The source guard states all these exclusions.
- A name such as `prepConst` does not communicate the toggle behavior. Preserve the
  public gadget name but document the behavior in the source contract.
- Empty constant-preparation loops must remain valid. The proof handles width zero
  using the existing skip channel rather than introducing a positive-width guard
  solely to satisfy a stronger gate well-typedness helper.
- Source-row presence, universal implementation, and use by a parent are distinct
  coverage claims. New preparation rows must not be counted as coherent caller closure.
- Source freshness is an expensive and currently manual build boundary. The swap
  refresh reparsed six source-binding modules, with the large Gidney resource
  binding alone taking several minutes. A future build refactor should track source
  hashes as real dependencies and expose one checked binding owner per source;
  duplicating ad hoc parser invocations or accepting stale Lake artifacts would
  make the trusted proof path harder to review. This build refactor is not part of
  the current semantic-contract changes.

## Validation

The first fresh-source swap check passed: `coherent-swap-source-fresh-check.log`,
3,866 jobs, exit 0, including all source binding, axiom and dependency checks.
The final combined check passed **3,881 jobs**, exit 0, in `coherent-swap-prep-check-4.log`. All 15
frozen inputs match `coherent-swap-prep-validation-inputs.json`; the source survey
and parsed circuit-preservation checks passed. The current source inventory is
GE2021: 0 missing rows, CainXu: 23, Gidney2025: 13. No new axioms or sorries
are admitted by the endpoint checks. The full `Audit.Hoare` aggregate was not
rerun. See `coherent-swap-prep-validation-status.json` for exact scope.
