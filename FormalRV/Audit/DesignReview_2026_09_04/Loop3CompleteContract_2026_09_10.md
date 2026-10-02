# Complete third-loop source contract

**Validation passed:** direct check **4,045 jobs, exit 0**; aggregate
**Audit.Hoare 4,577 jobs, exit 0**. Clean-proof and dependency gates pass,
including all 15 required references and both forbidden-path exclusions.
All **104 selected frozen inputs** match. Canonical source bytes are
unchanged from the preceding 36-reader refresh. Logs and hashes are recorded in
`loop3-complete-validation-status.json`, `loop3-complete-validation-inputs.json`
and [FullChainValidation.json](FullChainValidation.json). The preceding checkpoint
is [the inner invariant](Loop3InnerInvariant_2026_09_10.md).

## Verified endpoint and exact scope

The target is `gLoop3` in `Gidney2025/Gidney2025.prog`.
`HoareLoop3Contract.parsed_contract` binds the source row to the complete parsed
gadget body and proves its universal `Block` under both source binders, `i` and
`dlog`. Its premises are the context/array interpretation; its guarded rows use
the actual parsed `requires`. No callee correctness, loop transition, caller
frame, or table handoff is an extra assumption.

The conclusion is the source quantum pre/post contract: the exponent survives,
the residue becomes `powMod(gpAt(i), dlog, pAt(i))`, and the helper value, address
and product bands are zero. This is a basis-support contract over arbitrary
supported matrices and spectators. It does **not** certify relative phases
between distinct `dlog` binder values, the complete resource row, or Gidney's
coherent program outcome. No new basic circuit semantics are introduced.

## Canonical proof chain

1. The existing initialization proof consumes both copy calls and the initial
   lookup, starting from the actual source `assumes` and its table clause.
2. The existing inner `Triple.range` computes a modular product while retaining
   the full exponent, residue, workspace and future records.
3. The actual `accYSwapG` consumes the existing coherent source contract,
   specialized through the shared cell bridge. It exchanges the residue and
   helper value rails and preserves the other caller cells.
4. The actual `mxDescending` consumes its parsed contract. It clears the old
   residue in the helper and advances the local record suffix. The persistent
   suffix already starts at the next outer round's slot.
5. The outer `Triple.range` maintains
   `res(u) = gpAt(i)^(dlog % 2^((u+2)*w3)) % modulus`. The arithmetic step reuses
   the established exponent-window decomposition. `W3a = 2`, with an empty
   outer range, is included.
6. The final `mzDescending` consumes its parsed quantum contract with a fresh
   record band supplied by the outer invariant. The shared cell frame retains
   the exponent, residue and clean workspace.
7. The exact parsed output writer is interpreted through the existing band and
   modular-power evaluators. Both parsed binders are discharged. Lowering
   identifies the full actual source body with the composed command.

## Proof owners

| Module | Responsibility |
| --- | --- |
| `Audit.HoareSwapCells` | Reusable coherent-swap-to-cell adapter, with source guard and footprint derived |
| `HoareLoop3RoundCalls` | Actual swap/readout statements, evaluated arguments, lowering and source contracts |
| `HoareLoop3RoundState` | Reorder the existing state to isolate exchanged value rails; prove bounds and locality |
| `HoareLoop3RoundHandoff` | Swap, reset and complete successor-state handoff, including future records |
| `HoareLoop3OuterInvariant` | Actual outer range lowering, modular-power invariant and complete range proof |
| `HoareMzCells` | Adapt the existing Z-readout support proof to its actual source Block and cell interface |
| `HoareLoop3FinalReadout` | Actual last call, caller-derived record geometry and final output cells |
| `HoareLoop3Output` | Exact source ensures writer and its existing arithmetic interpretation |
| `HoareLoop3Contract` | Complete source-body lowering, sequential proof and both parsed binders |

`HoareOutcomes.mzDescending_lower` now accepts an optional array environment,
defaulting to the former empty environment. The circuit and semantic proof are
unchanged; existing callers retain their previous behavior.

## Review findings

- **A modular product alone was insufficient.** The next outer iteration needs
  the product in the residue register and a zero helper, plus all common rails
  and remaining records. The successor assertion is now reconstructed from the
  two actual cleanup contracts and their proved frames.
- **Record ownership crosses two nested loops.** The inner endpoint has consumed
  its persistent slots but leaves a local readout band. After readout the local
  suffix starts at the next round. After the final round only the final Z-readout
  band is needed. Consumed records are never asserted fresh again.
- **Coherent and support interfaces serve different claims.** A Dirac-amplitude
  instance of the coherent swap row suffices for this fixed-value caller. It
  cannot establish coherence of the entire exponentiation loop. The future
  outcome proof still needs the measured-record phase correlations.
- **The readout lowering was unnecessarily restricted to an empty array
  environment.** Generalizing its existing proof allows the real caller's table
  environment and avoids copying the lowering implementation.
- **The source's final-readout comment is stale.** It says helper zero
  initialization must first be added to `assumes`; the current source already
  includes it. This pass leaves source bytes unchanged. Removing the operation
  would also change its resource accounting and needs a separate source review.
- **Counting must distinguish coverage from use.** This endpoint closes one
  existing gadget's quantum implementation and consume three further direct
  call occurrences (swap, X-readout, final Z-readout). The adapters themselves
  are not additional gadgets. No new source row is added.

## Remaining gaps

- Higher callers must supply the repaired `gLoop3` storage, record and table
  requirements and consume the resulting state.
- Gidney's coherent prime/tail, Fourier readout and final outcome remain open.
- Complete recursive source coverage and contract consumption remain open:
  CainXu has 22 missing source rows, Gidney 5, GE2021 0. Source presence is not an
  implementation count. The global half-gadget target is not established here.

No paper-level bug is established by these interface and composition results.
