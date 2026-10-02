# Third-loop inner range and caller handoffs

**Validation passed:** direct Lean check **4,029 jobs, exit 0**;
aggregate **Audit.Hoare 4,568 jobs, exit 0**. Clean-proof and dependency gates
passed. All **91 selected frozen inputs** match. Canonical source bytes are
unchanged from the preceding 36-reader refresh. Logs and selected hashes are in
`loop3-invariant-validation-status.json`, `loop3-invariant-validation-inputs.json`,
and [FullChainValidation.json](FullChainValidation.json). The preceding checkpoint
is [initialization](Loop3Initialization_2026_09_10.md).

## Scope and proof path

This continuation targets the actual `for 0 ≤ k < W3b` inside
`Gidney2025/Gidney2025.prog`'s `gLoop3`. It does not edit the source language,
the program, the compiler, or any `.qppm` file.

For an outer index `j = u + 2`, let

```
digit = (dlog / 2^(j*w3)) % 2^w3
factor = gpAt(i)^(digit * 2^(j*w3))
acc(k) = ((res % 2^(k*w3)) * factor) % modulus
```

The inner invariant fixes the whole exponent and residue, keeps the address and
product workspace zero, records the helper's accumulator and clean arithmetic
rails/flag, and owns every still-fresh local record and persistent wrap slot.
Each executed child call transforms `acc(k)` into `acc(k+1)` and supplies the
complete next caller state. At `k = W3b`, the coverage and modulus clauses in
the actual outer requires reduce the accumulator to `res * factor % modulus`.

The proof uses `HoareLoop3StepContract.blockAt` through the explicit-operand
adapter, the existing measured-arithmetic frame, and `Triple.range`. The source
call's arguments, guard and ANF table meaning are derived. The parsed inner range
is lowered to the same range fold; it is not a separately stipulated circuit.
The source initialization also supplies the first inner invariant directly
from the parsed `gLoop3.assumes`.

The main endpoints are `parsed_product` and `parsed_entry` in
[HoareLoop3InnerInvariant.lean](../Gidney2025/Semantic/Loops/Loop3/Composition/HoareLoop3InnerInvariant.lean).
The complete iteration handoff is `parsed_step` in
[HoareLoop3InnerHandoff.lean](../Gidney2025/Semantic/Loops/Loop3/Composition/HoareLoop3InnerHandoff.lean).

## Proof owners

| Module | Responsibility |
| --- | --- |
| `HoareLoop3OperandCall` | Apply the existing source Block at explicit changing operands, independently of ambient free names |
| `HoareLoop3StepFrame` | Lift the existing measured arithmetic frame through both copy pairs and lookup |
| `HoareLoop3InnerState` | Define the complete invariant, prove control-window membership, zero high padding, bounds and consistency |
| `HoareLoop3InnerHandoff` | Partition restored child cells from outside caller cells; consume current records; retain future suffixes; apply the actual source call |
| `HoareLoop3InnerInvariant` | Prove parsed range lowering, accumulator induction, modular product endpoint and source initialization entry |

`HoareLoop3Round.round_arithmetic` is exposed for reuse; its existing statement
and proof are unchanged. There is no new basic circuit or quantum semantic model.

## Review findings

1. **Ambient operand names were a poor iteration interface.** The changing
   operands belong to the invariant, while the context supplies fixed source
   parameters and tables. The new adapter reuses `withInputs` and the existing
   source Block rather than duplicating their semantic proof.
2. **A local output alone cannot justify a loop.** Each step restores only its
   two copied windows and workspace. The whole exponent/residue and high padding
   are reconstructed using the child output plus the proved frame. Consistency
   establishes the bits of restored cells; wire membership alone is insufficient.
3. **Measurements consume freshness.** At `k+1` the local suffix begins one
   `stepSize` later and the persistent suffix begins one slot later. Past
   measured records are omitted. They are never asserted to have become zero.
4. **The helper frame has a deliberate footprint.** The invariant retains the
   three arithmetic rails of width `ell+1` and the cleared flag. It drops two
   unused helper padding cells from the stronger initialization state. Neither
   the next step nor the final source ensures requires these two cells.
5. **Support is not coherent correctness across binders.** These fixed-value
   assertions accept arbitrary matrices and spectators satisfying those cells,
   but do not prove relative phases between distinct exponent/residue values.
   The coherent prime/tail and outcome proof still needs the measured-record
   correlations. A successful support theorem must not be counted as that result.
6. **Proof inventories must separate rows, implementations and use.** This pass
   adds no source row and closes no new standalone gadget. It composes the
   existing `gLoop3Step` contract across a complete executed range. Counts remain
   GE2021 33 reachable / 0 missing source rows, CainXu 50 / 22, Gidney 50 / 5.

## Remaining work

- Compose the inner product with the actual `accYSwapG` and `mxDescending` calls.
  They must move the product into the residue, reset the helper, preserve all
  other rails and consume the correct readout record band.
- Prove the outer range invariant and final `mzDescending`, then discharge the
  original `gLoop3` ensures under every parsed binder. The numeric outer-power
  lemmas already exist; use them rather than introducing a second recurrence.
- Make higher callers supply the repaired storage, record and table clauses.
- Finish recursive source coverage and actual contract use for both papers;
  finish Gidney's coherent prime/tail, Fourier readout and outcome implementation.

No paper-level bug is established by these interface and composition results.
The stale source comment claiming missing helper initialization is still an
editorial cleanup item; the actual source assumes already owns a zero helper.
