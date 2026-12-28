# Inputs

[Resource audit](../README.md) · [Assumed point](Assumed/README.md) · [Validation](../Reports/Validation.md)

[PinnacleCodes.codes](PinnacleCodes.codes) contains all five generalized bicycle codes in Table I of [Pinnacle v2](https://arxiv.org/html/2602.11457v2). It uses the existing `codes:` declaration syntax. This declarations-only catalog introduces no language and is not a program stage.

The stabilizers are the cyclic supports in Section V.1, Eqs. (gb-sx, gb-sz), with physical indices `L_j=j` and `R_j=lift+j`. Every X check precedes every Z check, including redundant checks. The data-code parameters are `[[30,8,4]]`, `[[62,10,6]]`, `[[126,12,10]]`, `[[254,14,16]]`, and `[[510,16,24]]`. These sizes exclude syndrome ancillas and architecture overhead.

For distances 6, 10, 16 and 24, the logical representatives now come from the four published sparse seed orbits in [Webster, Smith and Cohen v1, Appendix A](https://arxiv.org/html/2511.15989v1#A1). The producer chooses a complete paired basis, with the first `k/2` labels in sector L and the last `k/2` in sector R. Every nonidentity X-only or Z-only product in a sector has exactly one cyclic seed representative, checked through its logical coordinates. Distance 4 retains the deterministic algebraic basis because that appendix supplies no sparse seed set for it.

The OCaml producer reuses `Pinnacle.codes` and `Surgery_algebra`. The independent existing `Code.check_wf` checks bounds, commutation, signed consistency, stabilizer rank and every logical pairing. The generated catalog is read back through the shared QEC/QPPM code parser and compared exactly. [PinnacleCodes.json](../Reports/PinnacleCodes.json) records the seed supports and complete cyclic-coordinate maps.

These checks do not prove the stated code distances, noisy extraction performance, decoder accuracy or the RSA resource claim. The separate [sparse gadget components](../QEC/README.md) add explicit graph, bridge and split-frame witnesses. Neither this catalog nor those components constitute a complete paper QEC program or VM admission.

The catalog also holds 28 GB254 sparse gadgets for the measurement of one X or Z logical operator, each with its
one-slot system. `prepare_qec --opt merge-windows` selects them. The seeds are the published ones; the added graph
edges are our own search results within the published budgets, checked independently. The [System guide](../System/README.md) says
what the compiler does with them.

To regenerate the catalog after a code-only export, run:

```text
dune exec analysis/system_sensitivity/export_pinnacle_codes.exe -- --sparse-providers 16 ../FormalRV/Audit/Pinnacle/Resource/Inputs/PinnacleCodes.codes
dune exec analysis/system_sensitivity/pinnacle_code_cases.exe -- --providers
```

## Assumed point and machine

By our decision of 19 October 2026, values the paper does not fix are chosen by us and kept in
[`Assumed/`](Assumed/README.md): the parameter point (s = 2, m = 2048, ell = 20, D = 32, P = 29,960)
and an assumed 1e-4 machine, each value classified as public, derived or chosen. Results at that
point are not the paper's published entry. The System row runs at that point on the machine of the seven-audit standard
([`Standard/`](Standard/README.md)).

## Memory and processing family assignment

[PinnacleGB254.layout](PinnacleGB254.layout) is an authored input to the existing
`prepare_qec --layout` interface. It assigns the complete source data range to
two separate code families: `Memory` on `[0,m)` and `Processing` on
`[m,pnTop)`, both using the catalog's `PinnacleGB254 [[254,14,16]]` code.
Each family is packed densely into its own code blocks; a block does not
straddle the bank boundary. This is a logical-wire-to-code-family assignment,
not a physical layout or a generated program stage.

The [authored source](../../Pinnacle.prog) requires `pnAcc=m`, followed by
the accumulator, discrete-log, residue and two auxiliary banks, with
`pnTop=pnB+D+1`. These equations give `pnTop-m=f+3*D+ell+1`.
The paper assigns the input register to memory in
[Section VI.2](https://arxiv.org/html/2602.11457v2#S6.SS2), and uses the same
code for memory and processing in
[Section V.2.3](https://arxiv.org/html/2602.11457v2#S5.SS2.SSS3).
For the published distance-16 configuration, the existing
`--specialize w1=7` option selects its stated half-sector window size `k/2`.
It does not choose an optimizer tuple: `m`, `pnTop`, the remaining parameters
and all algorithm tables stay symbolic.

The layout gives no physical addresses, memory-port transfers or placement of the magic engine.

From `compiler/` with the OCaml toolchain available:

```text
dune exec analysis/system_sensitivity/pinnacle_code_cases.exe -- --gadgets
dune exec analysis/system_sensitivity/export_pinnacle_codes.exe -- ../FormalRV/Audit/Pinnacle/Resource/Inputs/PinnacleCodes.codes ../FormalRV/Audit/Pinnacle/Resource/Reports/PinnacleCodes.json ../FormalRV/Audit/Pinnacle/Resource/QEC/SparseGadgets.json
```

The regressions include corrupted logical pairings, changed dimensions, broken seeds, missing measurements and altered split-frame signs. All evaluators remain OCaml and reuse the existing algebra and compiler APIs.
