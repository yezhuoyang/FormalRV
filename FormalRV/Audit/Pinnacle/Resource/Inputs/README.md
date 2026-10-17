# Pinnacle finite code inputs

[PinnacleCodes.codes](PinnacleCodes.codes) contains all five generalized bicycle codes in Table I of [Pinnacle v2](https://arxiv.org/html/2602.11457v2). It uses the existing `codes:` declaration syntax. This declarations-only catalog introduces no language and is not a program stage.

The stabilizers are the cyclic supports in Section V.1, Eqs. (gb-sx, gb-sz), with physical indices `L_j=j` and `R_j=lift+j`. Every X check precedes every Z check, including redundant checks. The data-code parameters are `[[30,8,4]]`, `[[62,10,6]]`, `[[126,12,10]]`, `[[254,14,16]]`, and `[[510,16,24]]`. These sizes exclude syndrome ancillas and architecture overhead.

For distances 6, 10, 16 and 24, the logical representatives now come from the four published sparse seed orbits in [Webster, Smith and Cohen v1, Appendix A](https://arxiv.org/html/2511.15989v1#A1). The producer chooses a complete paired basis, with the first `k/2` labels in sector L and the last `k/2` in sector R. Every nonidentity X-only or Z-only product in a sector has exactly one cyclic seed representative, checked through its logical coordinates. Distance 4 retains the deterministic algebraic basis because that appendix supplies no sparse seed set for it.

The OCaml producer reuses `Pinnacle.codes` and `Surgery_algebra`. The independent existing `Code.check_wf` checks bounds, commutation, signed consistency, stabilizer rank and every logical pairing. The generated catalog is read back through the shared QEC/QPPM code parser and compared exactly. [PinnacleCodes.json](../Reports/PinnacleCodes.json) records the seed supports and complete cyclic-coordinate maps.

These checks do not prove the stated code distances, noisy extraction performance, decoder accuracy or the RSA resource claim. The separate [sparse gadget components](../QEC/README.md) add explicit graph, bridge and split-frame witnesses. Neither this catalog nor those components constitute a complete paper QEC program or VM admission.

From `compiler/` with the OCaml toolchain available:

```text
dune exec analysis/system_sensitivity/pinnacle_code_cases.exe -- --gadgets
dune exec analysis/system_sensitivity/export_pinnacle_codes.exe -- ../FormalRV/Audit/Pinnacle/Resource/Inputs/PinnacleCodes.codes ../FormalRV/Audit/Pinnacle/Resource/Reports/PinnacleCodes.json ../FormalRV/Audit/Pinnacle/Resource/QEC/SparseGadgets.json
```

The regressions include corrupted logical pairings, changed dimensions, broken seeds, missing measurements and altered split-frame signs. All evaluators remain OCaml and reuse the existing algebra and compiler APIs.