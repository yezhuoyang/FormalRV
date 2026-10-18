# Pinnacle finite code inputs

[PinnacleCodes.codes](PinnacleCodes.codes) contains all five generalized bicycle codes in Table I of [Pinnacle v2](https://arxiv.org/html/2602.11457v2). It uses the existing `codes:` declaration syntax. This declarations-only catalog introduces no language and is not a program stage.

The stabilizers are the cyclic supports in Section V.1, Eqs. (gb-sx, gb-sz), with physical indices `L_j=j` and `R_j=lift+j`. Every X check precedes every Z check, including redundant checks. The data-code parameters are `[[30,8,4]]`, `[[62,10,6]]`, `[[126,12,10]]`, `[[254,14,16]]`, and `[[510,16,24]]`. These sizes exclude syndrome ancillas and architecture overhead.

For distances 6, 10, 16 and 24, the logical representatives now come from the four published sparse seed orbits in [Webster, Smith and Cohen v1, Appendix A](https://arxiv.org/html/2511.15989v1#A1). The producer chooses a complete paired basis, with the first `k/2` labels in sector L and the last `k/2` in sector R. Every nonidentity X-only or Z-only product in a sector has exactly one cyclic seed representative, checked through its logical coordinates. Distance 4 retains the deterministic algebraic basis because that appendix supplies no sparse seed set for it.

The OCaml producer reuses `Pinnacle.codes` and `Surgery_algebra`. The independent existing `Code.check_wf` checks bounds, commutation, signed consistency, stabilizer rank and every logical pairing. The generated catalog is read back through the shared QEC/QPPM code parser and compared exactly. [PinnacleCodes.json](../Reports/PinnacleCodes.json) records the seed supports and complete cyclic-coordinate maps.

These checks do not prove the stated code distances, noisy extraction performance, decoder accuracy or the RSA resource claim. The separate [sparse gadget components](../QEC/README.md) add explicit graph, bridge and split-frame witnesses. Neither this catalog nor those components constitute a complete paper QEC program or VM admission.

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

The first complete-source run with this layout, `--specialize w1=7`,
`--entry-contract` and `--opt synth-rotations` refused the retained `cxCascade`
call in `pnLoop1`: it could not establish a single family for
`cBase + qecSpecial150`. It produced no QEC artifact. The bank split follows
the source equations, but compiler admission must also preserve each call's
bank information: this shared helper serves both memory-to-processing and
processing-only calls. See the [direct compiler receipt](../Reports/DirectCompiler.log).

At `700d81af`, the full-source retry adds `--opt clone-by-value` to the same
layout, `w1=7`, `--requires`, entry-contract and synthesis options. It reaches
91 gadgets before family analysis, then exits 1 without QEC at the processing
target `pnR+i` in `cxCascade__tBase_e4d7e13`, with three retained call-site facts.
The `219d11c7` retry of that same command uses exact endpoint inference and
retains five facts for this clone. It advances past both earlier cascade
operands to a compact register-selector expression in `pnLoop1`, but still
exits 1 without QEC. The complete cascade and banked program are not admitted.

The `08cf1d49` retry retains the same command options, 91 source gadgets and
five call-site facts for that cascade clone. The shared division fold passes
the previously reported fixed selector, but the complete run exits 1 after
767.1283806 seconds without QEC at another `pnLoop1` address. Its selector uses
`t = sum(r=1..16, 1 - (i % 2^r))`, with natural subtraction, to choose among
`pnR+t`, `pnB+t-7` and `pnA+t-13`. That symbolic family resolution remains
unestablished; this is progress to a new refusal, not admission of the whole
cascade or banked program. The exact command and raw output are retained in
the existing [compiler receipt](../Reports/DirectCompiler.log).

This input does not supply
physical addresses, memory-port measurements or transfers, resident engine
allocation, ancilla lifetimes, a machine contract or a VM result. In particular,
successful compilation with this assignment would still use the standard
generic measurement protocols until the sparse-provider integration described
in the [system guide](../System/README.md) is complete.

From `compiler/` with the OCaml toolchain available:

```text
dune exec analysis/system_sensitivity/pinnacle_code_cases.exe -- --gadgets
dune exec analysis/system_sensitivity/export_pinnacle_codes.exe -- ../FormalRV/Audit/Pinnacle/Resource/Inputs/PinnacleCodes.codes ../FormalRV/Audit/Pinnacle/Resource/Reports/PinnacleCodes.json ../FormalRV/Audit/Pinnacle/Resource/QEC/SparseGadgets.json
```

The regressions include corrupted logical pairings, changed dimensions, broken seeds, missing measurements and altered split-frame signs. All evaluators remain OCaml and reuse the existing algebra and compiler APIs.
