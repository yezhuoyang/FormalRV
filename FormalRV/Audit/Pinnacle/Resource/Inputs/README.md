# Pinnacle finite code inputs

[PinnacleCodes.codes](PinnacleCodes.codes) contains the five generalized bicycle
codes in Table I of [Pinnacle, arXiv:2602.11457v2](https://arxiv.org/html/2602.11457v2).
It uses the existing `codes:` declaration syntax read by the QEC parser. The
`.codes` extension identifies a declarations-only catalog; it introduces no new
language and is not a generated program stage.

The stabilizers are exactly the cyclic supports in Section V.1, Eqs. (gb-sx,
gb-sz), using the Table I lift and polynomial supports. Physical indices are
`L_j = j` and `R_j = lift + j`. Every X check is listed before every Z check,
including redundant check rows. The five data-code parameters are
`[[30,8,4]]`, `[[62,10,6]]`, `[[126,12,10]]`, `[[254,14,16]]`, and
`[[510,16,24]]`; the first number counts data qubits, not syndrome ancillas or
the architecture's complete footprint.

The OCaml producer reuses `Pinnacle.codes` and the existing
`Surgery_algebra` row-reduction, null-space, rank and solver functions. It chooses
a deterministic basis of `ker(Hz)/row(Hx)` and solves for paired Z representatives.
The existing `Code.check_wf` then checks the complete declaration: row bounds,
commutation, signed consistency, stabilizer rank and every logical pairing. The
generated text is read back through `Qppm_parse.parse_file`, using the same
`parse_codes_block` function as the QEC reader, and compared exactly with the
original declarations. The full QEC program reader correctly refuses a catalog
without a program; no dummy workload is inserted to satisfy it.
[The evidence report](../Reports/PinnacleCodes.json)
records the resulting dimensions and checks.

The stated distances are **not proved** by these checks. The generated logical
basis is an arbitrary algebraic basis, not the paper's sparse cyclic basis. It
does not establish the paper's gadget and bridge sizes, distance-preserving
extraction, decoder performance, magic-state fidelity, or RSA resource claim.
No physical schedule or VM admission is asserted for this catalog.

To regenerate from `compiler/` with the OCaml toolchain available:

```text
dune exec analysis/system_sensitivity/pinnacle_code_cases.exe
dune exec analysis/system_sensitivity/export_pinnacle_codes.exe -- ../FormalRV/Audit/Pinnacle/Resource/Inputs/PinnacleCodes.codes ../FormalRV/Audit/Pinnacle/Resource/Reports/PinnacleCodes.json
```

The regression checks all five declarations and their parser roundtrip, and
requires the existing checker to reject both a changed logical pairing and an
incorrect declared dimension. The producer and regression live in
`compiler/analysis/system_sensitivity/`; neither changes the compiler grammar or
adds a second finite-field evaluator.
