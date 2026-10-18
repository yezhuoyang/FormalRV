# Validation receipts, 2026-10-17

[Resource findings](../README.md) · [Guide](../../README.md)

Target: [arXiv:2504.08891v2](https://arxiv.org/abs/2504.08891), the RSA-2048 estimate of App. K,
with Gouzien–Sangouard's arithmetic. The audit is incomplete: logical program, small-register
regression, logical and encoded stages and paper model. No system listing or VM verdict exists yet
(see the end of this file), and the network layer is not representable.

| Check | Result and scope |
|---|---|
| `prepare_mapped_qppm.exe FormalRV/Audit/Jacinto2026/Jacinto2026.prog --ccx -o OUT.qppm` | Source checks pass; 10 mapped calls inlined (485 source nodes); each Toffoli through one plain `|CCZ⟩`; the output is deterministic (two runs byte-identical). `OUT.qppm` (md5 `72c292033ace1d85080202e7c152e101`) equals the stored [Jacinto2026.qppm](../../Jacinto2026.qppm/sources) joined, byte for byte. The normaliser has bounded regression checks, not a Lean certificate. |
| Stage folders | Split and joined with `scripts/program_sources.py`; a join–split round trip of the source stage reproduces its 22 members and `sources`; the stored `.qppm` and `.qec` stages join to the compiler outputs byte for byte. |
| `lake build FormalRV.Targets.Jacinto2026` | Exit 0, 3,744 jobs. The Lean reader accepts the source; 5 binding gates and 13 paper-model gates accept with the standard axioms only. |
| `dune exec analysis/system_sensitivity/jacinto_source_cases.exe` (from `compiler/`) | `49776 branch checks pass; 3 negative controls fail as they must`: the adder on all 256 inputs × 16 branches; lookup–add–unlookup steps for 2-bit (`hq` = 2, 1) and 3-bit (`hq` = 3, 2) multiplicand windows, 8 random branches per input; the coset initialiser's state on 400 branches per input. Controls: the carry tail removed, the unlookup's record-parity CZ leaves removed, the coset comparator removed. |
| `dune exec analysis/system_sensitivity/jacinto_cases.bc` | `jacinto_cases: all checks pass` (published layouts, author and stable arithmetic, the underflow). |
| `export_jacinto.exe ../FormalRV/Audit/Jacinto2026/Resource/Reports/AuthorModel.json` | Regenerates `AuthorModel.json` byte for byte. |
| `python scripts/check_audit_layout.py` | PASS. The checker judges only the folders in its `PAPERS` list; with `Jacinto2026` added for the run it reported PASS for 6 folders with no errors. The list is not extended in the repository: the owner rule of 2026-10-11 forbids extending a Python checker, and an OCaml port is the route for new folders. |

## Source counts

Per lookup–add–unlookup step at `c_pad = 28` (`jL = 2076`), full windows (`w = 10`, `hq = 5`):
lookup 1,022 Toffolis (two 9-level unary iterations), adder 2,075 (`jL − 1` measured ANDs), unlookup
61 (31 for the unary register, 30 for the phase lookup), 3,158 in all; measurements
1,022 + 2,075 + 2,109 = 5,206, the source's `stepRec`. The last multiplicand window has one bit
(`hq = 1`): 62 + 2,075 + 31 = 2,168. Per product-addition 415 × 3,158 + 2,168 = 1,312,738; two
per multiplication and 606 multiplications give **1,591,038,456** Toffolis in the
multiplications. The two coset initialisers add at most 2 × (28 × (2,074 + 2,075) + 1) = 232,346
(the comparison runs only when its measurement gives 1; 174,246 in expectation).

The paper's own formulas: 3,159 per step at `c_pad = 29` × 503,298.64 steps (a real number in the
author code; 504,192 with integer windows) + 2 × 90,277 ≈ 1.590 × 10⁹ (finding J5: App. J states
"on the order of 10¹⁰").

## Encoded stage

```text
prepare_qec OUT.qppm --code surface --distance 35 --requires --opt synth-rotations --opt grid-layers
  --opt fuse-cx --opt fuse-cz --opt fuse-fanout --opt fuse-ccz --opt fuse-toffoli --opt dead-port-read
  --opt fuse-cx-pair --opt fuse-hcxh --opt reset-read --opt pipeline-carry -o Jacinto2026.qec
```

This is GE2021's recorded recipe without `autoccz` (the paper injects plain CCZ states). With
`pipeline-carry` the lowering is the legacy R1 path, as for GE2021: 16 Hadamard readouts become X
reads with reset (24 guard bodies naming a wire not proved distinct from the reset qubit are kept as
obligations), 115 unproved symbolic operand separations and 155 layout obligations are recorded,
and the result is 819,007 bytes (md5 `700f92b6bbb3ad27f350dacbfcaddb92`), stored as
[Jacinto2026.qec](../../Jacinto2026.qec/sources). Three gadgets' `requires` are carried.

Without `reset-read` the verified pass chain lowers the program, but the staged system compiler
then refuses at K6 ("P6 keeps the operations") on the lookup's `|CCZ⟩` request. The refusal is not
specific to this program: GE2021's own `unaryQROMSegCoh`, called twice under a two-line wrapper at
`d = 5`, is refused the same way with that recipe, and passes K6 with `reset-read` and
`pipeline-carry`. With `reset-read` but without `pipeline-carry`, the verified chain asks for
`requires` that separate each reset qubit from the wires its correction names; the new gadgets do
not state them yet.

## System listing: not produced

`qec_sys_staged Jacinto2026.qec --machine M --maintenance background --point P --opt <GE2021's 25
options, including derive-contracts>` was run on a small parameter point (`bits = 4`, `jL = 7`, 2
exponent and 4 multiplicand windows) and on the monolithic point
([Inputs](../Inputs/README.md)). Each refusal named below was reproduced on the small point; the
monolithic runs were stopped once the small point showed the same source would be refused.

| Stage of the staged compiler | Outcome |
|---|---|
| K6 (P6 keeps the operations) | Passes with the recipe above. Refused without `reset-read` (previous section). |
| C6 (declared spans) | Passes after the source restructuring described in the [Semantic guide](../../Semantic/README.md): every trip of the window loops is proved within its step (`SYSC_SPAN_TRACE='*'`: no unproved trip end). Before it, the prover could not bound a trip of width `min(w, remaining bits)`, a loop with a subtracted bound, or the end of a trip's first call against a step whose other terms contain truncated subtractions. |
| L2 (listing demand) | **Refused** in `jcAdder`: "not proved at least the demand at every valuation: `jcAdder` decoded:syndrome [no valuation found where the listing is short]". The listing's decode count contains indicators of whether two of the adder's wires coincide, and those wires are the placement map `jcTri`'s `(1 − i%3)·(tB + i/3) + …`. The prover keeps `(3y + 1)/3` as an atom (`Sysc_prove.quotient` simplifies only quotients whose coefficients are all divisible), so it cannot evaluate the map and cannot separate the wires. An adder-only program (MeasAdder's members under `jcTri`, `d = 5`) is refused the same way. |

The adder needs a non-affine map: MeasAdder's members use the interleaved layout `3i, 3i + 1, 3i + 2`,
and the paper's target register alternates between A and B, so no shift places both passes. Three
routes remain, each an owner's decision: a relocatable measured Gidney adder taking explicit wires
(GE2021's `relocAdder` pattern; a second copy of MeasAdder's algorithm); a quotient rule
`(g·Y + r)/g = Y` for natural `Y` and literal `0 ≤ r < g` in `sysc_prove.ml` (parts of which
another session has claimed); or `qec_sys` with hand-written resource contracts for the 33 source gadgets.
The machine and parameter inputs for the monolithic run are in [Inputs](../Inputs/README.md).
