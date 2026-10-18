# Validation receipts, 2026-10-17

[Resource findings](../README.md) · [Guide](../../README.md)

Target: [arXiv:2504.08891v2](https://arxiv.org/abs/2504.08891), the RSA-2048 estimate of App. K,
with Gouzien–Sangouard's arithmetic. The audit is incomplete: logical program, small-register
regression, logical and encoded stages and paper model. No system listing or VM verdict exists yet
(see the end of this file), and the network layer is not representable.

| Check | Result and scope |
|---|---|
| `prepare_mapped_qppm.exe FormalRV/Audit/Jacinto2026/Jacinto2026.prog --ccx -o OUT.qppm` | Source checks pass; 10 mapped calls inlined (485 source nodes); each Toffoli through one plain `|CCZ⟩`; the output is deterministic (two runs byte-identical). `OUT.qppm` (md5 `dbda90d345253adeefc4c0544cf2b640`) equals the stored [Jacinto2026.qppm](../../Jacinto2026.qppm/sources) joined, byte for byte. The normaliser has bounded regression checks, not a Lean certificate. |
| Stage folders | Split and joined with `scripts/program_sources.py`; a join–split round trip of the source stage reproduces its 23 members and `sources`; the stored `.qppm` and `.qec` stages join to the compiler outputs byte for byte. |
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
and the result is 819,115 bytes (md5 `ed29129dcafb3b66646a21953ff3dcf9`), stored as
[Jacinto2026.qec](../../Jacinto2026.qec/sources). Four gadgets' `requires` are carried.

Without `reset-read` the verified pass chain lowers the program, but the staged system compiler
then refuses at K6 ("P6 keeps the operations") on the lookup's `|CCZ⟩` request. The refusal is not
specific to this program: GE2021's own `unaryQROMSegCoh`, called twice under a two-line wrapper at
`d = 5`, is refused the same way with that recipe, and passes K6 with `reset-read` and
`pipeline-carry`. With `reset-read` but without `pipeline-carry`, the verified chain asks for
`requires` that separate each reset qubit from the wires its correction names; the new gadgets do
not state them yet.

## System listing: produced at a small point; the VM finds a record collision

`qec_sys_staged Jacinto2026.qec --machine M --maintenance background --point P --opt <GE2021's 25
options, including derive-contracts>,exact-quotients` on a small parameter point (`bits = 4`,
`jL = 7`, `c_pad = 3`, 2 exponent and 4 multiplicand windows, a `d = 35` machine with unconstrained
services). The monolithic point ([Inputs](../Inputs/README.md)) was not run to the end: each
refusal below was reproduced on the small point first.

| Stage | Outcome |
|---|---|
| K6 (P6 keeps the operations) | Passes with `reset-read` (previous section); refused without it, also for GE2021's own `unaryQROMSegCoh` under a two-line wrapper. |
| C6 (declared spans) | Passes after the source restructuring described in the [Semantic guide](../../Semantic/README.md) (`SYSC_SPAN_TRACE='*'`: no unproved trip end). |
| L2 (listing demand) | Passes with the opt-in `exact-quotients` rule and `jcAdder`'s `requires` (the register order Y < C < T, stated pairwise because the linear judge combines at most two facts). Without the rule it is refused in `jcAdder`: the adder's wires are the non-affine map `jcTri`, `(1 − i%3)·(tB + i/3) + …`, and both judges kept `(3y + 1)/3` as an atom, so no wire-coincidence presence could be decided. |
| All other checks | Pass. The listing is 13,516,273 bytes. |
| Resource VM, default walk | `GADGET_BUDGET`: `jcUnlookup` reserves 119,138 qubits against its derived 70,956. The parametric walk counts sites of `jcUnlookup`'s selector wires as distinct where they coincide; with `--exact-footprints` no contract is violated. |
| Resource VM, `--exact-footprints` | **Refused**, `RECORD_NOT_READY` at listing line 56,046 (in `jcScCtrlAddConst`): "a record bit is read at 836615 ns; its write completes at 848255 ns". |

The collision is between two coset rounds. `jcScCtrlAddConst`'s record width depends on bits of its
constant `kc = 2^k N mod 2^jL` (`kc%2`, and the top bit), which changes from round to round: at the
small point only round 0 has `kc` odd and needs 9,428 more records. The caller's per-trip record
stride does not account for that; round 0's late measurement `c[rv_ic + 1892]` (completing at
848,255 ns) is the cell round 1 reads as `c[rv_qrec + 208]` (at 836,615 ns, the two rounds run
overlapped in time). The compiler's own record check (L3) passed the listing. This is a defect of
the staged compiler's record allocation for a callee whose width varies across the trips of a loop;
fixing it is work in the allocator and scheduler, which other sessions own.

### The `exact-quotients` rule

`Sysc_prove.quotient` and `Sysc_lin.exact`, off unless the option is named, so recorded listings are
unchanged: a quotient by a literal `g` of a form whose terms all have coefficients that are
multiples of `g` is `(g·Q + r)/g = Q + r/g`, exact for every integer `Q` and natural `r`; with it
`n % g` for such a form, a product with a factor of constant form, and a truncated subtraction of
two constants are evaluated. `compiler/test/exact_quotients.ml` checks the stride map's images, a
presence decided under parsed `requires` as L2 decides it, and controls (off by default, nothing
decided without the rule, a false quotient and an equal pair never proved), under the prover's
`SYSC_PROVE_CHECK=1` soundness control. With the option off, `dune build @test/runtest` from
`compiler/` has one failure, the pre-existing `pass_state_reset` finding on
`Sysc_schedule.patch_measure` (added 2026-10-14, not part of this change).
