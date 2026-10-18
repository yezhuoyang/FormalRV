# Validation receipts, 2026-10-17

[Resource findings](../README.md) · [Guide](../../README.md)

Target: [arXiv:2504.08891v2](https://arxiv.org/abs/2504.08891), the RSA-2048 estimate of App. K,
with Gouzien–Sangouard's arithmetic. The audit is incomplete: logical program, small-register
regression, logical and encoded stages and paper model, and a system listing at the monolithic
point (see the end of this file); the network layer is not representable.

| Check | Result and scope |
|---|---|
| `prepare_mapped_qppm.exe FormalRV/Audit/Jacinto2026/Jacinto2026.prog --ccx -o OUT.qppm` | Source checks pass; 10 mapped calls inlined (485 source nodes); each Toffoli through one plain `|CCZ⟩`; the output is deterministic (two runs byte-identical). `OUT.qppm` (md5 `454c45b9a27bc230875dcf100997ce34`) equals the stored [Jacinto2026.qppm](../../Jacinto2026.qppm/sources) joined, byte for byte. The normaliser has bounded regression checks, not a Lean certificate. |
| Stage folders | Split and joined with `scripts/program_sources.py`; a join–split round trip of the source stage reproduces its 23 members and `sources`; the stored `.qppm` and `.qec` stages join to the compiler outputs byte for byte. |
| `lake build FormalRV.Targets.Jacinto2026` | Exit 0, 3,744 jobs. The Lean reader accepts the source; 5 binding gates and 13 paper-model gates accept with the standard axioms only. Lake does not track the `.prog` files `prog_env` reads, so after a source change the bindings are elaborated again directly (`lake env lean FormalRV/Audit/Jacinto2026/Semantic/Bindings/Source.lean`: the 5 gates accept). |
| `dune exec analysis/system_sensitivity/jacinto_source_cases.exe` (from `compiler/`) | `49776 branch checks pass; 4 negative controls fail as they must`: the adder on all 256 inputs × 16 branches; lookup–add–unlookup steps for 2-bit (`hq` = 2, 1) and 3-bit (`hq` = 3, 2) multiplicand windows, 8 random branches per input; the coset initialiser's state on 400 branches per input. Controls: the carry tail removed, the unlookup's record-parity CZ leaves removed, the coset comparator removed, one bit of the coset table `KC` flipped. The coset constants are given to it by value (`KC`, `KCbar`). |
| `dune exec analysis/system_sensitivity/jacinto_cases.bc` | `jacinto_cases: all checks pass` (published layouts, author and stable arithmetic, the underflow). |
| `export_jacinto.exe ../FormalRV/Audit/Jacinto2026/Resource/Reports/AuthorModel.json` | Regenerates `AuthorModel.json` byte for byte. |
| `point_folder verify FormalRV/Audit/Jacinto2026/Resource/Reports/PaperPoint --root . --paper --recorded "ERROR NONUNIFORM_LOOP" --rerun VM` | PASS at level 3 (3 min): the stored files are consistent, the VM binary reports the tree's source hashes, and re-run on the stored listing it prints the stored verdict ([below](#system-listing-and-vm-verdict)). |
| `python scripts/check_audit_layout.py` | PASS. The checker judges only the folders in its `PAPERS` list; with `Zhou2025` and `Jacinto2026` added for the run it reported PASS for 6 folders with no errors, the paper point included (62 stored verdicts consistent; the recorded verdict is read from [Sensitivity/README.md](../Sensitivity/README.md)). The list is not extended in the repository: the owner rule of 2026-10-11 forbids extending a Python checker, and an OCaml port is the route for new folders. |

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
and the result is 819,162 bytes (md5 `cbea93e5cc8113e29798db0049241d10`), stored as
[Jacinto2026.qec](../../Jacinto2026.qec/sources). Four gadgets' `requires` are carried.

Without `reset-read` the verified pass chain lowers the program, but the staged system compiler
then refuses at K6 ("P6 keeps the operations") on the lookup's `|CCZ⟩` request. The refusal is not
specific to this program: GE2021's own `unaryQROMSegCoh`, called twice under a two-line wrapper at
`d = 5`, is refused the same way with that recipe, and passes K6 with `reset-read` and
`pipeline-carry`. With `reset-read` but without `pipeline-carry`, the verified chain asks for
`requires` that separate each reset qubit from the wires its correction names; the new gadgets do
not state them yet.

## System listing and VM verdict

`qec_sys_staged Jacinto2026.qec --machine M --maintenance background --point P --opt <GE2021's 25
options, including derive-contracts>,exact-quotients,table-slots`, then `resource_vm LISTING --json
--require-specs --machine M --inputs P` (the mode of GE2021's stored verdicts).

| Stage | Outcome |
|---|---|
| K6 (P6 keeps the operations) | Passes with `reset-read` (previous section); refused without it, also for GE2021's own `unaryQROMSegCoh` under a two-line wrapper. |
| C6 (declared spans) | Passes after the source restructuring described in the [Semantic guide](../../Semantic/README.md) (`SYSC_SPAN_TRACE='*'`: no unproved trip end). |
| L2 (listing demand) | Passes with the opt-in `exact-quotients` rule and `jcAdder`'s `requires` (the register order Y < C < T, stated pairwise because the linear judge combines at most two facts). Without the rule it is refused in `jcAdder`: the adder's wires are the non-affine map `jcTri`, `(1 − i%3)·(tB + i/3) + …`, and both judges kept `(3y + 1)/3` as an atom, so no wire-coincidence presence could be decided. |
| `table-slots` | 25 loops on a bit of `KC` or `KCbar` put in presence form; in the listing the two tables appear only in `case` selectors ([below](#the-coset-constants-as-tables)). |
| All other checks | Pass, at both points below. |

**Small point** (`bits = 4`, `N = 15`, `jL = 7`, `c_pad = 3`, `w_e = w_m = 2`, 2 exponent and 4
multiplicand windows; a `d = 35` machine of 2,000,000 qubits and 4 factories with the monolithic
machine's operation times and unconstrained services). The listing is 12,650,454 bytes (61,592
lines). The VM: **`RESOURCE_VALIDATED`**, peak 113,770 qubits, runtime 899,037,477 ns, 149,494
summary nodes, 342 cpu seconds, 9.9 GB. The maintenance round it derives spans 1,000 ns, the
paper's `t_c = 1 µs` from the chosen operation times ([Inputs](../Inputs/README.md)). This is a
check of the pipeline on the paper's program, not a resource result for the paper.

**Monolithic point** ([Inputs](../Inputs/README.md): `n = 2048`, `c_pad = 28`, `w_e = w_m = 5`,
32,040,090 qubits, 2 factories). The compile passes every check in 19 minutes; the listing is
12,662,957 bytes (61,601 lines, md5 `2f3f195b908466cc5f59d522cbc06264`), stored as
[Jacinto2026.sysprog](../../Jacinto2026.sysprog/sources) with its point in [PaperPoint](PaperPoint/).
The program contract the compiler derives, a claim the VM is there to check, is 25,296,124 qubits
and 2,822,755,148,309,546 ns (32.7 days; the paper's monolithic column states 20 d 9 h). The
compiler leaves 9 ancilla separations (C5; 8,168 proved) and 9,026 overlapping loops (C6) to the
VM, which decides exclusive use.

The VM stops with **`ERROR NONUNIFORM_LOOP`** at listing line 52,503, in `jcUnlookup`: "symbolic
operator ^ has no closed form here" (162 cpu seconds, 9.9 GB; the coset initialisers are behind it
by then). It is recorded as the paper point's verdict, and `point_folder verify
FormalRV/Audit/Jacinto2026/Resource/Reports/PaperPoint --root . --paper --recorded "ERROR
NONUNIFORM_LOOP" --rerun VM` passes at level 3. The selector is the unary iteration's
`(t + 1) % 2^(k + 1)` inside `for k < hq − 1`. At full width (`hq = 5`) that loop has 4 trips; the
VM gives `2^k` no closed form and does not split the loop into exact trips for that reason (its
split of small loops is for other reasons only). At the small point the loop has one trip.

**What a verdict at this point still needs** (measured, not installed). A scratch VM that also
splits a loop of at most 32 trips on this reason gets past `jcUnlookup`; its coset walks take
5.5 cpu seconds in all. The walk then meets the next limit, the exponent-window loop. Each
window's readout runs over every earlier bit of its block (`for 1 ≤ d < (m·w_e + i) % nA + 1`), so
the loop's declared step sums rotation-synthesis words at window-dependent table indices, and the
VM cuts the loop into single windows: 1,044 partitions, 211 multiplications walked after
1 h 42 min and 15.6 GB, then `STRUCTURE_LIMIT`. GE2021's readout has the nest form
`for lo ≤ u < t + k`, which the existing `distance-loops` option cuts at the last nonempty
rotation, after which the step is affine. Jacinto's readout would need that form, with the one
window that straddles the two exponent registers (bits 2025–2029, `nA = 2026`) taken apart.

### The coset constants as tables

The coset initialiser adds `2^r·N mod 2^jL` in round `r`, and which gates it applies depends on
that constant's bits. Written with the constant as an argument, the listing compiled, but the VM
stopped with `ERROR STRUCTURE_LIMIT` ("more than 2000000 distinct summary nodes", 127 cpu seconds,
3.7 GB): it cuts each bit loop into runs of equal bits, about 1,000 for a 2,076-bit constant,
walks every run, and each of the 56 calls (2 initialisers × 28 rounds) has its own constant. With
the limit raised in a scratch run the walk reached 10 million nodes after 897 cpu seconds and
13.5 GB, still in the coset gadgets, and was stopped.

The constants are therefore table inputs, `KC[r]` and `KCbar[r] = 2^jL − KC[r]` (user decision
2026-10-18; the gates are unchanged, see the [Semantic guide](../../Semantic/README.md)), declared
by bound only at the points so that the VM charges each constant-controlled gate as present. That
alone did not suffice: the compiler placed every later time and ancilla address after a
table-guarded gate by its bit (`169790·(KC[r]/2^i % 2) + …`), and the VM refused at once,
"universally bounded table KC cannot provide an exact execution value". The opt-in compiler
option `table-slots` (`docs/design/QEC_TO_SYS_PASSES.md`; `compiler/test/table_slots.ml`) keeps
each such gate's slot whatever the bit, so the tables are read only in `case` selectors, whose
arms the VM charges as alternatives.

### Two VM over-refusals, fixed

Before 2026-10-18 the VM refused the small-point listing twice. Both were widenings made by the
VM's summaries, not defects of the listing; both are fixed in `ftq_vm/ocaml/resource_vm.ml`
(addendum of 2026-10-18 in `docs/design/VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md`: the argument, the
fixtures and the gates, among them GidneyEkera2021's 61 stored verdicts re-executed unchanged).

- `RECORD_NOT_READY` at line 56,046 (in `jcScCtrlAddConst`), "a record bit is read at 836615 ns;
  its write completes at 848255 ns". A coset round's record reads were summarised as one interval
  of about 5.4 million cells, from the gadget's `.qec` records to the records the compiler adds,
  and that interval contained round 0's late measurement `c[rv_ic + 1892]`, which round 1 does not
  read. An earlier version of this file attributed the collision to the compiler's record stride;
  that was wrong. The VM now keeps at most 16 intervals per summary.
- `GADGET_BUDGET`: `jcUnlookup` reserved 119,138 qubits against its derived 70,956. The phase
  lookup's `case` (a leaf or nothing) was placed at its frame's base by its empty arm, so the
  loop's trips were charged as overlapping. The VM now gives an empty arm no span.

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
