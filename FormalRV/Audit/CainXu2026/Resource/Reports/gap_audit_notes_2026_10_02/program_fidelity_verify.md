# program_fidelity_verify: adversarial check of the program_fidelity findings

Verifier, 2026-10-02. Read-only on the repo; nothing built, compiled or replayed. Paths relative to
`C:\Users\yezhu\Documents\FormalRV`. "Paper" = `Library/2603.28627/source/main.tex`.
My arithmetic: `scratchpad/program_fidelity_verify_calc.py` (the reader left no script; I rebuilt the layer model
from the `.prog` loop bounds).

## Result in one paragraph

17 of 21 findings hold as stated. Four need correction: PF-18 (the compiled 186.9 s already contains the
paper's 240 ms / 1160 factory batch time, so nothing is "omitted"), PF-20 (the kernel `.qppm` still uses 7 `|T>`
per Toffoli in the adder; only the lookup uses `prepare |CCZ>`; the CCZ fusion happens in R1), PF-11 (Draper's
Toffoli depth is 48, not 54; 54 counts CNOT and NOT layers), PF-05 (the log-depth lookup is a published cited
construction, so the gap is shared, not purely the author's). The reader missed four things that matter:
the capacity-checking VM REFUSES the kernel (not merely "unchecked"); our surgery is a single-ancilla direct
measurement of a weight-hundreds logical product with `distance=unclaimed`; the paper's own step rules put the
serial lookup alone at 13.6 to 40.9 s per lookup-addition against the 16.62 s the 97-day claim allows; P = 1160
is baked into the kernel `.qppm` loop bounds.

## Verdict table

| ID | Verdict | What I checked | Correction |
|---|---|---|---|
| PF-01 | CONFIRMED | Audit folder listing (5 stage folders, all one program); paper `:218` caption quote verbatim; `PAPER_PIPELINE_CONTINUATION.md:25-31` quote verbatim | - |
| PF-02 | CONFIRMED | `main.prog`, `cxLaAt.prog`, `cxLaRunwayAt.prog`, header `ipToff`; Draper `log-adder.tex:651-654` formula identical; paper `:755` quote verbatim. My call-graph: 58 gadgets + main, 50 reachable, same 8 unreached | - |
| PF-03 | CONFIRMED | Stage sizes recomputed from `sources` (12,432,882 and 210,536,303 bytes); `git status` shows 4 deleted program-level files; HEAD blob sizes 720,032 and 7,376,051; kernel `main.qppm` is one `cxLaAt` | Add: 11.53 MB of the 12.43 MB `.qec` is the LP24 code declaration; the kernel program text is about 0.9 MB |
| PF-04 | CONFIRMED, incomplete | `CainXu2026.vm.json`: `LOCATION_COUNT_ONLY`, `full_resource_validation:false`, `count_only: capacity and budget checks skipped`, peak 72,582,860; machine 1e12 | Stronger: `te/VM_STATUS.md` section 2 records that the checking VM refuses this kernel with `LOOP_BORROW_OVERLAP` (1,160 parallel surgeries on the same LP24 blocks). It is refused, not just unchecked |
| PF-05 | CORRECTED | Paper `:751` quote verbatim; `:676` unary lookup; `unaryQROMSegCoh.prog` recursion gives 2^d - 1 serial CCX; README 162.6 of 186.9 s | The cited log-depth lookup (`zhu2024unified`, Phys. Rev. Res. 7, 043230) is a published construction. "No author construction to follow" is wrong. Owner should be split: AUTHOR does not cost its qubits or Toffolis and uses the adder as a "proxy"; OURS did not implement it. Reference not in `Library/`, so its costs are UNVERIFIABLE here |
| PF-06 | CONFIRMED | `ipToff(2086)` = 20,758; 1023 + 20,758 + 52 = 21,833; 506,616 x 21,833 = 1.1061e10; kernel 21,743 = VM `"magic \|CCZ>": 21743`; GE2019 `:712` and `:78` (5,207 per LA at pad 43.6; 2.624e9 total); `Program.lean:103-125` toy point bits = 3 | Ratio 4.2x stands. See PF-18: the factory time for these Toffolis is already inside the compiled 186.9 s |
| PF-07 | CONFIRMED | Paper `:774` quote verbatim; Draper `:641-642` out-of-place mod 2^n ancillae (n-1) - w(n-1) - floor(log(n-1)) = 2,026 at n = 2048, equal to the paper's n - 2 log n; in-place `:651-652` = 4,073 | The paper says "n is the number of bits in the adder"; with padding the adder is about 2,086 bits, giving 4,155. Shortfall 2,047 to 2,129 logical qubits |
| PF-08 | CONFIRMED | `PaperPointRequires.lean:77-88` bases: 0 / 4173 / 8346 / 12519 / 47631 / 49717 / 51804 / 54834 / 57864; differences match the reader's breakdown; kernel inputs 18,609 | "8,215" is not printed in the paper. It is 6,189 (GE2019 `:78`) + 2,026 (paper's formula), a derived number; label it so. The kernel's 6,060 exponent and record wires are declared but untouched by the one compiled `cxLaAt` |
| PF-09 | CONFIRMED | `cxIQFT.prog`, `cxIQFTRead.prog`; count 2,553,828; `.qppm` has 3 `ppmrot` per controlled rotation with `tSynth[k+2]`; my recount with the witness: 84,000 non-trivial, 22.84 M T | `tSynth` is a kernel witness array, not a certified synthesis; the T figure is MODEL. GE2019 quotes verbatim at `:528, :1013-1014`. Ledger "about 20 d, estimated ... not compiled" at `GAP_LEDGER.md:129` |
| PF-10 | CONFIRMED | `toffCosetPrep` = (cm + b + 1) x 2b = 8,865,500; x2 = 17,731,000; 4.10 d at 40 ms; GE2019 `:1008` quote; ledger `:128` "2 x 27.9 d ... `sw/cp33_b`" | 27.9 d is scratch, superseded-compiler caveats in the ledger itself |
| PF-11 | CORRECTED | 86 layers / 84 non-empty reproduced from loop bounds; sum = 20,758 | Draper's Toffoli-only depth (summary table) is 2 floor(log(n-1)) + 2 floor(log((n-1)/3)) + 8 = 48 at n = 2086 (46 at 2048). The reader's 54 includes 4 CNOT and 2 NOT layers. Ratio is 86 / 48 = 1.8x, not 1.6x. The adder is 10.64 s compiled, of which about 4.3 s is factory wait, so the depth effect is about 3 s |
| PF-12 | CONFIRMED | `cxPhaseFixup.prog`, `maskedPhaseFlips.prog`, program-level `.qppm`, kernel `.qppm` (`parity ... ⊕ i < W`), VM `"parity":1024`; header `czUnlookup` | - |
| PF-13 | CONFIRMED | Both witnesses read; `RSA2048.lean:39-44` (g = 5, ehM = 1023, ehL = 1003); `GAP_LEDGER.md:205-217` | Padding resolved: GE2019 `:690` default is offset 10 (pad about 44); `:1084` sweeps offsets 2..10. The repo's 38 is offset 4, inside GE2019's range but not its stated default. The Lean file says the witness is "RSA-2048-shaped; it is not a particular RSA challenge modulus", while the kernel inputs use the RSA-2048 challenge N |
| PF-14 | CONFIRMED | Last `requires` line of `main.spec.prog`: `gSep = bits ∧ pieceLen = bits` | - |
| PF-15 | CONFIRMED | `.qec` header declares only `LP24 [[5278,1480,24]]`; `LogicData: (ctrlWire + 1480)/1480 + wExp + wMul` = 13 + 10 = 23; 23 x 5278 = 121,394 = VM `initial_data_qubits`; paper `:230, :758` | The 10 extra blocks follow from `p: wExp + wMul` (M3 patch register) |
| PF-16 | CONFIRMED | My recount on the kernel `.qec` header: X 124..1486 mean 442.3, 366 at most 224; Z 128..1532 mean 710.5, 151 at most 224; only 39 pairs with both at most 224 | Context: paper `:450` is about the memory codes of the other two architectures, and the cited source is `zheng2026high` ("In preparation"). In our compile the weight does not size an ancilla system at all (see Missed 2) |
| PF-17 | CONFIRMED | `rounds=24` on every `extract`/`decode` of merges in the kernel `.qec`; README R1 command; paper `:452, :766` | Per parallel Toffoli layer the compiled clock is 66.243 ms (constant in `qclaInitG.sysprog`) against the paper's 40 ms: 1.66x per layer |
| PF-18 | CORRECTED | Machine file read; 15,834 = 3 x 5278; paper `:520, :763, :780` | The compiled clock already charges the paper's factory: `te/sweep2.sh` sets `FORMALRV_MAGIC_BATCH=1160 FORMALRV_MAGIC_BATCH_NS=240000000`, and the adder gadgets of the `.sysprog` contain the term `240000000*(k)/1160` (4,889 to 9,775 hits per level file). 20,720 Toffolis x 240/1160 ms = 4.29 s is inside the 186.9 s. "Would add 4.5 s (2.4 %)" is wrong. What is true: no factory circuit, no factory space, and the VM has no stock model, so the throughput is compiler-charged and not VM-checked. The lookup files carry no such term (1,023 x 0.207 ms = 0.21 s, negligible) |
| PF-19 | CONFIRMED | 3,822 weight-10 checks (my count); `CainXu2026Codes/README.md` 8,147 and "16 gate slots"; paper `:534, :626`; 5278 + 1899 = 7,177 | The 8,147 figure is under an 11,033-qubit, 16-gate-slot component machine; it is not the kernel's extraction and is not comparable to the kernel run |
| PF-20 | CORRECTED | `grep "prepare \|CCZ>"` in the kernel `.qppm`: only `unaryQROMSegCoh` and `unaryQROMSegCohTop`. `prepare \|T>`: `qclaInitG` 7, `qclaPLevel`/`GLevel`/`CLevel` 14 each, `powerProduct` 28 | In the kernel `.qppm` only the lookup's 1,023 Toffolis use `\|CCZ>`. The adder's 20,668 and the power-product's 52 are still seven `\|T>` each; R1's fuse flags (`FORMALRV_FUSE_TOFFOLI`, `FUSE_CCZ`, `PARALLEL_TOFFOLI`) turn them into `1 magic \|CCZ>` in the `.qec`. VM: `magic \|T>` 0, `magic \|CCZ>` 21,743 |
| PF-21 | CONFIRMED | My model reproduces 268 / 130 / 98 / 86 / 84 and 52.4 / 18.1 / 9.0 / 4.5 / 2.3 s | P = 1160 is literal in the kernel `.qppm` and `.qec` loop bounds (`(n + 1159)/1160`), so changing `factories` in the machine does not re-batch the compiled kernel |

## Things the reader missed

1. **The checking VM refuses the kernel.** `te/VM_STATUS.md` section 2: `LOOP_BORROW_OVERLAP`. Parallel trips
   run surgeries on logical qubits of the same LP24 block at the same instant, up to about 600 checks on one data
   qubit. The 186.9 s exists only in count-only mode. Serialising is recorded as x14.7 per lookup-addition
   (`GAP_LEDGER.md:317`, "H4"). Attribution: the assumption is the AUTHOR's (`main.tex:766`); the missing
   parallel-surgery primitive is OURS.
2. **Our surgery is not an LDPC surgery gadget.** `CainXu2026Kernel.qec` header line 6788-6789:
   `merged2 = canonical_product ... ancillas=1 checks=(base_checks,P*X[a],X[a]) ... distance=unclaimed`. Each
   PPM is measured as one extra check of weight equal to the logical product (hundreds of qubits) with a single
   ancilla, repeated 24 rounds. No gauging graph, no distance claim. The paper's ancilla-size numbers
   (`tab:surgery`, gamma(6P/r)) have no counterpart. OURS.
3. **The paper's own rules do not reach 16.62 s per lookup-addition with a unary lookup (MODEL).** 1,023 serial
   Toffolis x 3 tau_s = 40.9 s; with the paper's deferred-fix-up rule for layers under five Toffolis
   (`main.tex:768`) x 1 tau_s = 13.6 s. Adding the adder (86 x 40 ms = 3.4 s) and factory batches (4.5 s) gives
   21.6 to 48.9 s, i.e. 127 to 287 days over 506,616 lookup-additions, against 97. This quantifies PF-05.
   Caveat: the paper derives 97 days by scaling the balanced runtime by an adder speed-up ratio
   (`main.tex:780`), not by a schedule, so this is our model of its rules.
4. **Each CCZ state occupies three LP24 blocks of one logical qubit** (`LogicalAncilla[...][0]` in
   `qclaInitG.qec`; `factory_ccz output_qubits 15834`). The paper packs P states into five factory blocks at
   rate r. This is the main reason the count-only peak is 72.6 M. OURS.
5. **Draper Toffoli depth vs paper "4 log n".** Table value 4k + 2 = 46 at n = 2048 agrees with the paper's
   about 44; no author gap there.
6. **Padding statement in our own Lean docstring** ("GE2021's circuit, whose padding is ⌈lg(n²·n_e)⌉ + 4 = 38")
   does not match GE2019's printed default (+10). Harmless for resources (418 vs 419 windows) but it is a
   provenance error on our side.

## Unit and arithmetic checks that passed

- 97 d x 86,400 / 504,192 = 16.62 s (16.54 s at 506,616).
- 186.888 s x 504,192 / 86,400 = 1,090.6 d.
- 72,582,860 / 102,000 = 712x.
- Adder 10.64 s is consistent with 88 batch steps x 66.243 ms (5.83 s) + 4.29 s factory wait + CNOT layers.
- 8 x 15 x n_batch = 240 cycles at n_batch = 2; 1 ms per cycle gives 240 ms.
