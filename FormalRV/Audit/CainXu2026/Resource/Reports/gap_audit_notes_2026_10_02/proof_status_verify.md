# proof_status_verify: adversarial check of the `proof_status` findings

Date 2026-10-02. Read-only. No lake/lean/dune/compiler/VM run. Checks: source reading, file mtimes,
the reader's scan script re-run, and one small Python re-derivation of every number.
Paths are relative to `C:\Users\yezhu\Documents\FormalRV`; AUDIT = `FormalRV/Audit/CainXu2026`.

## Verdict summary

| id | verdict | one-line reason |
|---|---|---|
| PS-01 | CONFIRMED | theorem and hypotheses as described; proof status inferred from oleans, not rebuilt |
| PS-02 | CORRECTED | `requires` holds at the point, but no top theorem is instantiated there, and the proved context cannot meet their other hypotheses as it stands |
| PS-03 | CONFIRMED | statements match; line numbers in the reader's refs are off |
| PS-04 | CORRECTED | hypotheses right; add that none of them is discharged at the CainXu point (Gidney2025 has such a file, CainXu does not) |
| PS-05 | CONFIRMED | counts and handoff quote check; rates are illustrative |
| PS-06 | CORRECTED | counts right (27/49, 2 toy points); "28 of 28" is not stale; the adder leaf holding 95% of the Toffolis is proved, only the composition is missing |
| PS-07 | CONFIRMED | |
| PS-08 | CORRECTED | arithmetic exact; attribution is mixed, not pure AUTHOR |
| PS-09 | CONFIRMED | arithmetic exact; add that 6,060 of the wires are unrecycled exponent bands |
| PS-10 | CONFIRMED | |
| PS-11 | CORRECTED | "0 Lean theorems for `.qppm -> .qec`" is too strong: a general Lean rulebook exists; none is applied to the kernel artifact |
| PS-12 | CONFIRMED | and stronger: the machine's capacities are set to 1e12, so nothing could be refused |
| PS-13 | CONFIRMED | |
| PS-14 | CORRECTED | owner is OURS, not OPEN; 5.1e6 is cost units, the rotation count is 2,553,828 |
| PS-15 | CORRECTED | the stale file is on the import path of the top theorem |
| PS-16 | CORRECTED | score is a judgement; two inputs to it change (d up, b down); about 40% still |

## Per-finding detail

### PS-01 CONFIRMED
`AUDIT/Semantic/FullState/Top/Semantic.lean:50` `cx_top_semantic`, gated by `#verify_clean` at
line 536. Hypotheses: `hv`, `hargs`, `hrecord`, `hTT`, `hTB`, `hT`, `hB`, `hreq`. Conclusion:
`SemanticAt sTop ...`, with the outcome bound `1 - ehTail - 1/2^ehB` (lines 452-534).
Scan re-run: 101 files, 0 hits in AUDIT; 0 in `Descent` (87), `QParamPPM` (52), `Shor/Witness` (18),
`Shor/EkeraHastad` (14). `PaperPointRequires.req` uses `decide +kernel`, which is kernel reduction,
not `native_decide`. `qppm_kernel_rfl` is defined in `FormalRV/QParamSpecPPM/KernelSyntax.lean:13`.
The "58 rows" count rests on `AUDIT/Semantic/FullState/README.md`; I did not open each row either.

### PS-02 CORRECTED
Confirmed: `params` (lines 77-88), `req`, `requires_holds` (line 179), `top_requires_holds` (183),
`success_bound_at_point` (169). The reader's line numbers 163/171/176 are wrong.
`4^9 * 506,616 <= 2^38` holds and `4^10 * 506,616 <= 2^38` fails, so ehB = 8 is the largest.

Correction: the file proves the `requires` at `PaperPointRequires.context` and an arithmetic
inequality. It does not instantiate `cx_top_semantic` or the printed-spec theorem there, and no
other file does (grep for `top_requires_holds` / `PaperPointRequires` outside the file: no consumer
in AUDIT). At that exact context three other hypotheses fail:
- `hrecord` needs `c.recBase = ctrlWire + 1 = 57,865`; `context` sets only `vars` and `arrs`, and
  `Ctx.rbase` defaults to 0 (`FormalRV/QParamSpec/QParamExpr.lean:87`,
  `QParamAst.lean:76 def Ctx.recBase (c) := c.rbase`).
- `hsyn` needs `synthEps[k] >= ctDepthEps k`; `context` has no `synthEps` table, so the lookup is 0.
- The layout chain needs `ctrlWire+1+recSlots <= D <= ab <= mb <= ma < dim`, but `params` sets
  `dim = 57864 + 1 + recSlots` exactly, so no `D, ab, mb, ma` exist.
These look dischargeable by a modified context (larger `dim`, `rbase` set, tables appended), which is
what `FormalRV/Audit/Gidney2025/Semantic/Validation/PaperPointEndToEnd.lean` does for Gidney2025
(`paper_point_meets_spec_e2e`, `paper_point_meets_printed_spec`). CainXu has no such file. So
"0.99 proved at the RSA-2048 point" should read: the `requires` is satisfiable there and the bound
evaluates to at least 0.99; the theorem carrying that bound is not instantiated at the point.

### PS-03 CONFIRMED
`ArtifactIsTheCompilation.lean:44,49` as stated. `EndToEnd.lean` `artifact_meets_spec_e2e` as stated.
`PrintedSpec.lean` actual lines: `noise_tables` 209, `noise_program` 215,
`artifact_meets_printed_spec` 265, `success_probability_value` 395 (the reader gives 174/182/232/355).
`ct_budget_le` (`FormalRV/Descent/Passes/CliffordTEndpoint.lean:70`): budget `<= 2/10^9 * countAll`.

### PS-04 CORRECTED
All listed hypotheses are in the statement (`PrintedSpec.lean:265-297`). `E = 1.81e-4` appears only
for GE2021 (handoff line 68) and for an illustrative point in `docs/design/PROG_TO_QPPM_PASSES.md:858`.
No CainXu value found. Addition: see PS-02. For CainXu none of `hrecord`, `hsyn`, `hwL`, `hwT`,
`hfuel` or the layout is discharged at the paper point, whereas Gidney2025 has that instantiation.

### PS-05 CONFIRMED
`CainXu2026.qppm/CainXu2026.qppm` lines 9-10: `NL_qclaInitG = Σ k < n . 56`, `NT_qclaInitG = Σ k < n . 7`.
56 * 11,078,678,128 = 6.204e11; 7 * ... = 7.755e10. Handoff lines 69-73 quote confirmed, including
"N_L ≈ 10^13". Paper lines 370 and 198 quotes verbatim. Caveat kept: 1e-11 is a per-cycle block error
rate of the lp memory and 1e-10 is a CCZ-state rate, so using them as pL and pT is illustrative only.

### PS-06 CORRECTED
Counted: 50 spec files declare `resource` (49 gadgets + main); 9 gadgets do not. 28
`*_R_count_parsed_holds` theorems = 27 gadgets + program. Program at two points
(`Program.lean:1754` and `:2269`), the first inadmissible (`:1804`). Status.lean quote confirmed.
Corrections:
- Status.lean "PROVED (28 of 28) — but the last one AT ONE POINT" equals the 28 theorems found, so
  the numerator is current. Stale items are the denominator (49 gadgets now declare `resource`) and
  the in-text "31", "32", "thirty-three".
- "The unproved tier carries over 99.8% of the Toffoli count" overstates. The leaf that holds 95.1%
  of the Toffolis, the QCLA runway adder, has a proved column for all arguments
  (`qclaRunwayAdd_R_count_parsed_holds`, `qclaRunwayAddC_...`, `Loops.lean:2556,2570`). Missing is
  the weld of the composites that call it (`unaryQROMSegCoh`, `cxLaAt`, ..., `cxModExp`), i.e. the
  multiplicity 506,616 and the QROM/phase-up 4.9%.
- The Resource files carry `#print axioms` (Status.lean:176 on), not `#verify_clean`, so they are
  not build-gated the way the Semantic files are. The source scan still finds no `sorry`.

### PS-07 CONFIRMED
`ResourceProof.lean` lines 30-36 verbatim. Paper lines 760 and 228 verbatim.

### PS-08 CORRECTED
Arithmetic re-derived: ipToff(2086) = 20,758; toffLookupAdd = 21,833 (adder 95.08%, QROM 4.69%);
506,616 lookup-additions; chain 11,060,947,128; coset prep 17,731,000; total 11,078,678,128.
GE2019 formula (`Library/1905.09749/source/main.tex:78`, verbatim) at n = 2048 gives 2.624e9; ratio 4.22.
Attribution correction. The paper does use the per-layer Toffoli counts of the carry-lookahead adder
when it turns depth into time: main.tex:770 "At each step, the maximum possible number of Toffolis
are implemented, corresponding to either $P$ (consuming a full factory) or the number of remaining
Toffoli gates in the current Toffoli layer". So "never counts the extra Toffolis" is too strong.
What the paper omits is a total Toffoli count for this circuit and any error budget over it (its
90% budget formula at line 224 is stated for the balanced architecture). That omission is AUTHOR.
The number 1.108e10 is OURS and holds only for our program (full-width 2,086-bit in-place QCLA at
every one of 506,616 lookup-additions); it is not a property of the paper's unspecified circuit.
Evidence level stays MODEL (closed form; circuit weld at toy points only).

### PS-09 CONFIRMED
Bases in `params` give 3*4,173 + 418*84 + 2,086 + 2,087 + 3,030 + 3,030 + 1 = 57,865.
zoneStride(5,5) = 84 (`CainXu2026.prog` define). Paper rule: 6,189 + 2,026 = 8,215; ratio 7.04.
Addition: besides the 35,112 address-zone wires, 6,060 wires are two exponent bands. GE2019 recycles
exponent qubits (see PS-14), so these are also ours.

### PS-10 CONFIRMED
main.tex:218, :721 verbatim; 11,033 and 13,255 at main.tex:69-70, :618.

### PS-11 CORRECTED
Confirmed: no `.lean` file under `FormalRV/` names `CainXu2026Kernel`; README statements (scratch
forks, 15 R1 flags, 24/24 and 10 mutants, "not the canonical ones"); handoff line 57 "R2 output".
Correction: a general Lean rulebook for `.qppm -> .qec` exists, `FormalRV/Compile/Passes/` (about 55
modules, headline `EndToEnd.compile_sound`, `Certify.compile_sound_certified`). Its README (lines
108-127, 317-320) says the program-level `CainXu2026` R1 output validates against the rules. I could
not confirm that: the cited folder `FormalRV/Examples/CompilerExport/KernelChecked/` is not in the
working tree, and the program-level `CainXu2026.qec` is deleted there. Either way it concerns the
older whole-program `.qec`, not the PBC kernel with 15 fusion flags. So: general theory exists,
nothing applied to the artifact behind the timing figure.

### PS-12 CONFIRMED (strengthened)
`AUDIT/Resource/System/CainXu2026.vm.json`: `status: LOCATION_COUNT_ONLY`,
`full_resource_validation: false`, `location.mode: "count_only: capacity and budget checks skipped"`,
`allocation_lifetimes: not_validated_structured`. Peak 72,582,860; decoders 6,983; runtime
186,888,087,444 ns. In addition the machine file sets `qubits`, `decoders` and `max_parallel_gates`
to 1e12 each, so even a checking run could not refuse on those axes. Factories = 1,160.

### PS-13 CONFIRMED
`CainXu2026.qppm/qclaInitG.qppm` body: `prepare |T>` with Z/X measurements and `|Y+>` fixups per CCX.
No `CCZ` outside the header of the proved `.qppm`; `CCZ` appears in the kernel `.qppm`.

### PS-14 CORRECTED
Arithmetic: sum over p < 3,029 of (p mod 2026) = 2,553,828 controlled rotations. 6,054 T-count units
cover the 3,027 depth-1 ones; `rot` = 2 * sum max(len-1, 0) = 5,101,602 units, two per remaining
controlled rotation. So "5,101,602 controlled rotations" should be "2,553,828 controlled rotations,
priced as 5,101,602 rot units".
Owner: OURS. `cxIQFTRead.prog` is a coherent ladder `ctrl expWire+u: Rz(...)` over a fully held
exponent register. The circuit the paper cites for this architecture uses the semiclassical
transform with recycling: `Library/1905.09749/source/main.tex:528` "the quantum Fourier transform
(QFT), can be implemented semi-classically ... and interleaved with the controlled modular
multiplications", and :608 "$O(\lg n)$ qubits to hold the part of the exponent needed". That costs
about 3,029 classically controlled single-qubit rotations, not 2.55 million controlled ones.

### PS-15 CORRECTED
mtimes re-measured: 101 sources, 0 missing oleans, 1 stale: `Semantic/Arithmetic/QCLA/QclaBands.lean`
(source 10-02 08:41, olean 10-01 21:57). It is imported by `QCLA/QclaCarry.lean`,
`FullState/Qcla/Leaves.lean` and `Preparation/Prep.lean`, so it sits under `cx_top_semantic`. The
dependents' oleans were built against the older text. Whether the 08:41 edit changes a statement is
not known (the file is untracked, so git gives no diff).

### PS-16 CORRECTED
The 40% is the reader's judgement and says so. Two inputs move: (d) is not 0, since a general Lean
`.qppm -> .qec` rulebook exists (unapplied to the kernel artifact); (b) should lose a little, since
the compilation theorems are not instantiated at the CainXu paper point. Net about the same.

## Missed by the reader

1. No point instantiation for CainXu (see PS-02). Gidney2025 has `PaperPointEndToEnd.lean`; CainXu
   does not.
2. The timing kernel runs at a different parameter point from the proved one.
   `AUDIT/Resource/System/CainXu2026.inputs`: bits = 2077, cm = 29, numWinMul = 416, nA = 2020,
   ehM = ehL = 1010, g = 3, Ninv = 1, accBase = 8310 = ancZone. Proved point: bits = 2086, cm = 38,
   numWinMul = 418, nA = 2026, ehM = 1023, ehL = 1003, g = 5. The inputs fail the top `requires`
   (`N*Ninv % 2^bits = 1` with Ninv = 1; `cxLayout` needs `addrZone + numWinMul*84 <= accBase`,
   i.e. 47,409 <= 8,310). The kernel is one `cxLaAt`, so the top `requires` does not bind it, but the
   README's 504,192 lookup-additions is 2*606*416, not the proved point's 506,616. Effect on the
   headline is small: 186.888 s * 506,616 = 1,095.8 d against the README's 1,090.6 d.
3. VM machine capacities are 1e12 (see PS-12), and `magic_state_latency_ns` is 1,000 ns.
4. The `.vm.json` reports `records_read_unwritten: 5,314,904,872,516` and
   `records_never_read: 220,299,635,642`; the README's classical-memory warning does not mention them.
5. The exponent register is not recycled in our `.prog` (see PS-09, PS-14).
6. Resource files are not `#verify_clean`-gated (see PS-06).

## Could not confirm
- Any Lean build result (nothing rebuilt).
- The `Compile/Passes` README claim that `CainXu2026` validates in the kernel.
- That each of the 58 gadget rows has its own theorem (README claim plus transitive use only).
