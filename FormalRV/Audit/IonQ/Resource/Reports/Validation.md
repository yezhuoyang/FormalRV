# IonQ 2026: what was run

[Paper guide](../../README.md) · [Resource](../README.md)

Run on 2026-11-15 at commit `685212c48`, on macOS (OCaml switch `qccd-release`, Lean 4.29.1); the sections
dated 2026-11-16 on branch `audit/ionq` (based on `187a03540`, uncommitted). No resource verdict of the paper
is here: its program has no listing. The VM verdicts below are of component checks of the cat-state
measurement.

## Source regression

```sh
dune build --root compiler ./analysis/ionq_source/ionq_source_cases.exe
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe
```

Output:

```text
ionq source: Toffolis record 150306, division replay 272252, multiplication replay 272252
ionq source: point addition without lookups 1207292 Toffolis; 1476 wires at a window of 3 bits
ionq source: 20542 cases; Toffolis add 352, subtract 480, negate 95, square-subtract 58493
ionq source: the top requires holds at the paper's parameters: 48 clauses, 1506 logical qubits, 51282384 wires and records
```

What the cases are:

| Part | Field | Check |
|---|---|---|
| 1 | `2^10 − 3` | modular addition and subtraction on 8,192 pairs of 10-bit values, canonical or not, and the negation of every value, against the integer models, the phase included |
| 2 | — | the squarer and its inverse on every input of 2 to 7 bits |
| 3 | `2^20 − 3` | the square-subtract on 1,200 pairs against the integer model; exact whenever the model drops no carry |
| 4 | `2^10 − 3`, `2^20 − 3` | record, division or multiplication replay, unrecord, on 600 inputs against the integer models; exact whenever the record stays in its registers and no carry is dropped |
| 5 | `secp256k1` | each modular operation, the square-subtract, the in-place division and multiplication on random canonical inputs: the exact field operation, a clean phase, every other qubit zero |
| 6 | `secp256k1` | the point addition with a window of three bits on three random accumulators and tables: the sum on the curve, the address unchanged, every other qubit zero, a clean phase |
| 7 | `secp256k1` | every conjunct of the top `requires` (48 clauses, the quantified one at each of its 135 values; the group order `ordR` is secp256k1's, the outcome clause's bound `pGoodNum/pGoodDen` the paper's mean `553/1000`) at windows of 16 bits after a first lookup of 18 and 28 point additions, the record budgets at the least values the clause admits, in big integers |

Part 7 was added on 2026-11-16 and found two conjuncts false at the paper's parameters. Both were layout
conditions written stronger than the program needs: `nb + 4 + kap + rho + hw + gw ≤ gM` (455 against 346) for
the square-subtract's scratch register, which is used on `max(kappa, rho, gwid)` qubits, not on their sum;
and `5·gG + 2·(nb + gPad + 3) ≤ 2·gM` (1,262 against 692) for the history of the binary GCD, which is stored
in the qubits its two registers free step by step. They are now `nb + 4 + kappa ≤ gM`, `nb + 4 + rho ≤ gM`,
`nb + 4 + gwid ≤ gM` and, for every number `t` of stored groups, `min(nb + 2, nb + gPad + 2 − ⌊3000t/1413⌋) +
⌈5t/2⌉ ≤ gM` (written as a disjunction); the last holds with equality at `t = 133` and `134`, which is how
`gM = 346` was chosen. Before the correction the top row said nothing at the paper's parameters.

That the conditions suffice for the layout is now proved in Lean, at every parameter point
([admission](../../Semantic/Compilation/README.md#admission)). The proof changed the source in two places the
same day ([semantic guide](../../Semantic/README.md), last section). Four clauses of the `requires`: the
budgets `bSq` and `bAff` are bounded by the records the gadgets write, and two clauses are new (the GCD's
register keeps two wires to its last step, and its tape's last group lies in the registers); the paper's point
is unchanged. And the lookups' phase fix: its five `Z` gates an address under a parity of records, a form the
certified chain does not admit, are written as two `X` on the lowest address wire around `CZ` gates. Part 6
checks the new form: no phase is left (also on 24 seeds over the eight addresses, run once), and the check
fails when one of the two `X` is removed.

A window of three bits changes the lookups only (eight table points instead of 65,536); the arithmetic of
the point addition runs at 256 bits.

## Failure rate from the integer models

```sh
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe --failure-rate 1000000
```

```text
division: 1000000 runs, record 17, value 0, phase 0
multiplication: 1000000 runs, record 10, value 0, phase 0
```

`record`: the record left its registers or did not end at `(1, 1)` after 402 steps. `value`: the replay's
result or its cleared register is wrong. `phase`: a truncated phase comparison differs from its carry. The
paper reports 21 failures in 10⁶ samples for each operation of its circuit (Appendix, "Approximate in-place
multiplication and division"); the two circuits differ in the choices listed in the paper guide.

## The Lean failure predicates of the recorded GCD, sampled

```sh
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe --gcd-fraction 1000000
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe --gcd-structured
```

```text
record (Lean RecExact and RecGen): 1000000 inputs u, 17 fail; Clopper-Pearson bound at 1 - 2^-129: 0.000140
division (Lean DivOk): 1000000 pairs, 17 fail (record 17, replay 0, signs 0); Clopper-Pearson bound at 1 - 2^-129: 0.000140
multiplication (Lean MulOk): 1000000 pairs, 17 fail (record 17, replay 0, signs 0); Clopper-Pearson bound at 1 - 2^-129: 0.000140
record (Lean RecExact and RecGen) on structured inputs: u = 1..2000: 1989 fail; p - u: 2000 fail; u = 2^k, k < 256: 219 fail
```

`analysis/ionq_source/ionq_gcd_pred.ml` transcribes the Lean predicates definition by definition, with the
Lean names beside each: the record of `u` (`Run/GcdRound.RecExact`, `Failure/GcdCount.RecGen`; their failures
are `Failure/GcdCount.RB`, the premise of `ionq_mean_success_at_point`) and the division and multiplication of
`v` by it (`Failure/Window.DivOk`, `MulOk`; their failing pairs are `QD`, `QM`, the premises of
`ionq_mean_at_point_masks`). A one-off comparison with Lean's evaluation of the same definitions (fields of
10 bits: the record, the replays' registers, every step predicate and the whole predicates) found no
difference. The replays never fail in the sample, as `Failure/GcdCount.card_QD_le` and `card_QM_le` bound
them by `401·2^226` of the `p` inputs per record; the records fail on a fraction whose Clopper–Pearson bound at
the paper's confidence lies below the paper's `0.000149304`. A sample is evidence, not a proof: `RB` is a
property of the binary GCD of `p` and `u` over `2^256` inputs, and the structured inputs show that its
failures exist.

## Logical measurements

```sh
dune build --root compiler ./analysis/system_sensitivity/prepare_mapped_qppm.exe
compiler/_build/default/analysis/system_sensitivity/prepare_mapped_qppm.exe FormalRV/Audit/IonQ/IonQ.prog --ccx-open -o OUT.qppm
```

The source checks pass, 207 mapped calls are inlined, and the output is 1,896,787 bytes with MD5
`942e58dafcb39868d87d82474660e2d1` (the source of 2026-11-16 after the admission proof's two changes); it is installed as the stage folder
[IonQ.qppm](../../IonQ.qppm/sources) (80 gadgets, `scripts/program_sources.py split`, which needs Python 3.10
or later). On 2026-11-15 the same program compiled to 12,190,314 bytes: the modular addition, subtraction and
negation placed on separate registers were inlined at each of their calls with the caller's long base
expressions, and the six-qubit compression of the GCD's history at each of its twelve calls; they are now
gadgets written on their registers ([semantic guide](../../Semantic/README.md), last section).

## Lean

```sh
LEAN_NUM_THREADS=2 lake build FormalRV.Targets.IonQ
```

builds (2026-11-21, 4,721 jobs, every theorem accepted by `#verify_clean`):
- the parsed source (`Semantic/Bindings/Source.lean`, about four minutes; Lake does not see a change of
  `IonQ.prog` or of `IonQ.qppm`, so after an edit of the source delete
  `.lake/build/lib/lean/FormalRV/Audit/IonQ/Semantic/Bindings/Source.*` and
  `.lake/build/lib/lean/FormalRV/Audit/IonQ/Semantic/Compilation/{Artifact,SpecText}.*`);
- the four modules of `Resource/Logical`;
- `Semantic/Success`: `ApproximateOracle`, `IdealOracle`, `PaperPoint`, `ReadoutOracle`, `ProgramOracle`,
  `ExactReading`, with the shared modules they rest on: `FormalRV/QPE/QPETwoNearest.lean`,
  `FormalRV/Shor/DiscreteLog/{TwoRegister,GoodEvent}.lean` and
  `FormalRV/Audit/Semantic/Shared/Readout/Semiclassical/Blocks/{Step,Loop,Amplitude,Read,Norm,Controls,ControlChannel,Lower,Exact,WellFormed}.lean`
  (a few seconds each; the first build of the shared readout's imports takes about ten minutes);
- `Semantic/Composition`: `Contracts`, `Lower`, `Top`, `Event`, `Requires`, `Row` (2 to 4 s each);
- `Semantic/Compilation`: `Inlined` (5 s), `Artifact` and the eight files of `ArtifactPins` (6 to 15 s each),
  `ArtifactIsTheCompilation`, `SpecText` (17 s), `EndToEnd` (12 s), `PrintedSpec` (32 s, its kernel checks of
  the count tables included), `Callees` (10 s), `StochasticSuccess`, `MeanSuccess`, with
  `FormalRV/Descent/Passes/Budget/HeadReadoutBudget.lean`,
  `FormalRV/Descent/Passes/Ground/{GroundLowers,GroundFresh,GroundControl}.lean`,
  `FormalRV/Descent/Passes/Admit/ControlContract.lean` and
  `FormalRV/QParamSpec/Hoare/Frame/ProjectorParity.lean`;
- `Semantic/Compilation/Control`: `Contracts`, `Leaves` (9 s), `Arithmetic` (21 s), `Lookups` (7 s),
  `Affine` (25 s), `Top`;
- `Semantic/Compilation/Exact`: `Contracts`, `LookupWords`, `Lookup` (6 s), `FirstWindow`, `Addition`,
  `Model`, `ModelAdd` (84 s), `Curve`, `AddValue`, `AddAdmit`, `IntEvent`, with
  `FormalRV/Descent/Passes/Ground/{GroundKraus,GroundExec}.lean`,
  `FormalRV/Descent/Passes/MapInline/MapInlineExec.lean` and
  `FormalRV/QParamSpec/Hoare/KrausWords.lean`;
- `Semantic/Compilation/Run`: `Leaves`, `Adder`, `Compare`, `ModAdd` (20 s, 5 GB), `ModSub`, `ModNeg`, `Release`, `Slices`, `ProductB`, `ProductC`, `Accum`, `HsG`, `ProductCMinus`, `Square` (9 s), `SquareValue`, `Frame`, `SquareSub` (30 s, 6 GB), `GcdLeaves`, `GcdFlags`, `GcdCompare`, `GcdStep`, `HalveMod` (18 s, 4 GB), `ZeroPSwap` (16 s, 4 GB), `GcdDivAdd`, `GcdDivStep`, `GcdMulStep` (8 s, 5 GB), `GcdGroup`, `GcdRecord` (6 s, 4 GB), `Parts`, `GcdDivSlot`, `GcdDiv`, `GcdMul` (6 s, 4 GB), `Lookup` (7 s, 4 GB), `PfChain` (8 s, 4 GB), `PhaseFix` (7 s, 4 GB), `AddMask`, `ModParts`, `GcdParts`, `Affine`, `AffineAdd` (48 s, 5 GB), `Live`, `ModArith`, `SquareArith`, `GcdArith`, `GcdValue`, `GcdRound`, `GcdSign`, with
  `FormalRV/Descent/Passes/Ground/GroundRun.lean`,
  `FormalRV/QParamSpec/Basis/Arithmetic/CarryAddBridge.lean` and
  `FormalRV/Audit/Semantic/Shared/Arithmetic/MeasuredAdder/{WireLabels,Segments}.lean`;
- `Semantic/Compilation/Admission`: `Lit`, `Contracts`, `Leaves`, `Adders`, `SquareParts`, `Square`, `Gcd`
  (20 s to 2 min each), `Affine` (about 5 min, under 5 GB), `TopReq`, `Top`.

The theorems, in the order they compose:

| Theorem | Statement |
|---|---|
| `qpe_prob_two_nearest` | the two estimates on either side of a phase have probability at least `8/π²` |
| `dlog_good_outcome_prob_ge` | Mosca's bound `((r − 1)/r)·(8/π²)²` for registers of any two widths |
| `prob_dlogOracle`, `ideal_good` | the ideal oracle has that distribution, and reads a good pair with at least that probability |
| `expected_prob` | approximate oracles under random masks: `(max 0 (√P − 2p))²` |
| `paper_oracle_success` | at 257 and 209 bits on `secp256k1` with `p_f ≤ 0.03346`: at least `0.553` |
| `blk_readout`, `readout_is_oracle` | the recycled, semiclassical readout over any measuring windows is the two-register transform of the work states |
| `blk_of_controls`, `windowed_controls_good` | the bound for windows that preserve trace, avoid the readout's records and read the exponent wires as controls |
| `readsAsControl_iff_chan` | a command reads a wire as a control exactly when its channel commutes with the wire's basis projectors on either side: a property of the channel |
| `blkU_exact`, `exists_reading`, `exact_controls_good` | windows exact on their admitted inputs leave orthonormal work states by group element; the bound from the windows' contracts |
| `program_body`, `prog_lower`, `c_eval_iqProgCom` | `IonQ.prog` is pinned to its parse and lowers to the flag's flips around the shared window loop |
| `iq_windows_success`, `iq_top_success` | the mean over the masks of the lowered programs' probability of a good pair |
| `event_holds_iff`, `eventProb_eq_band` | the parsed outcome clause is the good-pair event on the two record words |
| `iq_row`, `iq_top_semantic` | the parsed program meets its parsed row (`assumes`, `ensures`, `outcomes`) |
| `libK`, `main_admitCall_of_requires` | every gadget of the inlined source meets its admission contract, and the program body is admitted at every point meeting the row's `requires` |
| `callLowers`, `callTracePres`, `callFreshAbove`, `callChanPar` | an admitted call site lowers, to a command that preserves trace and acts below the data width; one that meets the control judgment for a wire reads the wire as a control |
| `SrcEquiv.kraus`, `GAt.call_kraus` | the regrouping of a call's body keeps the Kraus operators, in order |
| `qrom2_computes`, `first_exact` | a lowered call of the lookup computes on basis words at every depth; so the first window is exact for every model that reads the lookup's words |
| `exec_sound`, `exec_kraus`, `mapInline_exec`, `add_exact` | every Kraus operator of the command a source lowers to is a run of the reference interpreter on words, on its own tape of outcomes; the run of an authored source with its placed calls is the run of its map-inlined form; so the window of each point addition is exact for every model that reads the point addition's runs on `IonQ.prog` as written |
| `libKC`, `iq_windows_ok` | every gadget meets its control contract; so the program's two callees lower to windows that preserve trace, never touch the readout's records and read the exponent window wires as controls |
| `artifact_meets_spec_e2e` | `IonQ.qppm` meets the row within the certified synthesis budget |
| `andRelease_run`, `xClear_run`, `addNoCarry_run`, `addCarry_run`, `localAdd_run` | the runs on words of the AND release, the register cleared by `X` measurements and the measured adder of `IonQ.prog`, under any placement: the adder leaves the sum on the target and the coefficient `(√2/2)^(n − 1)`, with the carry out kept on its wire for `iqAddCarry`; `iqLocalAdd` is the adder under the map `triPad` |
| `cmpReverse_run`, `mbuLT_run` | the measured comparison `iqMbuLT`: a wire that holds `h` is released by measurement, and the coefficient is `(√2/2)^(d + 1)·(−1)^(o ∧ (h ⊕ κ))`, `κ` the carry out of the first register plus the complement of the second |
| `xorConst_run`, `cxConst_run`, `wrapAdd_run`, `modAddAt_run` | the approximate modular addition `iqWrapAdd` on words: the target becomes `wrapVal`, every other register is left as it was, and the coefficient is `(√2/2)^(w + kap + del − 1)·(−1)^(o ∧ (wrapCarry ⊕ wrapCmp))`; `iqModAddAt` is that gadget on a whole register |
| `complAt_run`, `subAt_run` | the modular complement `iqModComplAt` (the register becomes `complVal`, no sign) and the subtraction `iqModSubAt` (the second operand becomes `subVal`; the only sign is the wrap addition's) |
| `topEqLow_run`, `andLadder_run`, `andLadderRelease_run`, `negAt_run`, `modulus_top_eq_low` | the modular negation `iqModNegAt`: the register becomes `negVal`, and the ladder of ANDs is released with no sign when the top `tau` bits of `2^n − K` equal its low bit, which an odd `K ≤ 2^(n − tau)` gives |
| `complC_run`, `localAddAt_run`, `localSub_run`, `wrapSub_run` | the squarer's slice arithmetic: `iqComplC` (the constant added into the target's low bits, then the target complemented; no sign), `iqLocalAdd` (a padded slice added into a window of the target), `iqLocalSub` and `iqWrapSub` (complement, add, complement; the only sign is the wrap addition's) |
| `Rel.bind`, `addBDigit_run`, `addBDigits5_run`, `addBPlus_run`, `addBMinus_run` | runs made of releases compose by their counts; a digit of the product adds or subtracts the slice by a program constant; `iqAddBPlus` and `iqAddBMinus` are the wrap addition or subtraction and five digits, the target `digitsVal … 5` of the wrap result, the only sign the wrap addition's |
| `SRel.bind`, `addCDigit_run`, `addCDigits5_run` | signed runs of releases compose, their signs multiplying; `iqAddCDigit` is the wrap addition or the wrap subtraction of the slice's low `n − d` bits by a program constant, and five of them one after the other carry the XOR of their signs |
| `accIte_run`, `acc_inv`, `hsCompute_run`, `hsUncompute_run`, `hs_roundtrip`, `gCompute_run`, `gUncompute_run`, `g_roundtrip` | the scratch registers `H` and `G` of the high half are filled by five accumulating digits each and emptied by the same digits in reverse with their signs flipped; modulo `2^hw` and `2^gw` the uncompute restores them |
| `addCMinus_run` | `iqAddCMinus`: the wrap digits with their signs flipped, the scratch registers computed, `G` subtracted from the target's low window, the scratch registers uncomputed: the target holds `cmVal`, `G` and `H` are clear again, and the sign is the wrap digits' |
| `squareStep_run`, `squareUnstep_run`, `square_run`, `squareInv_run`, `sqInv_sq` | the squarer's triangle: a step subtracts its addend from a window of the square between two fans of `CX` gates, the squarer is the first subtraction, a sign extension and a step for each bit below the top, and a flip of the top bit, with `n(n + 3)/2 − 1` records in order; the inverse adds the addends back in reverse and undoes the squarer on every register |
| `sqVal_zero`, `sqInvVal_sq` | from a clear register the squarer leaves the square of the argument's `n` low bits, and the inverse clears it |
| `cswap_run`, `shrLoop_run`, `shlLoop_run`, `compress6_run`, `decompress6_run`, `gcdStore_run`, `gcdFetch_run`, `cmpAnd_run` | the leaves of the recorded GCD: the controlled swap, the two chains of `CX` pairs that shift a register by one, the reversible map of six flag wires and its inverse, the exchange of five flag wires with the registers' top wires, and the measured comparison that XORs a flag by another flag and the comparison's carry, with no sign |
| `gcdStep_run`, `gcdUnstep_run` | a step of the recorded binary GCD, and the step in reverse, are runs of `D − 1 + tr` releases with no sign: the flags, the shifted sum or difference and the swap are closed forms of the two registers and the flags (`gsA`, `gsW`, `gsM`; `guA`, `guW`, `guM`, `guU`) |
| `halveMod_run`, `doubleMod_run` | `iqHalveMod` and `iqDoubleMod` on a register of `n + 1` wires, a scratch of `2·kap` wires and `kap − 1` records are runs of `kap − 1` releases with no sign; the register ends at the closed forms `halveVal` and `doubleVal` of its number, the scratch clear |
| `zeroPSwap_run` | `iqZeroPSwap` on a register of `n` wires, `tau` ladder wires and `tau` records is a run of `tau` releases with no sign when the top `tau` bits of `2^n − K` equal its low bit; the register ends at `zswapVal`, XORed with `2^n − K` when the control is set and its top `tau` bits equal its low bit, the ladder clear |
| `gcdDivAdd_shaped`, `gcdDivStep_shaped`, `gcdMulStep_shaped` | `iqGcdDivAdd`, `iqGcdDivStep` and `iqGcdMulStep` on the operand, the accumulator of `n + 1` wires, the carries, the two flags and a record slot of `n + 2·kap + del + tau − 2` wires are runs with the descriptions `divAddDesc`, `divStepDesc`, `mulStepDesc` and no sign, on the inputs on which the step's wrap addition has its truncated comparison equal to its carry (`wrapOk`) and, when the step swaps zero and the modulus, for a modulus whose top `tau` bits equal its low bit; the registers end at the closed forms `divAddVal`, `cswapA`, `cswapB`, `mulStepVal` |
| `gcdGroup_shaped`, `gcdUngroup_shaped` | `iqGcdGroup` and `iqGcdUngroup` on the two registers, the six flags, the carries and three record slots of `n + 2 + tr` wires are runs with the descriptions `gcdGroupDesc`, `gcdUngroupDesc` and no sign: the word is `gcdGroupW` (three steps, the flags compressed, five of them stored in the registers) or `gcdUngroupW` (the flags fetched and decompressed, three inverse steps) of the word with the records written, with no hypothesis on the registers' contents |
| `gcdRecord_shaped`, `gcdUnrecord_shaped` | `iqGcdRecord` and `iqGcdUnrecord` on the two registers, the six flags, the carries and `n + 1 + nG·3·(n + 2 + tr)` records are runs with the descriptions `gcdRecordDesc`, `gcdUnrecordDesc` and no sign: the word is `gcdRecordW` (the preparation, the `nG` groups, the two low wires flipped) or `gcdUnrecordW` (the two flips, the `nG` inverse groups from the last, the preparation undone) of the word with the records written, with no hypothesis on the registers' contents; the record supposes the six flags clear before each group, which the listing does not establish |
| `gcdDiv_runs`, `gcdDiv_shaped`, `gcdMul_runs`, `gcdMul_shaped` | `iqGcdDiv` (for `nG ≥ 1`) and `iqGcdMul` (for `nG ≥ 2`) on the operand, the accumulator of `n + 1` wires, the two flag registers, the six flags, the carries and `3·nG − 1` record slots of `n + 2·kap + del + tau − 2` wires are the parts `gcdDivPart`, `gcdMulPart` (`Run/Parts`): from the carries and the records clear, on the words on which no step's wrap addition leaves a sign, a run of releases with the part's description that leaves the part's word, for a modulus whose top `tau` bits are equal; the numbers the registers end with modulo `2^n − K` are not derived |
| `qrom2_run`, `qrom1_run` | `iqQrom2` and `iqQrom1` of `e` address wires, on words with the ancillas and the `2^e − 1` records clear, are runs of `2^e − 1` releases with no sign: the outputs XORed by the tables' entries at the address when the control is set (`lookWord`), the ancillas clear again, the records the tape's outcomes in order |
| `pfStep_run`, `pfFinish_run` | `iqPfStep` at the counter `s < 2^L` moves the chain of ANDs from `s − 1` (none for `s = 0`) to `s` with `pfT s L` releases into its slot, no sign; `iqPfFinish` releases the chain of `2^L − 1`, `L` releases, the ancillas clear |
| `phaseFix_run`, `phaseFix_sign`, `clearSign_recPar` | the repair loop and `iqPfFinish` from clear ancillas and records are a signed run; its sign is the control's AND with the five parities of the clearing records against `Tx`, `Ty`, `T3`, `Tx`, `Ty` at the address, which is the sign a clearing leaves on a register that holds the entry under the control |
| `qrom2_runs`, `qrom1_runs`, `modAddAt_runs`, `subAt_runs`, `negAt_runs`, `addMask_runs`, `squareSub_runs`, `gcdRecord_runs`, `gcdUnrecord_runs`, `gcdDiv_runsW`, `gcdMul_runsW` | each unsigned call of the point addition is a part in its slot of records on the shared carries (`n + 1` of them): its description, its change of the data off the records, the words on which it leaves no sign |
| `steps_run`, `steps_trk`, `steps_far`, `steps_sign`, `affSteps_par`, `affineAdd_run` | the point addition on words: its 23 steps as a chain of parts in their slots and five clearings into the far records, then the phase repair; on a word with the carries and records clear, whose data meets the parts' conditions, leaves the lookups' ancillas clear and holds each table's entry under the control where it is cleared (`AffHold`), a run with the chain's description and the repair's and no sign: the clearings' signs are the parities the repair reads from their records |
| `addMask_run` | `iqAddMask` on a word with the mask register, the carries and the records clear: the coordinate becomes `wrapVal` of the mask and the coordinate, with the wrap addition's sign and records; the mask register clear again |
| `sqLow_run`, `sqHigh_run`, `sqCross_run`, `squareSub_run` | the square-subtract on the inputs on which every wrap addition's truncated comparison is its carry: each part computes a square, adds and subtracts it into the target and uncomputes it, with no sign left; the target holds `squareSubVal`, every other register is as it was, and the run's live tapes, releases, tape positions and records are the description `squareSubDesc`, which does not depend on the data |
| `artifact_meets_printed_spec` | `IonQ.qppm` meets its own printed row, `E + 2·L` |
| `success_probability_with_faults`, `expected_runs_printed` | the printed `success` and `shots` lines |
| `ionq_mean_success` | the mean over the masks of the artifact's success under stochastic faults |
| `iq_first`, `iq_add`, `iq_contracts`, `iq_curve`, `ionq_mean_success_runs` | the callees' contracts hold for the model the runs define (data: the quantum wires; rest: the records; a point addition admits the data on which its chain meets its conditions, its step the chain's data): the first lookup's words, and the point additions' runs, zero off the tapes whose tags agree with the outcomes (the all-false tape among them), with a coefficient of releases alone, a clean word with the model's data and the records a function of the tape; and, on exact windows, the data the point the read bits stand for on the curve (`iq_curve`: data equal exactly when `a + dlog·b` is congruent modulo the generator's order); so the mean bound holds with `hp` for that model and `Λ` left |
| `mean_at_point`, `runs_at_point` | `0.4066` and at most `2.46` runs at the paper's figures |
| `ionq_mean_at_point` | the artifact's mean success at the paper's point, at least `0.4066` at a failure rate `0.03346` (`0.4065` at `0.03353`), with the callees' contracts and the curve discharged: left are the failure rate of the model the runs define, the budget `0.30731`, the curve's facts and four facts of the point |
| `Failure/WindowCount.card_not_winOk`, `Failure/Sample.hp_masks`, `Failure/Secp.pf_secp` | a point addition's window fails on few triples (accumulator point, table point, mask); over the paper's masks the windows' integer event fails with probability at most `nWin·(winA/S + winR/p + 4·(QD + QM)/(S·M))`, at most `0.03346` at the paper's point when the recorded division and multiplication each fail on at most `0.000149304` of their input pairs |
| `ionq_mean_at_point_masks` | the artifact's mean success over the paper's masks, at least `0.4066`: left are the two GCD failure fractions (the paper's Monte Carlo estimate), the budget `0.30731` and the curve's facts |
| `Failure/GcdBad.divStep_ok`, `mulStep_ok`, `Failure/GcdCount.card_QD_le`, `card_QM_le`, `Failure/Secp.pf_rec_secp` | the GCD's replays: a step on reduced registers is exact outside residues in windows, at most `2^-30` of the field per step; the failing pairs are at most the records' failures times `p` plus `(p − 1)·(1 + 401·2^226)`; the failure bound is at most `0.03353` when the records (`RB`) fail on at most `0.000149304` of the inputs |
| `ionq_mean_success_at_point` | the artifact's mean success over the paper's masks with the replays proved, at least `0.4065`: left are the records' failure fraction (`RB`, the paper's Monte Carlo estimate), the budget `0.30731` and the curve's facts |

The chain's premises, named hypotheses of `ionq_mean_success`: the two callees' contracts (`IqContracts`:
for an integer model, the model reads the words of the first lookup and the runs of the point additions on
words by the reference interpreter of the source), the curve's group law on the exact pairs (`hcurve`), the
masks' failure bound (`hp`) and the fault budget `Λ`. `ionq_mean_success_runs` discharges the first for the
model the runs define, at a point that meets four further facts (`2 ≤ kappa`, `2 ≤ delta`, `2 ≤ gTr`,
`tcD0 ≤ hwid`, all true at the paper's point), and the second for a curve over the prime field of
`2^nb − cc` whose generator has order `ordR` and whose masked multiples the tables hold. `hp` for that model
is proved over the paper's masks (`Failure/Sample.hp_masks`, `Failure/Secp.pf_secp`,
`ionq_mean_at_point_masks`), except the recorded GCD's two failure fractions (`Failure/WindowCount.QD`, `QM`,
the paper's Monte Carlo estimate `0.000149304`), and with the GCD's replays proved too, except the fraction of
the binary GCD's records that fail (`Failure/GcdCount.RB`; `ionq_mean_success_at_point`); `Λ` is proved nowhere
([semantic guide](../../Semantic/README.md#the-premises)).

One shared reader was corrected for this row: `QParamSpecPPM/Surface/TraceNormSurface.rowOf` reads the
program's `q:` header through `SpecParse.normOps`, as the semantic lines are read. The header is printed with
the artifact's `·`, which the specification's expression reader refuses, so a width that is a product
(`2·gM+3·nb+2·w0+10`) could not be read; the other audits' widths are sums of names.

How the pinned compilation was made to fit a worker (each a limit of size, none of the statement):
- the Lean mirror of the inlining refused the source as first written (`mapInline … = none`, and three of its
  soundness conditions false); the [semantic guide](../../Semantic/README.md) lists the source changes;
- `qppm_file_def` overflowed the thread stack on the stage (at 12.2, 5.2 and 1.9 MB alike): the code generator
  walks the declaration's literal as one chain of bindings. The artifact is declared without compilation
  (`FormalRV/QParamSpecPPM/Surface/FromQppmKernel.lean`); reading and declaring it takes seven seconds;
- the kernel check of the whole library at once exceeded the worker's 8 GB, and 80 checks in one file did
  too at the 32nd (a worker keeps what each check allocated). The library is checked one gadget at a time,
  ten a file, and put together by `FormalRV/Descent/Passes/CczLeaf/ProgramPointwise.lean`.

## Codes and the Q66 table (2026-11-16, branch `audit/ionq`)

```sh
dune build --root compiler ./analysis/ionq_codes/ionq_code_cases.exe
compiler/_build/default/analysis/ionq_codes/ionq_code_cases.exe
```

```text
ionq codes: Q102 basis weights X 11, Z 12, Y 21; Q66 table 190 rows in 100 classes, heaviest 22, 66 rows negated in the derived basis
ionq codes: Q102 representatives of 43725 products of at most three logical qubits, heaviest 30 (18 rows)
```

The `Y` weight is that of the plain product of a basis pair; the Walking Cat paper's 20 is after its
weight reduction.

## The catalog and the representatives on Q102 (2026-11-16)

```sh
dune build --root compiler ./analysis/ionq_codes/export_ionq_codes.exe
compiler/_build/default/analysis/ionq_codes/export_ionq_codes.exe FormalRV/Audit/IonQ/Resource/Inputs/Q66Representatives.txt FormalRV/Audit/IonQ/Resource/Inputs/IonQCodes.codes
```

```text
X: 1794 cosets, heaviest lightest element 19
Z: 1794 cosets, heaviest lightest element 19
Q102 [[102,22,9]]: 102 checks
Q66 [[66,4,10]]: 66 checks
C6 [[6,2,2]]: 6 checks
products of at most three logical qubits: 43725; heaviest 30
weights: 9:35 10:71 11:79 12:159 13:227 14:396 15:671 16:971 17:1039 18:776 19:1108 20:1685 21:2785 22:4890 23:6626 24:6320 25:4937 26:4399 27:3935 28:2098 29:500 30:18
```

The stored catalog has MD5 `b88daac46e50705905fcab877ca8f443` (OCaml 5.3.0; the search draws from
`Random.State`, so another OCaml version may write other rows of the same kind). The X part and the Z part
of a product are searched apart by information-set decoding (10,000 random echelon forms), up to 64 elements
within three of the lightest are kept for each, and the pair with the smallest union is written. With the
lightest element alone for each part (arguments `10000 1 0`) the heaviest product has weight 36 and 2,352
products are above 30; the bound of 30 that the Walking Cat paper states needs the two parts chosen
together. The search proves no minimum.

## Cat-state measurement on `[[6, 2, 2]]` blocks (2026-11-16)

```sh
dune build --root compiler ./test/cat_measure.exe ./test/cat_measure_pass.exe
compiler/_build/default/test/cat_measure.exe
compiler/_build/default/test/cat_measure_pass.exe
```

end with `cat measure: all checks hold` (reader and printer; the refusals; the state-vector control of one
cycle on one block and of one cycle on two blocks through two stitched cats, the first block's
representative left on the data when the stitch's parity is 1; the staged compile; a logical qubit given by
a gadget's argument) and `cat measure pass: all checks hold` (the lowering `cat-measure`: a product on one
block, on two blocks, a wire that depends on an argument written out by residue, the declared rows, the two
refusals).

Two files with the code, the declaration and one statement for five cycles, compiled with
`qec_sys_staged --maintenance background --opt derive-contracts` on a machine with every operation at 200 µs
and a route at 421.4 µs, then judged by the VM with `--require-specs --machine`, with the default schedule:

| Statement | Verdict | Runtime | Qubits |
|---|---|---:|---:|
| `X[L[0][0]] & Z[L[0][1]] on L[0]` (two products on one block) | `RESOURCE_VALIDATED` | 234.965 ms | 18 |
| `X[L[0][0]] Z[L[1][1]] & Z[L[0][1]] on L[0], L[1] stitch=4` with its frame update | `RESOURCE_VALIDATED` | 314.357 ms | 34 |

These check the statement through the chain on a toy block; they say nothing about the paper's figures.

## Single measurements on Q102 blocks (2026-11-16)

Each of four `.qppm` programs on 44 wires (two Q102 blocks, layout `Memory Q102 d=9 wires=[0,44)`) is one
product measurement. It is lowered by

```sh
compiler/_build/default/bin/prepare_qec.exe IN.qppm --code Q102 --distance 9 --layout L --codes-from FormalRV/Audit/IonQ/Resource/Inputs/IonQCodes.codes --opt cat-measure -o OUT.qec
```

compiled by `qec_sys_staged --maintenance background` with the option list of the other audits' standard runs
(`pack-calls`, `unroll-small`, `pipeline-loops`, `colour-rounds`, `parallel-decode`, `cat-checks`,
`route-rounds`, `trip-clocks`, `round-major`, `actual-services`, `layered-rounds`, `pack-loops`, `late-items`,
`min-arms`, `presence-split`, `dyadic-clocks`, `fan-ladders`, `derive-decoders`, `reserve-maintenance`,
`local-rounds`, `peel-first`, `program-room`, `stream-decodes`, `prompt-releases`, `frame-order`, `heavy-route`,
`cell-decode`, `late-prep`, `wide-loops`, `guard-windows`, `derive-contracts`) and judged by the VM
(`0a2ebfcc`) with `--require-specs --machine`. The machine is

```text
machine { qubits: 20000 total, decoders: 64 total, factories: 4 total, classical_data_bandwidth: 1000000 bits/us, qubit_routing_bandwidth: 1000 qubits/us, ancilla_bandwidth: 1000 qubits/us, max_parallel_gates: 10000 total, decoder_bandwidth: 1000 bits/us, gate1q_ns: 200000 ns, gate2q_ns: 200000 ns, measure_ns: 200000 ns, reset_ns: 200000 ns, route_latency_ns: 421400 ns, decoder_latency_ns: 200000 ns, magic_state_latency_ns: 27790000 ns, pauli_frame_update_ns: 1000 ns, decoder_window_rounds: 10 total }
```

Its gate, measurement and reset times are the paper's operation cycle and its route is decision E's
constant; its capacities and its decoder are placeholders, not the paper's (the paper states no decoding
time).

| Measurement | Representative weights | Cycle | Nine cycles | Peak qubits | Verdict |
|---|---:|---:|---:|---:|---|
| `Z q[0]`: one logical qubit | 9 | 4.6428 ms | 47.519 ms | 741 | `RESOURCE_VALIDATED` |
| `X q[1] Y q[2] Z q[3]`: three logical qubits of one block | 23 | 4.6428 ms | 47.732 ms | 783 | `RESOURCE_VALIDATED` |
| `Z q[0] Z q[23]`: one logical qubit on each of two blocks | 9 and 9 | 5.4642 ms | 54.912 ms | 852 | `RESOURCE_VALIDATED` |
| `X q[5] Z q[6] Y q[7] X q[22] Z q[24] Y q[25]`: three on each of two blocks | 24 and 22 | 5.4658 ms | 55.140 ms | 1,158 | `RESOURCE_VALIDATED` |

A CNOT between logical qubits of the two blocks and the two readouts (`CX(0, 23)` and two measurements in
`.prog`, lowered with `--opt fuse-cx --opt cat-measure`: a `|+>` port block, `Z Z` and `X X` on two blocks
each with its frame update, the port's `Z`, then the two readouts) is `RESOURCE_VALIDATED` at 241.056 ms and
1,278 qubits.

What the figures are and are not:
- The block's round in these listings is the staged compiler's generic one: 18 layers of gates and one route,
  4.0214 ms. The paper's syndrome cycle is 27 operation cycles, 5.4 ms. A cycle of a measurement is the round,
  one route and the coupling layer (4.6428 ms), and with a stitch 5.4642 ms. The cat states of a cycle are
  prepared while the round before runs.
- Nine cycles are the lowering's fixed number (the code's rounds). The paper's rule stops at a vote margin
  of five, 5.17 cycles on average (27.9 ms at its cycle); a fixed-round figure for its error target has not
  been derived.
- These are component checks of the measurement on the paper's memory code, not a resource result of the
  paper. No factory, no `CCZ` state and no part of the paper's program is in them.

## Recomputed numerically, not in Lean

From the paper's stated inputs, in floating point: the mean duration of three Viterbi measurements together
(5.46218 cycles), the factory's acceptance (84.06 %), mean preparation (19.52 Q66 cycles) and logical error
(9.36 × 10⁻¹⁰), the logical failure probability (0.2646) and the two success probabilities (0.553 and 0.861
before logical errors, 40.7 % and 63.3 % after). All agree with the printed values to the printed digits.
