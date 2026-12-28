# IonQ 2026: meaning of the program

[Paper guide](../README.md) · [Resource](../Resource/README.md)

The chain is the other audits': a Hoare row of the source program with its success outcome, the
row carried to the stored `.qppm` by the certified compilation, the `.qppm`'s own printed row with
the approximation error and the located logical error as separate terms, and from them a success
probability per run and a number of runs. Every link is stated and proved in Lean
(`lake build FormalRV.Targets.IonQ`). The chain is conditional: four premises are named
hypotheses of `MeanSuccess.ionq_mean_success`; `ionq_mean_success_runs` discharges the first two,
the callees' contracts and the curve, for the model the runs define, and two remain
([below](#the-premises)).

```mermaid
flowchart LR
  P["IonQ.prog, pinned"] --> L["Lower: flips and window loop"]
  C["Contracts of the two callees: discharged for the model the runs define"] --> L
  L --> R["Row: assumes, ensures, outcomes"]
  L --> M["Top: mean over the masks"]
  R --> E["EndToEnd: IonQ.qppm meets the row"]
  A["Admission: one contract a gadget"] --> E
  A --> W["Callees: the windows exist, preserve trace, avoid the readout's records, read the exponent wires as controls"]
  K["Control: one contract a gadget"] --> W
  X["Exact: the first lookup computes on words; a point addition's Kraus operators are the interpreter's runs"] --> M
  W --> L
  E --> Q["PrintedSpec: E + 2L"]
  Q --> S["StochasticSuccess: exp(−Λ)·(bound − E)"]
  M --> F["MeanSuccess: mean over the masks, runs"]
  S --> F
```

## Why the row's bound is a parameter

The paper's `0.553` before logical errors is a mean over the random masks of the approximate
arithmetic: the proof averages the state vectors of the runs. Under one choice of masks the bound
is only `(max 0 (√P − 2√β))²`, `β` the fraction of failing inputs, about `0.20` at the paper's
failure rate. A row of `IonQ.prog` speaks of one run (the masks are the arrays `Rp`, `Rn`), so it
cannot carry `0.553`.

The row therefore states `Pr[ iqGood(…) ] ≥ pGoodNum/pGoodDen` with the bound a parameter: the
probability of a good pair under the run's masks. The row carries that bound, with the `ensures`,
through the compilation to the printed `success` and `shots` lines; what the program achieves is a
theorem about the family of runs, the mean over the masks
([Composition/Top](Composition/Top.lean) `iq_top_success`), and
[Compilation/MeanSuccess](Compilation/MeanSuccess.lean) joins the two. A row form with an
expectation over random arrays would state the mean in the source; it would be a language
extension.

## What is proved

| Module | Statement |
|---|---|
| [Bindings/Source.lean](Bindings/Source.lean) | `iqGadgets`, `iqProgram`, `iqDefs` and `iqTop` are the parse of [IonQ.prog](../IonQ.prog/sources), accepted by the Lean reader's checks (the record discipline included). |
| [Composition/](Composition/README.md) | The source row. `Lower.program_body`, `prog_lower`: the program is pinned to its parse and lowers to the flag's flips around the shared window loop, given its two callees' lowerings. `Row.iq_row`, `iq_top_semantic`: the lowered program meets the parsed row (`assumes`, the `ensures` on the exponent window wires, the `outcomes` clause for the bound its probability meets). `Top.iq_windows_success`, `iq_top_success`: the mean over the masks of the probability of a good pair is at least `(max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))²`. `Event`: the parsed outcome clause is the good-pair event on the two record words. `Requires`: the clauses of the top `requires` the proof reads. |
| [Compilation/](Compilation/README.md) | The artifact. The stored [IonQ.qppm](../IonQ.qppm/sources) is pinned to the source (`Inlined`, `ArtifactIsTheCompilation`, `SpecText`). `EndToEnd.artifact_meets_spec_e2e`: it meets the row within the certified synthesis budget. `PrintedSpec.artifact_meets_printed_spec`: it meets its own printed row, `within ‖Tr_anc(.)‖₁ ≤ E + 2·L` and `Pr[…] ≥ bound − E − L`, for every located realisation. `StochasticSuccess.success_probability_with_faults`: under independent stochastic faults, `Pr[…] ≥ exp(−Λ)·(bound − E)`, the printed `success` line; `expected_runs_printed`: the `shots` line. `MeanSuccess.ionq_mean_success`: over the masks, the artifact's records hold a good pair with mean probability at least `exp(−Λ)·((max 0 (√… − 2p))² − 1/pGoodDen − E)`. |
| [Compilation/Callees.lean](Compilation/Callees.lean) | What the readout argument uses of the two callees on every input, proved. `calls_contracts`, `calls_control`: the call of the first lookup and of each point addition meet their callees' admission contracts at a data width that ends where the readout's records begin, and their control contracts for every exponent window wire. `iq_windows_ok`: so both callees lower, to commands that preserve trace, never touch the readout's records and read the exponent window wires as controls, at every parameter point meeting the row's `requires`. The general theorems are the pass chain's: an admitted call site lowers ([GroundLowers](../../../Descent/Passes/Ground/GroundLowers.lean)), to a trace-preserving command ([GroundChannel](../../../Descent/Passes/Ground/GroundChannel.lean)) that acts below the data width ([GroundFresh](../../../Descent/Passes/Ground/GroundFresh.lean)) and whose channel moves the projectors of a wire through with the parity of the source's flips of it ([GroundControl](../../../Descent/Passes/Ground/GroundControl.lean)). |
| [Compilation/Control/](Compilation/README.md#control-reading) | One control contract a gadget, for a wire `q`: 58 gadgets never target `q` (the arithmetic has all its wires below `q` and its records above; a lookup takes `q` as an address wire, the control of a Toffoli or under a `CZ`), and the point addition reads `q` as a control, its two flips of the lowest window wire in one trip of the phase fix's loop. `Top.libKC`: the library meets its control contracts. |
| [Compilation/Exact/](Compilation/README.md#exactness) | The arithmetic on basis words. `Contracts.IqContracts`: the named contracts, statements about words. `Lookup.qrom2_computes`: every Kraus operator of a lowered call of `iqQrom2`, at every depth, is zero on the words with clear ancillas and records or sends each of them to `(√2/2)^(2^d − 1)` times the word with the outputs XORed by the tables' entries at the address under the control and the records set to the operator's outcomes. `FirstWindow.first_exact`: so the first window is exact for every model that reads those words. `Addition.add_exact`: the window of a point addition is exact for every model that reads the point addition's runs on words by the reference interpreter of the authored source; `iqContracts_exact`. [Compilation/Run](Compilation/README.md#runs) describes the runs of the gadgets, callees first: the release of an AND, the register cleared by `X` measurements, the measured adder (`Run/Adder.addNoCarry_run`, `addCarry_run`), the measured comparison (`Run/Compare.mbuLT_run`), the approximate modular addition (`Run/ModAdd.wrapAdd_run`, `modAddAt_run`) the modular complement and subtraction (`Run/ModSub.complAt_run`, `subAt_run`) the modular negation (`Run/ModNeg.negAt_run`) the squarer's slice additions and subtractions (`Run/Slices.localAddAt_run`, `localSub_run`, `wrapSub_run`) and the product added and subtracted digit by digit (`Run/ProductB.addBPlus_run`, `addBMinus_run`), so far. The general theorems: the regrouping of a call's body keeps the Kraus operators ([GroundKraus](../../../Descent/Passes/Ground/GroundKraus.lean)), the calculus of commands that compute on basis words ([KrausWords](../../../QParamSpec/Hoare/KrausWords.lean)), the interpreter of the source on words, sound for the Kraus operators of the command the source lowers to ([GroundExec](../../../Descent/Passes/Ground/GroundExec.lean) `exec_sound`, `exec_kraus`), that map inlining keeps the run ([MapInlineExec](../../../Descent/Passes/MapInline/MapInlineExec.lean) `walk_exec`, `mapInline_exec`), and the calculus of runs ([GroundRun](../../../Descent/Passes/Ground/GroundRun.lean) `WRun.Is`, `exec_releaseBy`). |
| [Compilation/Admission/](Compilation/README.md#admission) | The admission of the inlined source, which the certified compilation asks of it. One contract (a precondition on the formals and a rank) for each of the 59 gadgets a call reaches, proved against the gadget's body: wires below the quantum width, the operands of a gate distinct, records in the record band. The other 21 gadgets (the measured adder's cells and the arithmetic at fixed registers, inlined into their callers) have the contract `False`. `Top.libK`: the library meets its contracts. `Top.main_admitCall_of_requires`: the program body is admitted at every parameter point meeting the row's `requires`, with a data width covering the records. |
| [Failure/](Failure/README.md) | The failure bound over the masks (`hp`). `WindowCount.card_not_winOk`: a point addition's window fails on at most `|T|·p·winA + |A|·|T|·winR + p·4·(QD + QM)` triples (accumulator point, table point, mask), every approximate operation's failing inputs counted (the square-subtract as a run of steps, `SquareRun.card_not_squareSub`) and the points spread by at most two per `x`, three per `y`, four pairs per difference (`Fiber`). `Sample.hp_masks`: over the paper's masks the integer event fails with probability at most `nWin·(winA/S + winR/p + 4·(QD + QM)/(S·M))`; `Secp.pf_secp`: at most `0.03346` at the paper's point when the recorded GCD's division and multiplication each fail on at most the paper's fraction `0.000149304` of their input pairs (`QD`, `QM`, the premises left). |
| [Success/ApproximateOracle.lean](Success/ApproximateOracle.lean) | The paper's bound for an approximate oracle, for any finite input set, work space and transform with orthogonal columns. `sqrt_prob_agree`: an oracle that agrees with the ideal one outside a set `B` of inputs loses at most `2·√(|B|/|E|)` in the square root of the probability of any outcome set. `expected_prob`: when the oracle is drawn at random (the paper's masks) and every input fails with probability at most `p`, the expected probability is at least `(max 0 (√P − 2p))²`. This is the paper's Appendix "Proof of the success bound", and it is correct as stated. |
| [Success/IdealOracle.lean](Success/IdealOracle.lean) | The ideal oracle `(a, b) ↦ [a + d·b]G` on registers of `n1` and `n2` bits, in a group of order `r`, under the inverse Fourier transform of each register. `prob_dlogOracle`: its outcome distribution is the mixture, over the characters `k < r`, of the phase estimations of `k/r` and `(d·k mod r)/r`. `ideal_good`: it reads a good pair with probability at least Mosca's `((r − 1)/r)·(8/π²)²` ([Shor/DiscreteLog/TwoRegister](../../../Shor/DiscreteLog/TwoRegister.lean) `dlog_good_outcome_prob_ge`, from [QPE/QPETwoNearest](../../../QPE/QPETwoNearest.lean)). |
| [Success/PaperPoint.lean](Success/PaperPoint.lean) | The paper's point. `paper_oracle_success`: on secp256k1, with registers of 257 and 209 bits and every input failing with probability at most `0.03346` over the masks, a good pair is read with expected probability at least `0.553`. `first_register` (`2r < 2^257`): the first outcome of a good pair determines the character. `second_register`: the second leaves at most `2^48` candidates, the search that the three windows the paper drops leave to the post-processing. |
| [Success/ReadoutOracle.lean](Success/ReadoutOracle.lean) | The readout as the transform. `readout_is_oracle`: for any window commands whose Kraus operators act on the exponent values by linear blocks, the records read `(y1, y2)` with probability `prob dlogKernel {(y1, y2)} workState`. It rests on [Shared/Readout/Semiclassical/Blocks](../../Semantic/Shared/Readout/Semiclassical/Blocks/Read.lean) (`blk_readout`): the recycled-window readout for any measuring windows, of any widths, none assumed exact. |
| [Success/ProgramOracle.lean](Success/ProgramOracle.lean) | The reduction to the commands. `windowed_controls_good`: for windows that preserve trace, avoid the readout's records and read the exponent wires as controls, the bound holds when a linear map that does not increase norms reads the work states as the ideal values outside the failing pairs. |
| [Success/ExactReading.lean](Success/ExactReading.lean) | That map, constructed. `exists_reading`: vectors with the inner products of basis states are read as basis states (Bessel's inequality). `workState_exact`, `workState_exact_inner`: for windows exact on their admitted inputs ([Blocks/Exact](../../Semantic/Shared/Readout/Semiclassical/Blocks/Exact.lean) `ExactWindow`: each Kraus operator sends an admitted word to a multiple of a word, the coefficient and the rest of the word depending on the operator only), the work states of two exact pairs have inner product one when the data after the windows agree, zero otherwise. `exact_controls_good`: the bound from the windows' contracts. |
| [../Resource/Logical/SuccessModel.lean](../Resource/Logical/SuccessModel.lean) | The paper's chain of figures as arithmetic: logical failure `0.2646` from its five components, Mosca's bound `0.657` and `0.553` as numbers, `40.7 %` and `63.3 %` per run, at most `2.46` and `1.58` runs on average. |

## The numbers at the paper's point

| Term | Value | Source |
|---|---|---|
| mean before errors | `≥ 0.553` | `Success/PaperPoint.paper_oracle_success` (Mosca's bound proved; `p_f ≤ 0.03346` a premise) |
| rounding of the rows' bounds | `1/pGoodDen` | each row carries its run's probability rounded down to a multiple of `1/pGoodDen` |
| `E` | `≤ 2·10⁻⁵` | 466 exponent bits, each at most `29·10⁻⁹ + 2⁻²⁸` under the certified Clifford+T policy (`StochasticSuccess.printed_budget_at_point`) |
| `Λ` | `≤ 0.30731` | the paper's own count of logical operations at its own rates (`Resource/Logical/SuccessModel`); not the locations of a validated listing |
| mean success | `≥ 0.4066` at the paper's `p_f`; `≥ 0.4065` at the proved `0.03353` | `StochasticSuccess.mean_at_point`; for the artifact, the callees' contracts and the curve discharged: `MeanSuccess.ionq_mean_at_point` (at any `p_f`), `ionq_mean_at_point_masks`, `ionq_mean_success_at_point` |
| runs | `≤ 2.46` | `StochasticSuccess.runs_at_point` |

## The premises

`MeanSuccess.ionq_mean_success` names four hypotheses. `MeanSuccess.ionq_mean_success_runs`
discharges the first two for the model the runs define, at a point that also meets four facts the
runs on words use (`2 ≤ kappa`, `2 ≤ delta`, `2 ≤ gTr`, `tcD0 ≤ hwid`; the paper's point meets
them), for a curve with `a₁ = a₂ = a₃ = 0` over the prime field of `2^nb − cc`, a generator of order
`ordR` and tables that hold its masked multiples `(c + μ_k)·G`, the paper's randomized window
setup with the random start folded into the first window's mask (standard facts of secp256k1 and
of the classical precomputation, stated as hypotheses; `Exact/Curve.tablesOk_exists`: such masks
exist whenever a window has fewer addresses than the order). The other two are not proved.

1. **The callees' contracts**
   ([Compilation/Exact/Contracts](Compilation/Exact/Contracts.lean) `IqContracts`), statements
   about basis words: under each choice of the masks, for an integer model, the model reads the
   words of the first lookup (`IqFirst`) and the runs of the point additions on words by the
   reference interpreter of the source (`IqAdd`): for every tape the run is zero on every admitted
   word, or ends on every admitted word in a clean word with the model's data, the exponent value
   kept, the rest a function of the tape and of the rest before, and a coefficient that is a
   function of the tape alone. That the lowered windows are exact for every model that reads
   these words and runs is proved (`first_exact`, `Addition.add_exact`).

   **Discharged** for the model the runs define ([Compilation/Exact/Model](Compilation/Exact/Model.lean)
   `iqMdl`, [ModelAdd](Compilation/Exact/ModelAdd.lean) `iq_contracts`): the data of a word is its
   quantum wires and the rest its records; a word is clean when every quantum wire off the
   registers `y`, `x` and the flag is clear, and every record from the window's on; the first
   lookup's step XORs the registers by the tables' entries; a point addition admits the data on
   which its chain of steps meets its parts' conditions (no wrap addition leaves a sign), holds
   each table's entry under the control where it clears, keeps the window wires and leaves its
   ancillas and scratch clear, on every word with that data (`AddOk`), and computes exactly: its
   data is a point in reduced coordinates and its step the reduced affine sum with the table's
   entry (`AddExact`); its step is the chain's data (`addNx`). `iq_add` reads the point addition's runs by
   [Run/AffineAdd](Compilation/Run/AffineAdd.lean) `affineAdd_run`: the clearings' signs and the
   phase repair's cancel, the coefficient is a count of releases, the tapes live on it are those
   whose tags agree with the outcomes (the all-false tape among them, [Run/Live](Compilation/Run/Live.lean)),
   and the records it leaves depend on the tape alone (`Run/Affine.steps_rec`, `steps_dat`).
   Whether the runs compute that, and on which data, is thereby the business of the failure
   bound.

   What the readout argument uses of the two commands on every input, the failing ones included,
   is a theorem ([Compilation/Callees](Compilation/Callees.lean) `iq_windows_ok`): they exist,
   preserve trace, never touch the readout's records and read the exponent window wires as
   controls.
2. **The curve** (`hcurve`). On the pairs of scalars with every window exact, the data after the
   windows determines the group element `[a + d·b]G`. **Discharged** for the model the runs
   define ([Compilation/Exact/Curve](Compilation/Exact/Curve.lean) `iq_curve`): on exact windows
   the data is the point the read bits stand for, shifted by the windows' masks (`iq_traj`, the
   reduced affine sum being the sum on the curve, Mathlib's
   `WeierstrassCurve.Affine.Point.add_of_X_ne`), and two points shifted by the same masks are
   equal exactly when their scalars are congruent modulo the generator's order.
3. **The failure bound** (`hp`). Every pair of scalars has an inexact window with probability at
   most `p` over the masks; for the model the runs define, a window is inexact when its chain's
   conditions (`AddOk`) fail on the data it meets or its result is not the reduced affine sum
   (`AddExact`). This carries the paper's arithmetic as a classical computation (the approximate
   modular operations, the recorded binary GCD's division and multiplication, the square-subtract)
   and its failure rate. The paper's `p_f = 0.03346` rests on a Monte Carlo estimate for the
   in-place multiplications. Toward it, [Run/ModArith](Compilation/Run/ModArith.lean) and
   [Run/SquareArith](Compilation/Run/SquareArith.lean) read the modular operations, the wrap
   digits and the square-subtract modulo `p` outside failure sets they name
   (`squareSub_zmod`: the target loses `X²`), and [Run/GcdArith](Compilation/Run/GcdArith.lean)
   and [Run/GcdValue](Compilation/Run/GcdValue.lean) the recorded GCD: when its integer record
   fits its widths, does not wrap and ends at `(1, 1)` and each replay step is exact, the division
   leaves `y·x⁻¹` and the multiplication `x·y`, and with the inverse record the three only change
   the accumulator ([Run/GcdRound](Compilation/Run/GcdRound.lean) `gcdDiv_round`,
   `gcdMul_round`). With them [Exact/AddValue](Compilation/Exact/AddValue.lean) proves the model's
   `AddExact` from statements about integers alone (`iq_addExact`: the chain's integer run exact
   (`IqAddInt`), the tables and masks (`IqTabs`), facts of the point (`IqPoint`)), and
   [Exact/AddAdmit](Compilation/Exact/AddAdmit.lean) the chain's conditions `AddOk` from the run
   leaving no sign (`IqAddSign`); together `iq_admit`: the model admits window `m + 1` at every
   reduced point whose `x` is not the entry's when its integer run is exact and leaves no sign.
   So `hp` is a bound on the failure of statements about integers: on the windows' integer
   trajectory ([Exact/IntEvent](Compilation/Exact/IntEvent.lean) `IqIntEx`, `iq_exact_of_intEx`),
   and `MeanSuccess.ionq_mean_at_point_int` states the paper's `0.4066` with that bound in place of
   `hp`, on secp256k1's field (`Exact/AddValue.IqField`) at a point whose facts the arithmetic
   uses hold (`IqPoint` and the four earlier ones, decided at the paper's point `IqSecp`). [Failure/](Failure/README.md)
   proves that bound over the paper's masks the way the paper's appendix does: every approximate
   operation's failing inputs are counted, the random start and the table masks spread each
   window's pair of points over the curve, and the mask `R` spreads the square-subtract's target
   (`Failure/Sample.hp_masks`; `Failure/Secp.pf_secp`: `0.03344486 ≤ 0.03346` at the paper's
   point). `MeanSuccess.ionq_mean_at_point_masks` states the paper's `0.4066` with `hp` proved; its
   only arithmetic premises are that the recorded GCD's division and multiplication each fail on at
   most a fraction `0.000149304` of their input pairs `(u, v)`, `u ≠ 0` (`Failure/WindowCount.QD`,
   `QM`: counts of pairs of integers). The GCD's replays are proved as well: on a record of `u` that
   is exact and generic, each step of a replay of `v` fails only when a residue of `v` times the
   record lies in a window, at most `2^-30` of the field per step ([Failure/GcdBad](Failure/GcdBad.lean),
   [Failure/GcdCount](Failure/GcdCount.lean) `card_QD_le`, `card_QM_le`). Left is the record of `u`
   alone (`Failure/GcdCount.RB`): the inputs whose binary GCD with `p` overruns its shrinking
   registers, wraps or does not reach `(1, 1)` in `402` steps, or keeps a register zero modulo `p`
   where a step cannot represent it. With the paper's fraction as the premise on the records alone
   the bound is `0.03352851 ≤ 0.03353` and the mean `0.4065` (`Failure/Secp.pf_rec_secp`,
   `MeanSuccess.ionq_mean_success_at_point`). The paper supports the fraction by a Monte Carlo estimate
   only (21 failures in `10^6` samples, a Clopper–Pearson bound); it is not proved, and no known
   argument bounds how often the truncated binary GCD overruns its registers on uniform inputs: the
   widths `n + pad + 2 − i/1.413` follow the average rate, the failures are its large deviations,
   and a property of `2^256` inputs cannot be enumerated. The failing inputs exist and are not
   rare among structured ones: of `u = 1 … 2000` all but the eleven powers of two fail, and all of
   `p − u`, since once both registers fall `77` bits below the width the truncated comparison
   reads them equal and a subtraction wraps (`u = 1000` at step `254`;
   `compiler/analysis/ionq_source`, `--gcd-structured`). The two GCDs
   account for `0.03344410` of the paper's bound; every other operation and the exceptional points
   for `7.6·10⁻⁷`. The premise is the paper's, not the circuit family's: at a point of the same
   circuit that compares whole registers, keeps them as wide as the record's worst case, runs `2n`
   steps and swaps zero and `p` in the replays' first `n` steps, `RB = 0` is proved
   ([Failure/GcdWorst](Failure/GcdWorst.lean) `rb_worst`), and the bound is `1.08·10⁻⁴` with
   nothing assumed of the GCD ([IonQFixed](../../IonQFixed/README.md)); that point costs `73 %`
   more Toffolis a point addition and `21 %` more logical qubits.
4. **The fault budget** `Λ`. The realisation's locations have `Σ q/(1 − q) ≤ Λ`. The other audits
   take the locations of a listing validated by the resource VM; this program has no listing on the
   paper's architecture, so `Λ ≤ 0.30731` is the paper's own accounting.

## What is checked but not proved

The arithmetic is checked by a finite regression, `compiler/analysis/ionq_source`: the parsed source
is interpreted on basis states of the full registers and compared with integer models of the paper's
algorithms, and the point addition with the group law of `secp256k1`. The same run evaluates every
conjunct of the top `requires` at the paper's parameters (48 clauses hold, see
[Validation](../Resource/Reports/Validation.md)).

## The source as the Lean mirror needs it

Changes to `IonQ.prog` on 2026-11-16 keep the gates and their order (the regression's Toffoli
counts and its group-law check are unchanged) and make the source acceptable to the certified path:
- five global parameters no longer have the name of a gadget's formal (`kappa`, `delta`, `tauz`,
  `gwid`, `hwid`): the inlining's soundness needs a body's implicit reads to be distinct from every
  formal;
- no call is placed by a shift (`@ shift(e)` is an `embed`, which the inlining's soundness does not
  cover); the fourteen such calls are placed by `pick3` or `triS`;
- a formal `i` of the squarer's step is `si`: a loop binder of the adder it places would capture it;
- the comparison width of a GCD step is `min(tr, …)` with `gTr ≤ nb + 2` in the `requires`, not a
  minimum inside a minimum: the Lean reader of a `.qppm` reads one conditional in an expression;
- the modular addition, subtraction and negation placed on separate registers are gadgets of their
  own, written on the registers (`iqModAddAt`, `iqModComplAt`, `iqModSubAt`, `iqModNegAt` with
  `iqTopEqLowAt`, `iqAndLadderAt`, `iqAndLadderReleaseAt`), and the two six-qubit compression
  gadgets take their base as a parameter: none of them is inlined at its calls any more, and the
  `.qppm` is 1.9 MB where it was 12.2 MB.

Changes for the source row, the same day (the regression's counts are unchanged):
- the top row has an `ensures` (the exponent window wires in `|0⟩`: the infrastructure's contract
  needs an exact postcondition) and the `outcomes` clause, with four more `requires` conjuncts (the
  second register has at least one bit and at most `nb + 1`; `ordR` and `pGoodDen` are positive);
- four parameters the program does not read: `ordR` (the group order), `dlog` (the logarithm),
  `pGoodNum`, `pGoodDen` (the row's bound); the event is the `define` `iqGood`;
- the window wires are written `w0` wide, not `max(w0, wWin)`: the row requires `wWin ≤ w0`, and the
  artifact's `q:` header is then an expression the row reader reads.

Changes for the admission, the same day. The proof of the admission found that the source could
not be admitted as it stood, in two places:
- the top `requires` did not bound the records at every parameter point. `3·nb² ≤ bSq` does not
  cover the square-subtract's records when `nb` is small, and the clause for `bAff` did not count
  `tauz`. Both clauses now bound the records the gadgets write (`Admission/TopReq.sq_budget`,
  `aff_budget`). Two clauses are new: the GCD's shrinking register keeps two wires to its last step
  (`(1000·(3·gG − 1))//1413 ≤ nb + gPad`) and its tape's last group lies in the registers
  (`(5·gG + 1)//2 ≤ gM`). Three clauses write `//` where they wrote `/`, the floor the admission
  reads. The row has 48 clauses; the paper's point is unchanged and meets them;
- the phase fix of the lookups applied `Z` under a parity of records, five times an address. The
  certified chain admits `X`, `CX` and `CZ` under a record parity
  ([Descent/Passes/Ground/GroundParity](../../../Descent/Passes/Ground/GroundParity.lean)
  `parLeaf`), not `Z`, so no realisation of the program was covered by the chain's theorem. With
  `L` the ladder's last ancilla and `x0` the lowest address wire, `Z(L)` and `CZ(L, x0)` under one
  parity and `CZ(L, x0)` under the next are `CZ(L, ¬x0)` under the first and `CZ(L, x0)` under the
  second. The source now writes `X(x0)`, the five `CZ` of the first parities, `X(x0)`, the five of
  the second. The measurements, the `CCZ` states and the count tables of the printed row are
  unchanged; an address has 82 frame operations where it had 85. The regression's check of the
  point addition (no phase left) passes, and fails when one `X` is removed.
