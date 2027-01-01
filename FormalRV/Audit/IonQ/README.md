# IonQ 2026: a 256-bit elliptic-curve discrete logarithm on trapped ions

[Paper audits](../README.md) · [Resource](Resource/README.md) · [Semantic](Semantic/README.md) · [Extension proposal](../../../docs/design/CAT_STATE_BLOCKS_PROPOSAL.md)

**Paper.** T. Häner, F. Tripier, J. Young et al. (IonQ), "Computing 256-bit elliptic curve discrete
logarithms in 26 days on a fault-tolerant trapped-ion quantum computer with 20,000 qubits",
arXiv:2609.05625v1. It claims 19,397 physical qubits, 25.7 days per attempt and a success probability of
40.7 % (rigorous starting point) or 63.3 % (heuristic), for Shor's algorithm on `secp256k1`.

**State of the audit.** The logical program is authored, checked on the real curve and compiled to logical
measurements; the stored `.qppm` is proved to be the verified pass chain's output on the source. The paper's
own accounting is replayed in Lean.

The semantic chain of the other audits is assembled in Lean, conditional on named premises
([semantic guide](Semantic/README.md)). The top row of `IonQ.prog` states the success outcome; the parsed
program lowers to the shared window loop and meets its row; the stored `.qppm` meets its own printed row
with the approximation error `E` and the located logical error `L` as separate terms; under independent
stochastic faults a run succeeds with probability at least `exp(−Λ)·(bound − E)`; and over the random masks
the mean is at least `exp(−Λ)·((max 0 (√P − 2p))² − 1/pGoodDen − E)`, with `P` Mosca's bound, proved
(`Semantic/Compilation/MeanSuccess.ionq_mean_success`). At the paper's figures: `0.4066`, at most `2.46`
runs, against the paper's `40.7 %`.

The premises are the rest of a result about the paper. The paper's arithmetic has no proved contract: the
chain takes as a hypothesis what an integer model reads of the point addition's runs on basis words, and
its arithmetic rests on a finite regression. The hypothesis has no lowered command and no matrix in it: the
run is the reference interpreter of `IonQ.prog` as written, on a word and a tape of measurement outcomes
(`Descent/Passes/Ground/GroundExec.exec`), and every Kraus operator of the lowered point addition is proved
to be such a run (`exec_sound`, `Descent/Passes/MapInline/MapInlineExec.mapInline_exec`,
`Semantic/Compilation/Exact/Addition.add_exact`). The first lookup is proved
on basis words at every depth (`Semantic/Compilation/Exact/Lookup.qrom2_computes`), and of it the model is
only asked to read the words. That the two lower, to commands
that preserve trace, never touch the readout's records and read the exponent window wires as controls, is
proved, one admission contract and one control contract a gadget
(`Semantic/Compilation/Callees.iq_windows_ok`). The failure bound `p_f` of
the masks, the curve's group law and the fault budget `Λ` are hypotheses too. `Λ` is the paper's own count,
because the program is not lowered onto the device: its products on three blocks are refused
([design note](../../../docs/design/CAT_STATE_BLOCKS_PROPOSAL.md), "Not done", 1), so no `.qec` or
`.sysprog` stage is installed and no VM verdict of the paper exists.

The admission of the inlined program, which the certified compilation asks of its source, is proved: one
contract for each of the 80 gadgets, and the program body from the row's `requires`
([Semantic/Compilation](Semantic/Compilation/README.md#admission)).

The device's three codes are declared, the paper's table of factory representatives is checked, and
representatives on the memory code are found for every product the architecture measures. The `.qec` layer
has a logical measurement through cat states on one block or two since 2026-11-16
([design and state](../../../docs/design/CAT_STATE_BLOCKS_PROPOSAL.md)), with a lowering pass; single
measurements on the paper's memory blocks reach a VM verdict.

## What the audit establishes

| Layer | Result | Evidence |
|---|---|---|
| Logical program | `IonQ.prog`, 71 gadgets and the program `ionq`: the windowed double-scalar multiplication with the paper's point addition | [stage folder](IonQ.prog/sources) |
| Arithmetic against the paper's algorithms | Every gadget equals the integer model of the paper's appendix on each input tried: all truncated carries and truncated phase comparisons included, on fields of 10 and 20 bits and on `secp256k1` | `compiler/analysis/ionq_source/ionq_source_cases.ml` (finite regression, 20,542 cases) |
| Point addition against the curve | On `secp256k1` the point addition returns the sum of the accumulator and the table point, every other qubit returns to zero and no phase is left on the branch (sampled inputs, window of three bits) | the same regression, part 6 |
| Toffoli count | 1,207,292 for a point addition without its lookups, against the paper's "approximately 1.196 × 10⁶" (+0.9 %); 40,488,735 for the whole program against the paper's compiled 40,420,330 (+0.2 %) | the regression's counters; [how the count splits](Resource/README.md) |
| Logical qubits | 1,506 wires, against the paper's 1,457 (+3.4 %) | the program's declared width at the paper's parameters |
| Failure rate of the in-place multiplication | In 10⁶ uniform inputs each, the modelled division fails 17 times and the multiplication 10 times, every time because the record does not end within its 402 steps and registers; the paper's simulation of its own circuit counts 21 for each | `ionq_source_cases.exe --failure-rate 1000000` (integer models, the ones the circuit is checked against) |
| The Lean failure predicates, sampled | In 10⁶ uniform inputs the binary GCD's record (`RecExact ∧ RecGen`, the premise of `ionq_mean_success_at_point`) fails 17 times, a Clopper–Pearson bound `0.000140` at `1 − 2^−129`, below the paper's `0.000149304`; the division and multiplication replays never fail (proved: at most `2^−30` per step). On structured inputs the record fails often: 1,989 of `u = 1 … 2000`, all 2,000 of `p − u`, 219 of 256 powers of two | `ionq_source_cases.exe --gcd-fraction 1000000`, `--gcd-structured` (OCaml transcription of the Lean predicates, checked against Lean's evaluation of the definitions) |
| Logical measurements | `prepare_mapped_qppm --ccx-open` compiles the program to the stage [IonQ.qppm](IonQ.qppm/sources) (1.9 MB, 80 gadgets with the measured adder's nine cells), each Toffoli through one plain `CCZ` state as in the paper | [Validation](Resource/Reports/Validation.md) |
| Lean reader | The parsed program and its top specification are bound | `Semantic/Bindings/Source.lean` |
| Top `requires` | Every conjunct holds at the paper's parameters (secp256k1, windows of 16 bits after a first lookup of 18, 28 point additions: 1,506 logical qubits) | the regression's last part (OCaml, big integers) |
| The `.qppm` is the certified compilation | The compiler's normalisation of the placed calls is mirrored in Lean on this source and keeps its meaning; the stored `IonQ.qppm` is the verified pass chain's output on the normalised source (kernel-checked, one gadget at a time); its `spec` blocks are the source's | [Semantic/Compilation](Semantic/Compilation/README.md) |
| The paper's success bound | For an approximate oracle that fails on each input with probability at most `p_f` over random masks, the expected success probability is at least `(max 0 (√P − 2 p_f))²`: proved for any finite setting | `Semantic/Success/ApproximateOracle.lean` |
| Mosca's bound, proved | The ideal double-scalar oracle on registers of any two widths reads a good pair (each outcome one of the two nearest estimates of its phase) with probability at least `((r − 1)/r)·(8/π²)²`; its outcome distribution is the mixture of two phase estimations over the group's characters | `Semantic/Success/IdealOracle.lean`, [Shor/DiscreteLog](../../Shor/DiscreteLog/README.md), `QPE/QPETwoNearest.lean` |
| `0.553` before logical errors | On `secp256k1` with registers of 257 and 209 bits, approximate oracles under random masks with `p_f ≤ 0.03346` read a good pair with probability at least `0.553`; the first outcome of a good pair determines the character, the second leaves at most `2^48` candidates for the logarithm | `Semantic/Success/PaperPoint.lean` |
| The readout is the transform | For any window commands whose Kraus operators act on the exponent values by linear blocks (no window assumed exact, windows of any widths), the records of the recycled, semiclassical readout have the distribution of the two-register transform applied to the work states the windows leave; with trace-preserving windows those states have norm one, and the success bound holds for the loop's commands under each choice of masks | `Semantic/Success/ReadoutOracle.lean`, `ProgramOracle.lean`, [Shared/Readout/Semiclassical/Blocks](../Semantic/Shared/Readout/Semiclassical/Blocks/Read.lean) |
| The source row, from the callees' contracts | The parsed program lowers to the flag's flips around the shared window loop and meets its parsed row: the exponent window wires end in `\|0⟩`, and the records hold a good pair with at least the probability the row's bound states. Over the masks the mean probability is at least `(max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))²`. Premises: the two callees' contracts, the curve's group law, the masks' failure bound | [Semantic/Composition](Semantic/Composition/README.md) |
| The `.qppm` row, with both errors | `IonQ.qppm` meets its own printed row, `within ‖Tr_anc(.)‖₁ ≤ E + 2·L` and `Pr[ iqGood(…) ] ≥ bound − E − L`, for every located realisation; `E ≤ 2·10⁻⁵` at the paper's 466 bits | [Semantic/Compilation](Semantic/Compilation/README.md) `PrintedSpec` |
| Admission of the source | Every gadget of the inlined source meets an admission contract (wires below the quantum width, the operands of a gate distinct, records in the record band), and the program body is admitted at every parameter point meeting the row's `requires`. The proof changed the source in two places: four clauses of the `requires`, and the lookups' phase fix, whose `Z` under a record parity the certified chain does not admit. From the same contracts, and one control contract a gadget (no gate targets an exponent window wire but the phase fix's two flips of the lowest), the two callees of the program lower, to commands that preserve trace, never touch the readout's records and read the exponent window wires as controls | [Semantic/Compilation](Semantic/Compilation/README.md#admission) `Admission/Top`, `Control/Top`, `Callees` |
| Success under faults and the runs | `Pr[ iqGood(…) ] ≥ exp(−Λ)·(bound − E)` a run (the printed `success` line); over the masks the mean is at least `exp(−Λ)·((max 0 (√… − 2p))² − 1/pGoodDen − E)`: `0.4066` and at most `2.46` runs at the paper's `p_f` and `Λ ≤ 0.30731`, both premises | `StochasticSuccess`, `MeanSuccess.ionq_mean_success` |
| The paper's success figures | Logical failure `0.2646`, `40.7 %`, `63.3 %`, at most `2.46` and `1.58` runs: arithmetic on the paper's stated inputs | `Resource/Logical/SuccessModel.lean` |
| Paper model | Every sum, product and rounded entry of the paper's layer, runtime, footprint, cat-state and stopping-rule accounting follows from its stated inputs, with one exception of one unit in a last digit | `Resource/Logical/PaperModel.lean`, `MeasurementModel.lean` |
| Codes | Q102 `[[102, 22, 9]]` and Q66 `[[66, 4, 10]]` from the printed polynomials have the printed `n` and `k`; the Walking Cat paper's basis is a symplectic basis of Q102 (rows of weight at most 12); C6 with the four logical operators the paper prints. Distances are the papers' figures, not checked | `compiler/analysis/ionq_codes` |
| Factory representatives | The appendix's 190 representatives on Q66: each commutes with the checks and has the printed weight, the rows of one measurement layer are pairwise disjoint, the four cat-mediated layers stay at weight 16 (the destructive layers reach 22), and the names are the logical operators of one basis | `ionq_code_cases.exe`, input `Resource/Inputs/Q66Representatives.txt` |
| Memory representatives | Every logical Pauli product of at most three logical qubits of Q102 (43,725 of them) has a representative of weight at most 30: the bound the Walking Cat paper states and the IonQ paper uses, for which neither prints the operators. Found by a search of ours, each checked as its product times checks with its sign | `ionq_code_cases.exe`, input `Resource/Inputs/IonQCodes.codes` |
| Cat-state measurement | The `.qec` statement `catmeasure` on one block or two, with its certificate and its expansion to physical cycles (cat preparation and verification, the stitch of two cats by Bell pairs, the coupling, the block's round): a state-vector control of a cycle on `[[6, 2, 2]]` blocks, and listings that the VM validates | `compiler/test/qec_to_sys/cat_measure.ml`; [design](../../../docs/design/CAT_STATE_BLOCKS_PROPOSAL.md) |
| Single measurements on the memory code | A measurement of one or three logical qubits of a Q102 block, and of a product over two blocks, lowered by `prepare_qec --opt cat-measure` and compiled with the audits' standard schedule: `RESOURCE_VALIDATED`; a cycle takes 4.64 ms on one block and 5.46 ms on two, against the paper's 5.4 ms, with a round that is the compiler's and not the paper's. Component checks, not a result of the paper | [Validation](Resource/Reports/Validation.md) |
| Syndrome cycle | The depth of a syndrome-extraction cycle is printed, not derived. By the Walking Cat architecture's transport rule the printed schedules give 26.75 to 27.75 operation cycles for the memory code (printed 27.0) and 19.1 to 20.1 for the factory code (printed 17.0) | `Resource/Logical/SyndromeCycle.lean` |

## Findings

1. **The factory code's cycle is longer than printed, and four factories then miss the paper's own
   criterion.** The paper sizes the factories by the mean depth of an accepted `CCZ` state, 555.75 operation
   cycles at a Q66 cycle of 17.0, against four injections of 147.48. The transport of the printed Q66 schedule
   alone is 8.1 operation cycles (four changes of polynomial of 33 steps each, and 30 steps within), so a
   cycle is at least 19.1. Above 18.42 the same criterion asks for five factories
   (`SyndromeCycle.four_factories_need`). The transport rule is inferred: it reproduces the two published
   entries of the Walking Cat paper exactly (15.65 and 10.10 operation cycles) and is stated in neither paper.
2. **The program can be written down from the paper only with choices of ours.** The paper gives integer
   algorithms for the point addition and the square-subtract, and describes the in-place multiplication by
   its differences from Schrottenloher's published circuit (arXiv:2606.02235). It publishes no circuit and no
   compiled schedule. [The choices](#choices-of-ours) are listed below; with them the Toffoli count lands
   within 1 % of the paper's.
3. **One table entry is off by one unit in its last digit**: the 28-window subtotal is printed as 607.616 h;
   its layers at the printed layer time give 607.617 h, as do the ten rows above it
   (`PaperModel.subtotal_hours_entry`). The total is unaffected.
4. **The failure rate rests on a binary GCD whose failures nothing bounds.** The paper bounds the failures
   of its in-place multiplications by a Monte Carlo estimate. Here everything else in `p_f` is proved, the
   GCD's replays included, and one premise is left: how many inputs `u` the binary GCD's record fails on
   (`Semantic/Failure/GcdCount.RB`). At the paper's point the record's registers shrink at the average
   rate and its comparisons read the top 77 bits. Its failures are large deviations, no argument bounds
   them, and they are real: 1,989 of `u = 1 … 2000` fail. The same circuit at another of its parameter
   points removes the premise. It compares whole registers, keeps them as wide as the record's worst case
   and runs `2n + 1` steps. There `RB = 0` is proved (`Semantic/Failure/GcdWorst.rb_worst`), and so is
   `p_f ≤ 1.08·10⁻⁴`. The price is 2,084,340 Toffolis a point addition (+73 %), 65.0 M for the program
   (+61 %) and 1,822 logical qubits (+21 %): [IonQFixed](../IonQFixed/README.md).

Noted while reading, not yet checked by a listing or a proof:
- The runtime charges every measurement layer the mean duration of three Viterbi measurements run together,
  5.46 cycles. The compiled circuit has up to 24 measurements in a layer. In the paper's own model the mean
  of the longest of 24 weight-30 measurements is 6.6 cycles and of 12 is 6.1 (recomputed numerically, not in
  Lean); the paper does not say how many layers are that wide. The expected length of a schedule with random
  durations is also not the sum of the means along one path.
- The factory criterion compares mean supply (one state per 138.9 operation cycles from four factories) with
  mean demand (one per 147.48 while Toffolis follow one another). Supply is random, with restarts, and a
  factory holds one state.
- The lower bound on the success probability starts from Mosca's bound for two registers of `nb + 1` bits.
  The algorithm drops three windows (48 bits of the second register). The bound's event (each estimate one
  of the two nearest of its phase) keeps its probability when the second register is shorter: the bound is
  proved for registers of any two widths (`dlog_good_outcome_prob_ge`). What changes is the recovery: the first outcome
  still determines the character (`first_register`), and the second leaves at most `2^48` candidates for the
  logarithm (`second_register`), a search the paper takes from other work and this audit does not formalize
  ([Semantic](Semantic/README.md)).
- The bound `p_f ≤ 0.03346` on the failure probability of the approximate arithmetic rests on a Monte Carlo
  estimate for the in-place multiplications (stated with confidence `1 − 2^−128`). With the main text's
  rounding `p_f ≤ 0.0335` the printed `0.553` does not follow (`0.5528…`); it follows from the appendix's
  `0.03346` (`SuccessModel.oracle_bound`, `oracle_bound_rounded`). The rest of the bound is proved here,
  for the predicates the runs on words use (`Semantic/Failure`): over the paper's masks, every other
  operation and the exceptional points contribute at most `7.6·10⁻⁷` (the paper's appendix counts the same
  operations), so the total is `0.03344486 ≤ 0.03346` exactly when the recorded division and multiplication
  each fail on at most the paper's fraction `0.000149304` of their input pairs. The GCD's replays are proved
  as well (`Semantic/Failure/GcdCount`): on a record that is exact, a step of either replay fails on at most
  `2^−30` of its inputs, so with the paper's fraction as the premise on the binary GCD's records alone the
  bound is `0.03352851 ≤ 0.03353` and the mean success `0.4065` instead of `0.4066`
  (`MeanSuccess.ionq_mean_success_at_point`). The records' fraction is the premise the audit cannot discharge
  at the paper's point (finding 4): the truncated binary GCD's register widths (`n + pad + 2 − i/1.413`)
  are an average-case design, and no known argument bounds how often it exceeds them on uniform inputs.
  Its failures are real and not rare among structured inputs (of `u = 1 … 2000` all but the eleven powers
  of two, and all `p − u`); sampled with the Lean predicates, the records fail on 17 of `10^6` inputs (a
  Clopper–Pearson bound `0.000140` at `1 − 2^−129`, below the paper's `0.000149304`) and the replays on
  none.

## Parameters

`secp256k1`: `p = 2^256 − c`, `c = 2^32 + 977`. Windows of 16 bits, a first lookup of `2^18` entries, 28
point additions. Approximations as in the paper: carries of a modular correction truncated after 65 bits,
phase comparisons on 32 bits, 32 padding bits for a slice addition, 32 bits for the zero test of a negation.
In-place multiplication: 402 steps in 134 groups of three, registers of `min(258, 295 − ⌊1000k/1413⌋)` bits at
step `k`, comparisons on the top 77 bits, the zero/`p` exchange in the first 37 steps.

## Choices of ours

The paper does not fix these; each is a place where another reading would change the counts slightly.

| Subject | Choice | Paper's text |
|---|---|---|
| Start of the record | 402 uniform steps from `(u, w) = (p, 2x + p)`, so the first step computes the paper's `ṽ = v + (1 − a)u` | the representation `(u, ṽ)` and the step are given; the start is not |
| Register widths | two bits above Schrottenloher's `n − k/1.413 + 2.3√n`, for the sum before the halving and for `ṽ ≤ v + u` | "Register size at iteration i" |
| Halving and doubling | a shift of the register by pairs of CNOTs | not stated |
| History | groups of three steps compressed by Schrottenloher's five-Toffoli circuit and stored in the freed top qubits of the two shrinking registers (346 qubits each) | "compress each set of six local history qubits into five" |
| Replays | the recorded steps applied to `(0, y)` for the division and inverted on `(y, y)` for the multiplication, one conditionally inverted modular addition, one modular halving or doubling and one controlled exchange per step | "the two replays use modular halvings and doublings" |
| Zero and `p` | exchanged before a subtracting step of the division and after an adding step of the multiplication, in the first 37 steps | "in the addition branch, we conditionally swap the values 0 ↔ p … before invoking the conditionally-inverted adder" |
| Lookup | one unary iteration of `2^16 − 1` Toffolis; the split into two parallel halves is a schedule, not a different circuit | the zipper construction |
| Phase lookup | one traversal of `2^15 − 1` Toffolis after the third lookup, reading all five measured words | "LookupPhaseFix" |
| Readout | a rotation ladder under the earlier outcomes, as in the other audits' recycled windows | one synthesised rotation per qubit |

## Not represented

- The layout of logical qubits in blocks and the integrated routing between components: these are schedules
  of the encoded stage, which does not exist yet.
- The paper's program on the device. The lowering to cat-state measurements exists, with the paper's
  lanes (registers interleaved in blocks, since 2026-11-24) and a relay of a product on three blocks
  through a hole of a block (the paper's use of a block's 22nd qubit), both tested on small blocks and not
  yet run on the program. What stops a listing is the blocks' Clifford frames: in the paper a CNOT inside
  a block costs nothing, here every one of the program's about `1.5·10^9` Clifford gates is measured,
  which would make a run years long. Also missing: the magic port on the factory's code, the frames'
  clearing by logical CliNR, the `CCZ` factory as more than a contract, the paper's syndrome cycle, loss
  and leakage: see the [design note](../../../docs/design/CAT_STATE_BLOCKS_PROPOSAL.md) for what is done
  and what is not.
- The meaning of the program as a theorem. The top specification states conditions on the parameters; the
  postcondition (the accumulator holds the sum on the curve) and the failure probability are checked on
  samples, not proved. The links of the semantic chain that exist and those that do not are in the
  [semantic guide](Semantic/README.md).

## Reproduce

Run from the repository root, with the OCaml switch of the [compiler guide](../../../compiler/README.md).

```sh
dune build --root compiler ./analysis/ionq_source/ionq_source_cases.exe ./analysis/ionq_codes/ionq_code_cases.exe ./test/qec_to_sys/cat_measure.exe ./test/qec_to_sys/cat_measure_pass_tests.exe ./analysis/system_sensitivity/prepare_mapped_qppm.exe
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe                        # the regression, about 80 s
compiler/_build/default/analysis/ionq_codes/ionq_code_cases.exe                           # the codes and the two tables of representatives
compiler/_build/default/test/qec_to_sys/cat_measure.exe                                              # the cat-state measurement
compiler/_build/default/test/qec_to_sys/cat_measure_pass_tests.exe                                         # its lowering pass
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe --failure-rate 1000000  # modelled failure rate
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe --gcd-fraction 1000000  # the Lean predicates, sampled (about 46 min)
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe --gcd-structured        # records on structured inputs
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe --fixed                 # the IonQFixed point, about 70 s
compiler/_build/default/analysis/system_sensitivity/prepare_mapped_qppm.exe FormalRV/Audit/IonQ/IonQ.prog --ccx-open -o OUT.qppm
lake build FormalRV.Targets.IonQ
```
