# Alice & Bob: semantic proofs

[Guide](../README.md) · [Resource findings](../Resource/README.md)

The semantic statement of this audit is the one of [Gidney 2025's audit](../../Gidney2025/Semantic/README.md),
on this program: from `|0⟩` on every wire, under the top `requires`, the two Fourier readouts give an
Ekerå–Håstad good pair with probability at least 1/8 (the `outcomes` clause of
[`main.spec.prog`](../AliceBob.prog)). At the source (`.prog`) it is proved in Lean, at the paper's RSA-2048
point, under the paper's Assumption 2 and nothing else (`point_top_semantic_e2e`). At the `.qppm` the root
stage is the Lean pass chain's compilation of the source, it meets its printed specification, and every
realisation whose fault budget is at most 0.1851 gives the good pair with probability at least 0.1038 a run
(`success_at_point`), so at most 9.64 runs are expected. The LDPC-cat chip's stages `AliceBobLdpc.prog` and
`AliceBobLdpc.qppm` hold the same gadgets, program, printed row and noise specification (`LdpcStage`), so
every statement above holds of them; with the budget of that chip's listing, at most 1.7049, a run gives the
good pair with probability at least 0.0227 (`ldpc_success_at_point`), so at most 44.06 runs are expected.
The cat-form stages `AliceBobCat.qppm` and `AliceBobLdpcCat.qppm`, from which both chips' encoded stages are
lowered, are the pass chain's compilation of the source with every Toffoli an AND into its target, and they
meet the same row under the same hypotheses: every Toffoli of every execution of the program finds its target
at `|0⟩` (`cat_artifact_meets_spec_e2e`, `ldpc_cat_artifact_meets_spec_e2e`). They meet their printed
specification too, and with their own counts (the AND form lays more measurements and `|Y+⟩` preparations,
`N_L = 204,996,943,247` at the point against `189,119,054,885`) the bounds per run are those of the standard
stage: a budget at most 0.1851 gives the good pair with probability at least 0.1038 (`cat_success_at_point`),
on the LDPC-cat chip at most 1.7059 gives at least 0.0227 (`ldpc_cat_success_at_point`, at most 44.06 runs),
and at most 1.0804 by the listing's rounds gives at least 0.0424 (`ldpc_cat_success_at_point_rounds`, at most
23.59 runs).

Build: `lake build FormalRV.Targets.AliceBob`. Every module carries `#verify_clean` (axioms `propext`,
`Classical.choice`, `Quot.sound` at most).

## The top statement

[`Top/TopSemantic.lean`](Top/TopSemantic.lean), for the parsed program `abProgC` and its parsed row `abtrow`:

- `ab_top_lower`: `abProgC` lowers, in the program's own gadget table, to `topCmd u (abACmd T (uA u) aenv tb)`,
  Gidney2025's top command around this program's approximate modular exponentiation;
- `ab_top_semantic_of_assumption2`: under `abtrow.requires` at the context, `Assumption2 u`,
  `SuccessMargin u` and `TracePres` of that command,
  `SemanticAt abtrow gDefs (topFuel F u) c (u "dim") (topCmd u (abACmd T (uA u) aenv tb))`: the row's
  `requires`, `assumes`, `ensures` and `outcomes` hold for the lowered program;
- [`Admission/TracePres.lean`](Admission/TracePres.lean): `ab_tracePres` proves `TracePres` of that command
  from the `requires`, and `ab_top_semantic_e2e` is the row without that hypothesis.

`ab_top_semantic` is the same with the bound `1/8 ≤ progMass T u` as its hypothesis, `ab_top_outcomes_iff`
states that the `outcomes` column is that bound, and `ab_top_semantic_of_outcomes` gives the contract for any
`outcomes` column that holds at the output.

At the paper's point ([`Validation/PointTopE2E.lean`](Validation/PointTopE2E.lean)) the `requires` and the
margin are proved, so `point_top_semantic_e2e` has one hypothesis: `Assumption2 uS`, the paper's Assumption 2
on the instance's ideal masked state, which the paper supports numerically and does not prove.

## What is stated in the program's text

- **The whole algorithm.** `main` runs the oracle, the readout of the accumulator and the semiclassical
  Fourier readout of the two exponent parts, as `Gidney2025.prog`'s does. The paper implements the
  readout "as in" Gidney 2025's App. A.5 and leaves it out of its shot (Sec. `sec:C7-budget`); without it
  the program has no outcome to state.
- **The rows are Gidney2025's, with two weaker preconditions.** `abReduce`, `abUnreduce`, `abOnePrime`,
  `abPrimes`, `abApproxModexp` and `main` state the `assumes`, `ensures` and `outcomes` of `gLoop2`,
  `gUnloop2`, `gOnePrime`, `gPrimes`, `gApproxModexp` and Gidney2025's `main`, on the same record bands.
  The `requires` differ in two clauses, as the paper's parameters need: `W3a·w3 ≤ cl + 1` (21 against
  `cl = 20`) for `W3a·w3 ≤ cl`, and `ell ≤ W4·w4` (20 against 20) for `ell + 1 ≤ W4·w4`.
- **The reduction steps are Gidney2025's gadgets.** `abReduce` calls `gLoop2Step` and `abUnreduce` calls
  `gUnloop2Step` at `n = cl`, placed on the window of the top `cl + 1` qubits of the step's register. A
  reduction keeps `gLoop2`'s record band and writes its first `(D − cl)(2cl − 1)` records.
- **One qubit is parked.** With `W3a·w3 = cl + 1` the third loop reads the first quotient qubit. `abOnePrime`
  exchanges it with the register's top qubit, which is `|0⟩`, before the third loop and back after its
  reversal (`accYSwapG`, six CNOTs a prime).

## What is proved in Lean

| Group | Result |
|---|---|
| [`Bindings/`](Bindings/Source.lean) | `abGadgets`, the gadget table read off `AliceBob.prog` (52 gadgets). `ab_g25_environment`, `ab_g25_elab`: the 47 gadgets taken from `Gidney2025.prog` are Gidney2025's, recursively, so a body that calls only them elaborates as there. |
| [`Reduce/`](Reduce/ReduceSource.lean), [`Unreduce/`](Unreduce/UnreduceSource.lean) | **The rows of `abReduce` and `abUnreduce`.** `step_at_window`, `unstep_at_window` ([`WindowArith`](Reduce/WindowArith.lean)): the step on the window computes the step on the register. `abReduce_lower`, `source_row`, `parsed_contract`: the chain of Gidney2025's steps on their windows satisfies the parsed row, whose columns are those of `gLoop2` (`row_is_gLoop2`); the same for the inverse. |
| [`OnePrime/`](OnePrime/RowFinal.lean) | **The row of `abOnePrime`.** The eight calls on the master family of Gidney2025's unit: the first loop (Gidney2025's `run1`), `abReduce` (`reduce_run`), the swap (`swap_run`: the dlog word becomes `parkBit cl (D+1)` of itself), the third loop and its reversal for any dlog word (`run3_word`, `run5_word`), the fourth loop under `ell ≤ W4·w4` (`run4`: its row at a context with `ell − 1`, the command is the same), the swap back and `abUnreduce` (`unreduce_run`); composed in `ab_one_prime_chain` and, at the unit's own context, `ab_one_prime_run`. The requirements over the two weaker clauses: `ABNum`, `ab_num`, `unit_req`; `py3_park`: the residue the third loop writes from the parked word is `g^x mod p`. The row: `ab_op_row`, `ab_op_row_R`, `ab_op_pair`, `ab_op_stage`; the call lowers to the body `abBodyR` (`ab_op_call_lower`). |
| [`Primes/`](Primes/RowFinal.lean) | **The row of `abPrimes`**: each prime's requirements from the loop's (`ab_prime_req`, `ab_prime_num`), the loop on the master family (`ab_loop_inv`), `ab_p_row`, `ab_p_stage`, and the call's lowering with the row (`ab_primes_call_row`). |
| [`Approx/`](Approx/Row.lean) | **The row of `abApproxModexp`**: the mask, the prime loop and the tail (`ab_approx_run`), `ab_a_row`, `ab_approx_call_row`. |
| [`Top/`](Top/TopSemantic.lean) | **The top row**, above; `abProgC_eq`: the parsed program is Gidney2025's top program with this approximate modexp; `ab_top_req_approx`, `ab_start_at`: the start invariant of Gidney2025's top theorems. |
| [`Success/`](Success/SuccessMass.lean) | **The success mass from this program's `requires`**: `ab_progMass_ge_eighth` (`1/8 ≤ progMass T u` under Assumption 2 and the margin), the mask share, the accumulator deviation and the readout gap behind it, and the forms for any event (`ab_progMassOn_ge`, `ab_progMassOn_recEv_ge`, `ab_rec_top_outcomes_iff_of`). |
| [`Admission/`](Admission/TracePres.lean) | **Trace preservation from admission.** Each gadget of the program meets its footprint contract: the 47 shared ones by Gidney2025's library through `ab_g25_environment`, the five own ones under the contracts of the gadgets they stand for (`ab_libKP`). The program is admitted under its `requires` (`ab_main_admitCall_of_requires`), an admitted source executes with a trace-preserving lowering (`source_executes`, by induction on the admission), and that lowering is the top command (`ab_tracePres`). `ab_top_semantic_e2e`: the top row under the `requires`, Assumption 2 and the margin. |
| [`Validation/`](Validation/PointRequires.lean) | **The paper's RSA-2048 point.** `PointTables`: the instance's scalars and tables over the kernel-checked witness of its residue system, `FormalRV/Shor/Witness/RSA2048ResidueAB` (22,658 primes of 20 bits with Lucas certificates, the window condition, `∏ p ≥ N^214`, the deviation bound, the discrete logarithms of the window products; generated by `emit_residue_lean`). `point_satisfies_parsed_requires`: each of the 65 clauses of the parsed `requires`, the table laws and the reconstruction law (`point_crtUnits`) among them. `point_margin` (`SuccessMargin uS`: the three losses sum to 0.3933 against 0.3966), `point_success_mass` (`1/8 ≤ progMass` under Assumption 2 alone; `13/100` also holds), `point_tracePres`, `point_top_semantic_e2e`. |
| [`Compilation/`](Compilation/PrintedSuccess.lean) | **The measurement-level stage**, by the route of Gidney2025's `Semantic/Compilation`. `gadgets_are_the_compilation`, `program_is_the_compilation` ([`ArtifactIsTheCompilation`](Compilation/ArtifactIsTheCompilation.lean)): the 52 gadget bodies and the program body of the root `AliceBob.qppm` are what the pass chain produces from the source (`compileGadgetsW false .autoOpen`), by kernel reduction; no body reuses an ancilla site or a record. `artifact_meets_spec_e2e` ([`EndToEnd`](Compilation/EndToEnd.lean)): the compiled artifact meets the top row within its error budget, with admission from the `requires`. `artifact_meets_printed_spec` ([`PrintedSpec`](Compilation/PrintedSpec.lean)): the printed row with the synthesis error of the phase gradient and the located logical error. `success_probability_with_faults`, `expected_runs_printed` ([`PrintedSuccess`](Compilation/PrintedSuccess.lean)): under independent stochastic faults of budget `Λ` the good pair has probability at least `exp(−Λ)·(1/8 − E)`, and the printed `shots` bound. |
| [`Validation/PointFault.lean`](Validation/PointFault.lean) | **The bound at the paper's point**: `point_success_fault` (`exp(−Λ)·(1/8 − 2·10⁻⁹·25)`), `success_at_point` (budget at most 0.1851: at least 0.1038 a run under Assumption 2), `expected_runs_at_point` (at most 9.64 runs), and the same through the printed line (`printed_success_at_point`). For the LDPC-cat chip's stage: `ldpc_point_success_fault`, `ldpc_success_at_point` (budget at most 1.7049: at least 0.0227 a run), `ldpc_expected_runs_at_point` (at most 44.06 runs), `ldpc_printed_success_at_point`, and by the rounds the listing runs `ldpc_success_at_point_rounds` (budget at most 1.0795: at least 0.0424 a run) and `ldpc_expected_runs_at_point_rounds` (at most 23.59 runs). The layout, the fit of the footprint and the realisation with its rates are hypotheses, as in the other audits. |
| [`Compilation/StochasticSuccess.lean`](Compilation/StochasticSuccess.lean) | **The fault budget of a run** at the paper's rates for the repetition-cat chip (`d = 15`, `p_Z = 5·10⁻⁴`): `rate_cycle_law`, `ab_budget` (`Λ ≤ 0.1851` over the standard listing's time), `ab_value` (`exp(−Λ)·s ≥ 0.1038` for a noiseless bound `s ≥ 1/8 − 10⁻⁷`), `ab_runs` (at most 9.64 runs for one useful pair), `ab_budget_paper_time` (`Λ ≤ 0.0081` over the paper's shot length). For the LDPC-cat chip (block `[[5045, 1434, 16]]`, repetition layer `d = 13`): `ldpc_rate_rep_law`, `ldpc_rate_block_law` (the paper's two fits), `ldpc_budget` (`Λ ≤ 1.7049` over the chip's listing with a cycle of every block in each microsecond, the count `ab_budget` uses and the System row of the expected-attempts table: 1.3395 from the 307 wires on repetition blocks, 0.3483 from the block, charged at its 1,434 logical qubits), `ldpc_value` (`≥ 0.0227`), `ldpc_runs` (at most 44.06), `ldpc_budget_rounds` (`Λ ≤ 1.0795` over the rounds the listing runs, 3.3 µs for the block and 1.4 µs for a repetition block: at least 0.0424, at most 23.59 runs), `ldpc_budget_paper_time` (`Λ ≤ 0.0648` over the paper's shot length). For the cat-form stages, with their printed `N_L = 204,996,943,247` and the same listings: `cat_budget` (`Λ ≤ 0.1851`), `ldpc_cat_budget` (`Λ ≤ 1.7059`) with `ldpc_cat_value` (`≥ 0.0227`), `ldpc_cat_budget_rounds` (`Λ ≤ 1.0804`) with `ldpc_cat_value_rounds` (`≥ 0.0424`). The locations are stated inputs: see the module. |
| [`Compilation/LdpcStage.lean`](Compilation/LdpcStage.lean) | **The LDPC-cat chip's source and measurement-level stage are the repetition-cat chip's**: `ldpc_source_gadgets`, `ldpc_source_program`, `ldpc_artifact_gadgets`, `ldpc_artifact_program`, `ldpc_row`, `ldpc_row_defs`, `ldpc_noise` (by kernel reduction on the two parsed files), so `ldpc_gadgets_are_the_compilation` and `ldpc_program_is_the_compilation`. The header's code names the blocks of the encoded stage and is not read here. |
| [`Compilation/CatStage.lean`](Compilation/CatStage.lean) | **The cat-form stages are the AND form's compilation**: `cat_source_gadgets`, `cat_source_program` (the source of `AliceBobCat.prog` is `AliceBob.prog`'s), `cat_gadgets_are_the_compilation`, `cat_program_is_the_compilation` (each body of `AliceBobCat.qppm` is `compileGadgetsW false .andOpen` / `compileKW false .andOpen` of the source, by kernel reduction), `cat_gadgets_no_reuse`, `cat_program_no_reuse`; for the LDPC-cat chip, `ldpc_cat_source_gadgets`, `ldpc_cat_source_program`, `ldpc_cat_artifact_gadgets`, `ldpc_cat_artifact_program`, `ldpc_cat_row`, `ldpc_cat_row_defs`, `ldpc_cat_noise`, so `ldpc_cat_gadgets_are_the_compilation` and `ldpc_cat_program_is_the_compilation`. |
| [`Clean/`](Clean/Program.lean) | **Every Toffoli of the program has a clean target**, as contracts of the judgment `CleanJ` (`Descent/Passes/CczLeaf/AndClean`: known bits and known agreements, sound for every execution). The library's gadgets ([`Adder`](Clean/Adder.lean), [`Lookup`](Clean/Lookup.lean)) end with the wires they write forgotten and their carries and bands back at `0`; a carry by a measured reset into a record at `0`, a power-of-two entry of a band only by the `CNOT` that undoes its copy, so the judgment tracks that the entry agrees with its address wire from the power product to the release. Above the library the contracts are coarse ([`Frame`](Clean/Frame.lean): every qubit and every record written forgotten, the lanes some Toffoli writes at `0`): `gLoop1_clean`, `abReduce_clean`, `gLoop3_clean`, `gLoop4_clean`, `gUnloop3_clean`, `tailAfterPrimes_clean`, `abOnePrime_clean`, `abPrimes_clean`, `abApproxModexp_clean`, and `abProgram_clean` for the body of `alicebob`, at every layout the row's `requires` gives (`Lay.Ok`). |
| [`Compilation/CatEndToEnd.lean`](Compilation/CatEndToEnd.lean) | **The cat-form stages meet the row**: `source_ccx_clean` (on the valid inputs meeting the row's `assumes`, at every parameter point meeting its `requires`, every Toffoli of every execution of the source finds its target at `0`: `abProgram_clean` from the register at `|0⟩`), `cat_artifact_meets_row_e2e`, `cat_artifact_meets_spec_e2e` (the hypotheses of `artifact_meets_spec_e2e`, the cat artifact, `endpoint_spec_and` with the clean premise proved), `ldpc_cat_artifact_meets_spec_e2e`. |
| [`Compilation/CatPrintedSpec.lean`](Compilation/CatPrintedSpec.lean), [`Compilation/CatPrintedSuccess.lean`](Compilation/CatPrintedSuccess.lean) | **The cat-form stage under located and stochastic faults**: its printed row, `define` table and noise lines are `AliceBob.qppm`'s (`cat_row`, `cat_row_defs`, `cat_noise_lines`), its count functions and `N_L`, `N_T` are the program's as the located-noise chain renders them, the AND form's templates among them (`cat_noise_tables`, `cat_noise_program`, by kernel reduction), it passes the located checker (`cat_artifact_checked`, `groundOKB_of_admitted_with false .andOpen`), and `cat_artifact_meets_printed_spec`; under independent stochastic faults of budget `Λ` the good pair has probability at least `exp(−Λ)·(1/8 − E)` (`cat_success_probability_fault`, `cat_success_probability_printed`, `cat_success_probability_requests` with `E ≤ 2·10⁻⁹·gradBits`), and the printed `shots` bound (`cat_expected_runs_printed`). |
| [`Validation/CatPointFault.lean`](Validation/CatPointFault.lean) | **The cat-form stage's bound at the paper's point**: `cat_point_success_fault`, `cat_success_at_point` (budget at most 0.1851, `cat_budget`: at least 0.1038 a run), `cat_point_success_printed`, `cat_printed_success_at_point`; for the LDPC-cat chip's cat stage `ldpc_cat_point_success_fault`, `ldpc_cat_success_at_point` (budget at most 1.7059, `ldpc_cat_budget`: at least 0.0227 a run), `ldpc_cat_success_at_point_rounds` (budget at most 1.0804, `ldpc_cat_budget_rounds`: at least 0.0424), `ldpc_cat_point_success_printed`, `ldpc_cat_printed_success_at_point`. The expected runs are `expected_runs_at_point` (9.64), `ldpc_expected_runs_at_point` (44.06) and `ldpc_expected_runs_at_point_rounds` (23.59), statements about any runs with those probabilities. |

## How the proofs relate to Gidney2025's

Gidney2025's proofs are not edited. Its rows of the 47 shared gadgets hold here through `ab_g25_elab`. Its
lemmas that take that audit's parsed `requires` (or `OPNum`, the unit's requirements as numbers) cannot be
used at this point, where `W3a·w3 ≤ cl` and `ell + 1 ≤ W4·w4` are false; each has a version here over this
program's rows (`abrow`, `abprow`, `abarow`, `abtrow`) or over `ABNum`. No step of the chain needs either
of the two stronger facts: `W3a·w3 ≤ cl` served Gidney2025 only to identify the window the third loop reads
with the reduced exponent, which the parked qubit does here, and `ell + 1 ≤ W4·w4` only to bound a prime by
`2^(W4·w4)`, which `ell ≤ W4·w4` does.

## What is not proved

- **The locations of a run.** Both chips' encoded stages (`.qec`) are `prepare_qec` of the cat-form stages, and
  no Lean module reads an encoded stage or a listing: the locations the budgets count (block-cycles or rounds,
  the factory's `|Y+⟩` states, and the printed counts at the point) are stated inputs of
  [`StochasticSuccess`](Compilation/StochasticSuccess.lean), as for the standard stage.
