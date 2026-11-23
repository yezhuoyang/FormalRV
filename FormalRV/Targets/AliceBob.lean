import FormalRV.Audit.AliceBob.Resource.Logical.PaperModel
import FormalRV.Audit.AliceBob.Resource.Logical.ToffoliCount
import FormalRV.Audit.AliceBob.Resource.Logical.ResourceRows
import FormalRV.Audit.AliceBob.Resource.Runtime.HierarchicalRuntime
import FormalRV.Audit.AliceBob.Semantic.Bindings.Source
import FormalRV.Audit.AliceBob.Semantic.Reduce.ReduceSource
import FormalRV.Audit.AliceBob.Semantic.Unreduce.UnreduceSource
import FormalRV.Audit.AliceBob.Semantic.OnePrime.RowFinal
import FormalRV.Audit.AliceBob.Semantic.OnePrime.LowerUnit
import FormalRV.Audit.AliceBob.Semantic.Primes.Stage
import FormalRV.Audit.AliceBob.Semantic.Primes.CallRow
import FormalRV.Audit.AliceBob.Semantic.Primes.RowFinal
import FormalRV.Audit.AliceBob.Semantic.Approx.Row
import FormalRV.Audit.AliceBob.Semantic.Approx.Lower
import FormalRV.Audit.AliceBob.Semantic.Top.TopRow
import FormalRV.Audit.AliceBob.Semantic.Success.SuccessMass
import FormalRV.Audit.AliceBob.Semantic.Success.Recover
import FormalRV.Audit.AliceBob.Semantic.Success.RecoverRow
import FormalRV.Audit.AliceBob.Semantic.Top.TopSemantic
import FormalRV.Audit.AliceBob.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.AliceBob.Semantic.Compilation.LdpcStage
import FormalRV.Audit.AliceBob.Semantic.Compilation.CatStage
import FormalRV.Audit.AliceBob.Semantic.Compilation.CatEndToEnd
import FormalRV.Audit.AliceBob.Semantic.Validation.CatPointFault
import FormalRV.Audit.AliceBob.Semantic.Validation.PointTopE2E
import FormalRV.Audit.AliceBob.Semantic.Validation.PointFault

/-!
# Build target `FormalRV.Targets.AliceBob`

The audit of Pappalardo et al., "Shor's algorithm compiled on cat qubits: 22 593 qubits for
RSA-2048 in 3.14 days" (arXiv:2610.37839v1):

- the paper-model certificate, which evaluates the paper's closed forms at its RSA-2048 point
  (Toffoli and `|i⟩` counts, the physical qubits of the repetition-cat and LDPC-cat chips, the
  cycles of a shot);
- the program's logical resource: the parsed program elaborates and prices to its resource row at
  every parameter point, 824,213,094 Toffoli gates at the paper's point, and the six parsed `resource`
  rows hold (`Resource.Logical.ToffoliCount`, `Resource.Logical.ResourceRows`);
- the layer runtimes: the services, the written bounds of the `.prog`, `.qppm` and `.qec` stages, the
  System row and the gaps between them (`Resource.Runtime.HierarchicalRuntime`);
- the gadget table of `AliceBob.prog` and its agreement with Gidney2025's gadgets
  (`Semantic.Bindings.Source`);
- the arithmetic of the windowed reduction step (`Semantic.Reduce.WindowArith`) and the source rows
  of the two reduction loops, `abReduce` and `abUnreduce` (`Semantic.Reduce.ReduceSource`,
  `Semantic.Unreduce.UnreduceSource`);
- the row of one prime, `abOnePrime`, under its two preconditions that are weaker than Gidney2025's
  (`W3a*w3 ≤ cl + 1`, `ell ≤ W4*w4`): the parsed call lowers to the unit's body
  (`Semantic.OnePrime.LowerUnit`), the row holds at that body, and the unit is a stage of the
  caller's branch invariant (`Semantic.OnePrime.RowFinal`);
- the row of the prime loop, `abPrimes`: the parsed call lowers to the loop of the units' bodies and
  the row holds at it (`Semantic.Primes.CallRow`, `Semantic.Primes.RowFinal`), and the loop is a
  stage of the caller's branch invariant (`Semantic.Primes.Stage`);
- the row of `abApproxModexp`: the parsed call lowers to the mask, the prime loop and the tail, and
  the row holds at that command (`Semantic.Approx.Lower`, `Semantic.Approx.Row`);
- the row of the program `alicebob` as parsed, and its comparison with Gidney2025's top row
  (`Semantic.Top.TopRow`);
- the success bound read off that row's `requires`, with the paper's Assumption 2 and the margin of
  the instance as hypotheses: the program's mass of the Ekerå–Håstad good pair is at least 1/8
  (`Semantic.Success.SuccessMass`), the mass of the single-shot recoverable event is at least any
  bound within its margin (`Semantic.Success.Recover`), and the outcome column of the row judged
  by single-shot recovery holds exactly when its bound is at most that mass
  (`Semantic.Success.RecoverRow`);
- the row of the program `alicebob` at its lowering (`Semantic.Top.TopSemantic`): the parsed program
  lowers, in the program's gadget table, to Gidney2025's top command around the lowered
  `abApproxModexp` (`ab_top_lower`), and the row holds for the lowered program under Assumption 2, the
  margin of the instance and trace preservation of the lowered program
  (`ab_top_semantic_of_assumption2`);
- the paper's RSA-2048 point: the kernel-checked witness of its residue system
  (`FormalRV.Shor.Witness.RSA2048ResidueAB`, generated), the parsed `requires` of `alicebob` at the
  point (`Semantic.Validation.PointRequires`), the margin and the success mass under Assumption 2
  alone (`Semantic.Validation.PointSuccess`), and the row at the point under Assumption 2
  (`Semantic.Validation.PointTopE2E`, `point_top_semantic_e2e`);
- trace preservation of the lowered program from the admission of the source: every gadget of the
  program meets its footprint contract, the program is admitted under its `requires`, and an
  admitted source executes (`Semantic.Admission.TracePres`: `ab_tracePres`, `ab_top_semantic_e2e`);
- the measurement-level stage `AliceBob.qppm`: it is the pass chain's compilation of the source
  (`Semantic.Compilation.ArtifactIsTheCompilation`, by kernel reduction), it meets the row's
  specification within its synthesis and logical error (`Semantic.Compilation.EndToEnd`,
  `Semantic.Compilation.PrintedSpec`), and under independent stochastic faults its printed `success`
  and `shots` lines hold (`Semantic.Compilation.PrintedSuccess`);
- the fault budget of a run at the paper's rates (`Semantic.Compilation.StochasticSuccess`) and the
  bound at the paper's point: every realisation of the artifact whose fault budget is at most
  0.1851 gives the good pair with probability at least 0.1038 a run under Assumption 2, so at most
  9.64 runs are expected (`Semantic.Validation.PointFault`: `success_at_point`,
  `expected_runs_at_point`);
- the LDPC-cat chip's source and measurement-level stage, `AliceBobLdpc.prog` and
  `AliceBobLdpc.qppm`: they hold the gadgets, the program, the printed row and the noise
  specification of `AliceBob.prog` and `AliceBob.qppm`, so the statements above are statements
  about them (`Semantic.Compilation.LdpcStage`); the fault budget of a run of that chip's listing
  at the paper's rates, a cycle of every block in each microsecond, is at most 1.7049, which gives
  the good pair with probability at least 0.0227 a run and at most 44.06 expected runs
  (`ldpc_budget`, `ldpc_success_at_point`, `ldpc_expected_runs_at_point`); by the rounds the
  listing runs, at most 1.0795, at least 0.0424 and at most 23.59 (`ldpc_budget_rounds`,
  `ldpc_success_at_point_rounds`);
- the cat-form stages from which both chips' encoded stages are lowered, `AliceBobCat.qppm` and
  `AliceBobLdpcCat.qppm`: their sources are `AliceBob.prog`, and each gadget body and the program body
  is the pass chain's compilation of the source under the Toffoli form `.andOpen`, by kernel reduction
  (`Semantic.Compilation.CatStage`: `cat_gadgets_are_the_compilation`,
  `cat_program_is_the_compilation`, `ldpc_cat_gadgets_are_the_compilation`,
  `ldpc_cat_program_is_the_compilation`);
- every Toffoli of the program has a clean target: the contracts of the clean-target judgment for
  every gadget and for the program body (`Semantic.Clean`, `abProgram_clean`), so on the inputs the
  row's `assumes` admits, every Toffoli of every execution of the source finds its target at `0`
  (`source_ccx_clean`), and both cat-form stages meet the row's specification under the hypotheses of
  `artifact_meets_spec_e2e` (`Semantic.Compilation.CatEndToEnd`: `cat_artifact_meets_spec_e2e`,
  `ldpc_cat_artifact_meets_spec_e2e`);
- the cat-form stages under located and independent stochastic faults: they meet their printed
  specification (`Semantic.Compilation.CatPrintedSpec`: `cat_artifact_meets_printed_spec`) and their
  printed `success` and `shots` lines (`Semantic.Compilation.CatPrintedSuccess`:
  `cat_success_probability_fault`, `cat_success_probability_requests`, `cat_expected_runs_printed`);
  with the cat stage's counts the budget of a run is at most 0.1851 on the repetition-cat chip
  (`cat_budget`), 1.7059 on the LDPC-cat chip (`ldpc_cat_budget`) and 1.0804 by its listing's rounds
  (`ldpc_cat_budget_rounds`), so at the paper's point a run gives the good pair with probability at
  least 0.1038, 0.0227 and 0.0424 under Assumption 2 (`Semantic.Validation.CatPointFault`:
  `cat_success_at_point`, `ldpc_cat_success_at_point`, `ldpc_cat_success_at_point_rounds`, and the
  printed forms), at most 9.64, 44.06 and 23.59 expected runs.

Not proved: the locations the budgets count are stated inputs; no Lean module reads an encoded stage
or a listing (`FormalRV/Audit/AliceBob/Semantic/README.md`).

Build with `lake build FormalRV.Targets.AliceBob`.
-/
