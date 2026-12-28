import FormalRV.Audit.IonQ.Semantic.Bindings.Source
import FormalRV.Audit.IonQ.Resource.Logical.PaperModel
import FormalRV.Audit.IonQ.Resource.Logical.MeasurementModel
import FormalRV.Audit.IonQ.Resource.Logical.SyndromeCycle
import FormalRV.Audit.IonQ.Resource.Logical.SuccessModel
import FormalRV.Audit.IonQ.Semantic.Success.ApproximateOracle
import FormalRV.Audit.IonQ.Semantic.Success.IdealOracle
import FormalRV.Audit.IonQ.Semantic.Success.PaperPoint
import FormalRV.Audit.IonQ.Semantic.Success.ProgramOracle
import FormalRV.Audit.IonQ.Semantic.Composition.Row
import FormalRV.Audit.IonQ.Semantic.Compilation.MeanSuccess
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ProductC
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.HsG
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ProductCMinus
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.SquareValue
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.SquareSub
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdLeaves
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdFlags
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdCompare
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdStep
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.HalveMod
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ZeroPSwap
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdDivAdd
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdDivStep
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdMulStep
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdGroup
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdRecord
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Parts
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdDivSlot
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdDiv
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdMul
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Lookup
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.PfChain
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.PhaseFix
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.AddMask
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ModParts
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdParts
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Affine
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.AffineAdd
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Live
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ModArith
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.SquareArith
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdArith
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdValue
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdRound
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdSign
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.Model
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.ModelAdd
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.Curve
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.AddValue
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.AddAdmit
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.IntEvent
import FormalRV.Audit.IonQ.Semantic.Failure.Count
import FormalRV.Audit.IonQ.Semantic.Failure.Ops
import FormalRV.Audit.IonQ.Semantic.Failure.SquareOps
import FormalRV.Audit.IonQ.Semantic.Failure.SquareRun
import FormalRV.Audit.IonQ.Semantic.Failure.Fiber
import FormalRV.Audit.IonQ.Semantic.Failure.Window
import FormalRV.Audit.IonQ.Semantic.Failure.WindowCount
import FormalRV.Audit.IonQ.Semantic.Failure.Masks
import FormalRV.Audit.IonQ.Semantic.Failure.Sample
import FormalRV.Audit.IonQ.Semantic.Failure.GcdBad
import FormalRV.Audit.IonQ.Semantic.Failure.GcdCount
import FormalRV.Audit.IonQ.Semantic.Failure.GcdWorst
import FormalRV.Audit.IonQ.Semantic.Failure.Secp

/-!
# Build target `FormalRV.Targets.IonQ`

The audit of Häner, Tripier, Young et al., "Computing 256-bit elliptic curve discrete logarithms in
26 days on a fault-tolerant trapped-ion quantum computer with 20,000 qubits" (arXiv:2609.05625v1):
the parsed logical program `IonQ.prog` (`Semantic/Bindings/Source`) and the paper's own accounting
checked as exact arithmetic: the layers, runtime and footprint of its tables
(`Resource/Logical/PaperModel`), its model of cat-state logical measurements and of cat-state
supply (`Resource/Logical/MeasurementModel`), and the transport of a syndrome-extraction cycle by
the Walking Cat architecture's rule, which does not give the depths the paper prints
(`Resource/Logical/SyndromeCycle`).

The paper's success probability before logical errors is proved as mathematics, from hypotheses
about the oracle alone.  Its bound for an approximate oracle under random masks holds in any finite
setting (`Semantic/Success/ApproximateOracle`).  The ideal double-scalar oracle on registers of any
two widths has the outcome distribution of Shor's algorithm for discrete logarithms, a mixture of
two phase estimations over the group's characters (`Semantic/Success/IdealOracle.prob_dlogOracle`),
and reads a good pair with probability at least Mosca's `((r − 1)/r)·(8/π²)²`
(`Shor/DiscreteLog/TwoRegister.dlog_good_outcome_prob_ge`, from the bound `8/π²` for the two nearest
estimates of a phase, `QPE/QPETwoNearest`).  At the paper's point, registers of 257 and 209 bits on
secp256k1 with every input failing with probability at most `0.03346` over the masks, a good pair
is read with probability at least `0.553` (`Semantic/Success/PaperPoint.paper_oracle_success`); the
first outcome of a good pair determines the character and the second leaves at most `2^48`
candidates for the logarithm.  Its chain of figures after that (logical failure `0.2646`, `40.7 %`,
`63.3 %`, the expected runs) is arithmetic on its stated inputs (`Resource/Logical/SuccessModel`).
The `.prog` → `.qppm`
step is pinned (`Semantic/Compilation`): the Lean mirror of the compiler's inlining of placed calls
runs on this source, checked by the kernel, and keeps its meaning (`Inlined.inlined_gAt`); the
stored `IonQ.qppm` is the verified pass chain's output on the inlined source, each Toffoli through
one plain `|CCZ>` (`ArtifactIsTheCompilation`, one kernel check a gadget); and its `spec` blocks
are the source's, transported by P8 (`SpecText`).

The chain from the source row to the number of runs is in place, with the other audits'
infrastructure, and conditional on named premises.

* **Source row** (`Semantic/Composition`).  The top row of `IonQ.prog` has an `ensures` (the
  exponent window wires end in `|0⟩`) and an `outcomes` clause, `Pr[ iqGood(…) ] ≥
  pGoodNum/pGoodDen`: the readout's records hold a good pair of the two-register algorithm.  The
  program is pinned to its parse and lowers to the flag's flips around the shared window loop
  (`Lower.prog_lower`); the lowered program meets the parsed row (`Row.iq_row`,
  `Row.iq_top_semantic`); the mean over the masks of the probability of a good pair is at least
  `(max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))²` (`Top.iq_top_success`).  The row's bound is a parameter:
  the paper's `0.553` is a mean over the masks and no single run has that bound.
* **Artifact** (`Semantic/Compilation`).  The stored `IonQ.qppm` meets the row within the
  certified synthesis budget (`EndToEnd.artifact_meets_spec_e2e`); it meets its own printed row,
  `within ||Tr_anc(.)||_1 <= E + 2·L` and `Pr[…] ≥ pGoodNum/pGoodDen − E − L`, for every located
  realisation (`PrintedSpec.artifact_meets_printed_spec`); under independent stochastic faults
  `Pr[…] ≥ exp(−Λ)·(pGoodNum/pGoodDen − E)`, the printed `success` line
  (`StochasticSuccess.success_probability_with_faults`).
* **The mean and the runs** (`Compilation/MeanSuccess.ionq_mean_success`).  Over the masks, the
  artifact's records hold a good pair with mean probability at least
  `exp(−Λ)·((max 0 (√… − 2p))² − 1/pGoodDen − E)`; at the paper's figures `0.4066`, so at most
  `2.46` runs (`StochasticSuccess.mean_at_point`, `runs_at_point`).

The premises: for an integer model, the model reads the words of the first
lookup and the runs of each point addition `iqAffineAdd` on words by the reference interpreter
of the authored source, each run zero or ending in a clean word with the model's data and a
coefficient that depends on the tape of outcomes alone (`Compilation/Exact/Contracts.IqContracts`);
the data after exact windows determines the group element (`hcurve`); every pair of scalars has
an inexact window with probability at most `p` over the masks (`hp`; the paper's `p_f`); the
fault budget `Λ` (the paper's own count, no validated listing).  For the model the runs define
(`Compilation/Exact/Model.iqMdl`) the first two are discharged (`Exact/ModelAdd.iq_contracts`,
`Exact/Curve.iq_curve`; `MeanSuccess.ionq_mean_success_runs`, and at the paper's point
`ionq_mean_at_point`), leaving `hp`, `Λ` and facts of the curve.  The admission of the inlined
program is proved, one contract a gadget and the program body from the row's `requires`
(`Compilation/Admission/Top.main_admitCall_of_requires`); from the same contracts, and one
control contract a gadget (`Compilation/Control`), the two callees lower, to commands that preserve
trace, never touch the readout's records and read the exponent window wires as controls
(`Compilation/Callees.iq_windows_ok`); the first lookup computes on words, at every depth,
so the first window is exact (`Compilation/Exact/Lookup.qrom2_computes`,
`Exact/FirstWindow.first_exact`); and every Kraus operator of a lowered point addition is a run
of the interpreter on its own tape (`Descent/Passes/Ground/GroundExec.exec_sound`), the run of
the authored source being the run of its map-inlined form
(`Descent/Passes/MapInline/MapInlineExec.mapInline_exec`), so the windows of the point
additions are exact for a model that reads the runs (`Exact/Addition.add_exact`).  The runs
of the gadgets are described callees first (`Compilation/Run`): so far the release of an AND,
the register cleared by `X` measurements, the measured adder
(`Run/Adder.addNoCarry_run`: the sum on the target, the carries clear, the coefficient
`(√2/2)^(n − 1)`), the measured comparison (`Run/Compare.mbuLT_run`) and the approximate
modular addition (`Run/ModAdd.wrapAdd_run`: the target `wrapVal`, the sign
`(−1)^(o ∧ (carry ⊕ comparison))`), complement and subtraction (`Run/ModSub.complAt_run`,
`subAt_run`) and negation (`Run/ModNeg.negAt_run`, no sign for the paper's modulus); and, on
the words on which no wrap addition leaves a sign, the square-subtract
(`Run/SquareSub.squareSub_run`), the recorded GCD and its inverse
(`Run/GcdRecord.gcdRecord_shaped`, `gcdUnrecord_shaped`) and the modular division and
multiplication that replay it (`Run/GcdDiv.gcdDiv_runs`, `Run/GcdMul.gcdMul_runs`, composed as
parts in consecutive record slots, `Run/Parts`); and the two lookups
(`Run/Lookup.qrom2_run`, `qrom1_run`: `2^e − 1` releases, the table entry at the address added
into the outputs); and the phase repair (`Run/PfChain.pfStep_run`, `pfFinish_run`: the
unary iteration's chain of ANDs; `Run/PhaseFix.phaseFix_run`: the repair, a signed run whose
sign is, by `phaseFix_sign`, the control's and with the five parities of the clearing records
against the tables' entries at the address, the sign the clearings leave, `clearSign_recPar`);
and the masks added to a coordinate (`Run/AddMask.addMask_run`).  Each unsigned call of the
point addition is a part in its slot of records (`Run/Lookup.qrom2_runs`, `qrom1_runs`;
`Run/ModParts`; `Run/GcdParts`), and the point addition is its 23 steps and the phase repair, a
run whose signs cancel (`Run/AffineAdd.affineAdd_run`).  The arithmetic modulo `p` is proved
outside failure sets the modules name: the modular operations (`Run/ModArith`), the
square-subtract (`Run/SquareArith.squareSub_zmod`), the recorded GCD's division and
multiplication (`Run/GcdArith`, `Run/GcdValue`, `Run/GcdRound.gcdDiv_round`, `gcdMul_round`),
and the model admits a window, the chain meeting its conditions and computing the reduced affine
sum, when its integer run is exact and leaves no sign (`Exact/AddValue.iq_addExact`,
`Exact/AddAdmit.iq_admit`), so `hp` is a bound on an event over integers (`Exact/IntEvent.IqIntEx`,
`MeanSuccess.ionq_mean_at_point_int`).  That bound is proved over the paper's masks
(`Failure/Sample.hp_masks`, `Failure/Secp.pf_secp`, `MeanSuccess.ionq_mean_at_point_masks`):
every approximate operation's failing inputs counted, the points spread by the masks, leaving the
recorded GCD's division and multiplication failing on at most the paper's fraction `0.000149304`
of their input pairs (`Failure/WindowCount.QD`, `QM`), the paper's Monte Carlo estimate.  The
GCD's replays are proved too (`Failure/GcdBad`, `Failure/GcdCount.card_QD_le`, `card_QM_le`):
with only the binary GCD's record of `u` left to that fraction (`Failure/GcdCount.RB`), the bound
is `0.03353` and the mean `0.4065` (`Failure/Secp.pf_rec_secp`,
`MeanSuccess.ionq_mean_success_at_point`).  The record's fraction is not zero at the paper's point;
it is at a point that compares whole registers, keeps them as wide as the record's worst case,
runs `2n` steps and swaps zero and `p` in the replays' first `n` steps
(`Failure/GcdWorst.rb_worst`; the point of `FormalRV.Targets.IonQFixed`).  Nothing of the paper's
architecture is certified: its
codes, cat-state measurements, Clifford frames, frame clearing and factory have no installed
`.qec` or `.sysprog` stage.  `Semantic/README.md` lists the links of the chain and their
premises.

Build with `LEAN_NUM_THREADS=2 lake build FormalRV.Targets.IonQ`.
-/
