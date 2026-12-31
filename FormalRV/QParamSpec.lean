-- One syntax: `FormalRV/QParamSpec/Parser.lean` is the only concrete syntax for `Circ`, and it
-- targets `Circ` directly — no surface AST, no elaboration step, no second grammar.  The declared
-- width, the declared classical width and the call-site map are parsed and checked by
-- `Parser.lean` §7, and `measure q` makes `Circ.classicalOK` true by construction.
--
-- `Core.Normalise` holds `normE` and its soundness; `Core.PlacementLimit` shows by compiled facts
-- how many of the `hsep`/`hdim` side conditions a declared layout removes (19 of 68).
import FormalRV.QParamSpec.Core.Normalise
import FormalRV.QParamSpec.Core.PlacementLimit
-- `Core.Ledger`: the one structural traversal of an elaborated `Circ`, derived from a unit and a
-- binary compose.
import FormalRV.QParamSpec.Core.Ledger
import FormalRV.QParamSpec.Oracles
import FormalRV.QParamSpec.Programs
import FormalRV.QParamSpec.Show
import FormalRV.QParamSpec.GadgetLibrary
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.ParserCheck
-- The `.prog` files are the source.  `FormalRV.QParamSpec.Programs.<p>` is the parse of its
-- `.prog` file (`prog_def`, `FormalRV/QParamSpec/FromProg.lean`), not a term compared to it;
-- `ProgramsQ` checks every `gadget` block against its canonical library entry.
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.ProgramsQ
-- The check for `resolveProgPath`: a repository-root path and the `Exercise/` path resolve
-- to the same program.
import FormalRV.QParamSpec.PathResolveCheck
-- The lowering domain (`lower_*`, `toBaseCom_isSome_of_comReady_ctrlFree`), the cost walk's
-- totality (`cost_is_total_on_lowerable`), and the `GadgetSpec` record of the five specs, so a
-- missing W/S/A/R/N line is a type error.
import FormalRV.QParamSpec.LoweringDomain
import FormalRV.QParamSpec.Norm
import FormalRV.QParamSpec.Cost.CostEnvCongr
-- The placement map of a gadget call is part of its meaning.
import FormalRV.QParamSpec.Placement
-- The record band's wire list and the core's band projector on it.
import FormalRV.QParamSpec.QParam.QParamBridge
-- The evaluator steps and popcount for parsed spec expressions, shared by DJ and Grover.
import FormalRV.QParamSpec.QParam.QParamEval
-- `specLayeringOK` — the `R_depth` half of the `resource` column — and the `resourceIsFullyMeant`
-- gate that keeps unbacked keys out of shipped files.
import FormalRV.QParamSpec.QParam.QParamLayering
-- The structural rules of the resource judgment — the Hoare-sequence analogue and its companions,
-- stated once over arbitrary circuits and blocks — and the rule of consequence.
import FormalRV.QParamSpec.QParam.QParamCompose
import FormalRV.QParamSpec.Triple.SpecTripleConseq
-- The canonical proof path.  `BasisRail` states `Circ → elabAt → toBaseCom → c_eval` once: one
-- rule (`c_eval_pure_of_basis_action`) with a two-line corollary per gate, plus the one way to
-- read a `define` (a `rfl` lookup pin, because `simp` cannot reduce a `String` `==`).
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.Basis.AncillaFreshness
-- The sequence rule for a basis-writer middle, which `weakenPost`+`seqBlind` cannot chain (every
-- arithmetic middle is a writer), and the call-frame rules.
import FormalRV.QParamSpec.Triple.SpecTripleSeqBasisWriter
import FormalRV.QParamSpec.Triple.SpecTripleCallFrame
-- The locality rail the call rule's `hloc`/`hW` go through: `gIn` (the union-of-intervals window),
--   its family combinators, the `gateCom (ascGate …) = foldl …` bridge between the two shapes a
--   lowered loop is written in, and `CellStep.ofRow` (the call rule with the window fixed to the
--   callee's own cells).  `CallFrameTwoWindow`: `CellStep.ofCall` with a read window and a write
--   window (`CellStep.ofCallRW`); `V := W` is the one-window rule.
import FormalRV.QParamSpec.GateLocality
import FormalRV.QParamSpec.CallFrameTwoWindow
-- The measuring twin of the call rail: `MxStep` (+ `.seq`/`.pureSeq`/`.ofMxLC`),
--   `specTriple_of_mxStep` and `specTriple_meets_mx`.  Every `CellStep` rule needs
--   `IsPairChannel`, which a `Com.meas` is not; this is what composes a measuring callee.
import FormalRV.QParamSpec.Triple.SpecTripleMeasFrame
-- Canonical state-predicate rules and retained prepared/measurement compatibility helpers.
import FormalRV.QParamSpec.Hoare
import FormalRV.QParamSpec.Hoare.Tactics
import FormalRV.QParamSpec.Hoare.Within
import FormalRV.QParamSpec.Hoare.PreparedComposition
-- States as sums of kets, the tactic that steps through a program of known size, and a proof as
--   data for a reader (the Python package).
import FormalRV.QParamSpec.Hoare.KetProgram
import FormalRV.QParamSpec.Hoare.Derivation
-- The writer rail for strided bands `q[lo, hi : s)`; `Rail` §9b is contiguous-only, and
--   `Gidney2025.prog` lays out read/target/carry per bit, so a value lives on `3k+1`.
import FormalRV.QParamSpec.Basis.StridedBand
-- The `| none =>` arm met on a basis state: `forgetRest_pure` says the marginal of a basis state
--   is a basis state, and `forgetRest_pure_congr` is the arm itself.  `c_eval_rz_pure` states
--   `specTriple`'s phase-blindness constructively: a diagonal gate fixes `|f⟩⟨f|`.
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.QParamSpec.Basis.BandProjBasis
-- The measuring-callee composition primitives (`MxLC`, `MxLC_seq'`, `bandMix`, `Frames`), on
--   the rail so a chain may cite them without importing an example.
import FormalRV.QParamSpec.Basis.MeasChainBasis
-- The same arm for a measuring block.  `MxLC`'s right-hand side is `bandMix`, a normalised
--   `2^k`-fold mixture over the record band's outcomes, so no measuring block meets a full density
--   equality.  `forgetRest_bandMix` collapses it, and `MxLC_satisfiesKetStab` turns any proved
--   `MxLC` row into `specTriple`'s `| none =>` arm with no branch enumeration.  It differs from
--   `Basis/RecordMixture.forgetRest_branchSum`, which takes unit-weight branches and returns
--   `bs.length • marginal`; `bandMix` carries its own `1/2`s.
import FormalRV.QParamSpec.Basis.ForgetMix
-- The arithmetic rows of the corpus (`FormalRV/Arithmetic/Corpus/`).  `CorpusArithCuccaro`
-- discharges `FormalRV/Arithmetic/Cuccaro/cuccaro.prog`'s `ccAdder` row through `BasisRail` §12c:
-- the parse is `cuccaro_n_bit_adder_full` and the row quotes `cuccaro_adder_correct_full`.
import FormalRV.Arithmetic.Corpus.CorpusArithCuccaro
-- `FormalRV/Arithmetic/RippleCarryAdder/gidney.prog`'s `gidFinalCxCascade` row, on the stride-3
-- layout.  The other three Gidney
--   cascades are not here: their recursion has a special case at `1` that costs one `Gate.I`
--   against the uniform fold `unrollAsc` produces, so they need an `applyNat`-level bridge.
import FormalRV.Arithmetic.Corpus.CorpusArithGidney
-- `FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog`'s two read-register preparations, lowered;
-- each bridge to `BasisRail` §12b′'s `ascGate` is an induction whose step is `rfl`.
import FormalRV.Arithmetic.Corpus.CorpusArithModularAdder
-- The `resource` columns of the arithmetic corpus.
import FormalRV.Arithmetic.Corpus.CorpusArithResource
import FormalRV.Arithmetic.Corpus.CorpusArithResourceB
import FormalRV.Arithmetic.Corpus.CorpusArithResourceModAdd
import FormalRV.Arithmetic.Corpus.CorpusArithResourceModAddChain
import FormalRV.Arithmetic.Corpus.CorpusArithResourceBabbushQROM
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaroChain
import FormalRV.Arithmetic.Corpus.CorpusArithResourceModMultStep
import FormalRV.Arithmetic.Corpus.CorpusArithResourcePhaseup
import FormalRV.Arithmetic.Corpus.CorpusArithResourceSmall
import FormalRV.Arithmetic.Corpus.CorpusArithResourceMeasProgram
import FormalRV.Arithmetic.Corpus.CorpusArithResourceMeasSqrt
import FormalRV.Arithmetic.Corpus.CorpusArithResourceTransport
import FormalRV.Arithmetic.Corpus.CorpusArithResourceWindowed
import FormalRV.Arithmetic.Corpus.CorpusArithResourceMeasParam
import FormalRV.Arithmetic.Corpus.CorpusArithModMult
-- The cost rule for a loop whose cell is a call. `CostCallLoop` states `cost_call_forRange_sum`
-- with `hcell` at the cell's own environment, the shape every `<g>_cost` lemma has;
-- `CorpusArithResourceModMultFold` uses it.
import FormalRV.QParamSpec.Cost.CostCallLoop
-- The self-recursion rule, for gadgets with no loop constructor that recurse by calling
-- themselves twice (Phaseup, MeasuredSqrtUnlookup, ulGrayWalk, bqTree and their dependents).
import FormalRV.QParamSpec.Cost.CostSelfRec
import FormalRV.Arithmetic.Corpus.CorpusArithResourceModMultFold
-- The Lean binding of `unarylookup.prog`, priced on the call-cell rail.
import FormalRV.Arithmetic.Corpus.CorpusArithResourceUnaryLookup
import FormalRV.Arithmetic.Corpus.CorpusArithResourceUnaryLookupIter

-- The context-congruence family: `CtxAgreeOff` (agreement outside a finite list, §0–§4f) and
-- `CoversOn` / `specTriple_of_agreeOn` (agreement on a covering list, §5, which a
-- `<block>_correct` at an arbitrary `c : Ctx` needs).
import FormalRV.QParamSpec.QParam.QParamCtxCongr
import FormalRV.QParamSpec.Congr.DefEnvCongr
import FormalRV.QParamSpec.Congr.RenameCongr

-- The semantic **loop** rule.  `QParamCompose` §S/§F gave the semantic column a sequence
-- rule and a frame lemma; the loop form was missing on that column while the resource column has
-- had `SpecCost.unrollAsc`/`unrollAscSum` all along.  That asymmetry is what left every `Loop`
-- gadget of `Gidney2025.prog` unstatable.  Indexed invariant, symbolic trip count, no unrolling.
import FormalRV.QParamSpec.Triple.SpecTripleLoop

-- The fourth congruence — two artifacts whose blocks differ only in columns `specTriple`
-- Does not read (`requires`, `resource`, `outcomes`, `unit`).  The other three transport a whole
-- `SpecBlock`, so none of them composes across `Lookup`/`GE2021`'s `unaryQROMSegCoh`, whose
-- `assumes`/`ensures` agree byte for byte while their `requires` do not.
import FormalRV.QParamSpec.Congr.BlockFieldCongr

/-!
# Aggregator of the spec layer and its corpus proofs

This module imports the `FormalRV/QParamSpec/` library, so that it is in the build closure of
`FormalRV.lean`: the core modules, the parser and program binding (`Parser`, `FromProg`,
`Programs`), the spec triples and their composition rules, the basis rails, the congruence and cost
lemmas, and the `FormalRV/Arithmetic/Corpus/` modules that prove the arithmetic rows of the corpus.
-/

-- The `Shor.prog` program row.  `RowClose` pulls in `ProgramRow`, `ModexpInduction`,
-- `SlEmbedClosure`, `ControlLift` and `WorkBandLinearity`; `ControlMatrixLift` is terminal.

-- The example modules live in FormalRV/Examples/<Example>/ and are registered by
--   `FormalRV/Examples.lean`.  A library root must not import its own examples: the general
--   rail lives in `FormalRV/QParamSpec/Basis/` and is imported by name where it is used.

-- `Grover.prog`'s readiness pin is three fuel short of what it reads as (`comReady` at 12,
-- `isGround` only at 15).  Grover itself is safe — `groverFuel = 32` — and the file proves it.
open FormalRV.QParamSpec.BasisAncillaFreshness
