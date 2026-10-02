/-
  Exercise — THE OWNER'S ALGORITHM SUITE (2026-08-14).

  Five parametric algorithms justifying, end to end, the four design decisions of this project:
    the LANGUAGE SYNTAX      (`Circ` — parametric circuits with loops, calls, control, measurement)
    the UNIQUE PROOF PATH    (`elab = Circ.instantiate` ⟶ `lower = Circ.toBaseCom` ⟶ target semantics)
    the UNIQUE SEMANTICS     (`c_eval` / `uc_eval` through the one extractor — no rails)
    the UNIQUE SPEC NORM     (`W/S/A/R/N` — `FormalRV/QParamSpec/SPECS.md`, format from `FormalRV/QParam/SPEC_NORM.md`)

  A SEPARATE library on purpose: it imports `FormalRV`, never the reverse, and nothing in the
  project tree may depend on it.  In `defaultTargets` on purpose — an unbuilt suite protects nothing.

  | # | file | algorithm |
  |---|---|---|
  | 1 | `FormalRV/QParamSpec/DJ.lean`       | Deutsch–Jozsa, parametric `n`, oracle as a gadget parameter |
  | 2 | `FormalRV/QParamSpec/Grover.lean`   | Grover, one-solution oracle, parametric `n` and iteration count |
  | 3 | `FormalRV/QParamSpec/MeasAdder.lean`| Gidney's measurement-based-uncomputation adder (GE2021 §measurement) |
  | 4 | `FormalRV/QParamSpec/Lookup.lean`   | the windowed table lookup (QROM) of GE2021 |
  | 5 | `FormalRV/QParamSpec/Shor.lean`     | vanilla Shor, assembled from 1–4's machinery |

  Specs: `FormalRV/QParamSpec/SPECS.md` (one spec, one place — the Lean files CITE, never restate).
  Tutorial: `FormalRV/QParamSpec/TUTORIAL.tex` (the mathematics, for owner review).
-/
-- ★★★★★★ ONE SYNTAX.  `FormalRV/QParamSpec/Parser.lean` is the ONLY concrete syntax for `Circ`, and it
-- targets `Circ` DIRECTLY — no surface AST, no elaboration step, no second grammar.
--
-- ⚠⚠ WHAT WAS DELETED, AND WHY.  `FormalRV/QParamSpec/Core/Syntax.lean` defined `SCirc`, a SECOND surface
-- AST, with `Core/Elab.lean` elaborating it into `Circ`; `Core/{Smoke,Programs2,Programs3,WF,
-- WFDemo}.lean` were its harness, and `Core/{Typed,Linear}.lean` were two FURTHER prototype
-- syntaxes (`Fin`-indexed widths; linear qubit resources).  Four syntax definitions for one
-- language, none of which any `.prog` file could be written in — the shape
-- `one-canonical-proof-path-no-second-rail` forbids, at the syntax level.  All nine modules are
-- deleted.  Their FINDINGS are kept where findings belong: `FormalRV/QParamSpec/LANGUAGE.md` §6 (`Fin`
-- launders range errors into aliasing; linearity dissolves aliasing and gives nothing for
-- cleanliness), and the two compiled refutations below.  Their MECHANISMS are superseded — the
-- declared width, the declared classical width and the call-site map are now parsed and checked
-- by `FormalRV/QParamSpec/Parser.lean` §7, and `measure q` makes `Circ.classicalOK` true by construction
-- rather than by a check.
--
-- 2026-08-16, LANE PLACEMENT: the COMPILED REFUTATION of the recorded plan for removing the 68
-- hsep/hdim side conditions, and the honest measurement of what the declared layout DOES buy
-- (19 of 68, not 62).  `normE` and its soundness are all that survives of `Core/Syntax.lean`.
import FormalRV.QParamSpec.Core.Normalise
import FormalRV.QParamSpec.Core.PlacementLimit
import FormalRV.QParamSpec.Core.DeclaredLayout
-- 2026-08-14, LANE DECIDE: LEVEL 2 (registers + affine strided layouts) evaluated by CENSUS, not
-- by assertion.  `WireCensus` walks every wire expression of the five programs and their gadget
-- closures and `#guard`s the classification (exactly ONE is not affine).  `Disjoint` is the
-- decision procedure that census licenses.
import FormalRV.QParamSpec.Core.WireCensus
import FormalRV.QParamSpec.Core.Disjoint
-- 2026-08-16, LANE LEDGER: THE ONE STRUCTURAL TRAVERSAL of an elaborated `Circ`.  Eight columns
-- across five files had each re-inducted the same `skip`/`⨾`/`unrollAsc` fold; `Core.Ledger`
-- derives the walk ONCE from a unit and a binary compose.
import FormalRV.QParamSpec.Core.Ledger
import FormalRV.QParamSpec.Oracles
import FormalRV.QParamSpec.Programs
import FormalRV.QParamSpec.Show
import FormalRV.QParamSpec.GadgetLibrary
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.ParserCheck
-- ★★★★★★ THE `.prog` FILES ARE THE SOURCE.  `FormalRV.QParamSpec.Programs.<p>` IS the parse of
-- `Exercise/programs/<P>.prog` (`prog_def`, `FormalRV/QParamSpec/FromProg.lean`) — not a term compared to it.
-- `FormalRV/QParamSpec/ProgramsQ.lean` §2 does the other half: every `gadget` block equals its canonical
-- library entry, so the WHOLE file is the source rather than only its `program:` section.
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.ProgramsQ
-- ★★★ 2026-08-21: the control for `FromProg.resolveProgPath`.  A `.prog` may now live ANYWHERE in
-- the repo, not only under `Exercise/` — that hardcoded prefix, and nothing else, was what confined
-- every source-bound program to one directory.  IMPORTED HERE ON PURPOSE: a control outside the
-- build proves nothing, and this one discriminates in both directions (new path resolves, legacy
-- path still resolves, and a `rfl` says they are the SAME program).
import FormalRV.QParamSpec.PathResolveCheck
-- 2026-08-14, LANE SPEC: the five specs as LEAN RECORDS (`GadgetSpec`), so a missing W/S/A/R/N line
-- is a TYPE ERROR rather than an invisible omission.
--
-- ⚠ THESE IMPORTS WERE MISSING, AND THAT WAS THE DEFECT.  Until this line existed, no
-- `FormalRV.QParamSpec.*` olean was ever produced: `FormalRV.QParamSpec.lean` imported none of them and the lakefile
-- declares no glob, so the entire spec column was a CLOSED, UNCOMPILED ISLAND.  Every
-- "builds green / `#verify_clean` ACCEPTS" claim recorded about those six files was a claim about a
-- build that never ran.  This is the same failure class as the untracked artifact — an obligation
-- that cannot be checked is not an obligation — in its build-visibility form.
--
-- Adding them is EXPECTED to redden this target until the specs actually compile.  That is the
-- point: a red build that tells the truth beats a green one that certifies nothing.
-- ⚠★★★★★★ 2026-08-21 — SPLIT OUT OF `Norm.lean`, WHICH WAS 76% NOT-A-SPEC-RECORD.  The lowering
-- domain (`lower_*`, `toBaseCom_isSome_of_comReady_ctrlFree`) and the cost walk's totality
-- (`cost_is_total_on_lowerable`, commit 4b20b4d6) are L2's CANONICAL PATH and must survive the
-- deletion of the outdated `GadgetSpec` record.  Imported by `Norm.lean`, so no lane changed.
import FormalRV.QParamSpec.LoweringDomain
import FormalRV.QParamSpec.Norm
import FormalRV.QParamSpec.CostEnvCongr
-- ⚠⚠⚠ ADDED 2026-08-25.  `Grover.prog` COUNTED ITS `CZ` AS ONE GATE AND SIX ROWS CARRIED IT.
-- The parse pins in here are the anti-drift guard: if anyone puts `clifford: 1` back, they go RED.
import FormalRV.QParamSpec.Placement
-- ★★★★★ `grover_A` DISCHARGED — Grover is 5 of 6.  Separate module because it is a full
-- transport calculus (`PZ`/`KZ`) over the lowering, not an addition to Grover.lean's columns.
-- ★★★★★ `BandSpan` PROVED — Grover's L1 loses its last hypothesis.
-- ★★★ `grover_S` levels: L2 (state ⟶ amplitudes) and the record-band read-off.  L1 is
-- `GroverIterate` (unconditional via `GroverBandSpan`), L3 is `GroverClosedForm`.
-- ★★★★★★ `grover_S` DISCHARGED — Grover is 5 of 6.  Only `grover_R_count_symbolic` remains, and
-- `Grover.lean` §8 keeps that deliberately FALSE at `rknown := []`.
-- ★ MeasAdder's two obligation columns.  These were written, compiled and left UNTRACKED in
-- `.refactor/`, so `lake build Exercise` covered NONE of them and the exercise read as 0 of 10.
-- Wiring them in is what makes their four discharged hypotheses part of the suite's green.
-- ★★★★★ `measAdder_R_depth` DISCHARGED — MeasAdder is 5 of 10.
-- ★★★★★★ `hS`’s QUANTUM half CLOSED — `measAdder_hS_of_classical` reduces the last hard
-- MeasAdder obligation to a bit-function statement.
-- ★★★★★★ `measAdder_classical_S` DISCHARGED — and with it `hS`, `hNmoves` and `A`'s per-branch
-- half `A1`.  MeasAdder is 9 of 10; only `measAdder_A`'s SECOND conjunct `A2` (the
-- outcome-averaged channel clause, ∀ ρ) is still an open hypothesis.
-- ★★★ 2026-08-29 — the DATA MAPS at a base.  `Gidney2025.prog` writes five step gadgets under
--   `@ shift(off)`, and `toBaseCom` moves every QUANTUM wire while deliberately leaving the RECORD
--   index alone.  The circuit side is already offset-ready (`fpCell dim off k`, `ncCell dim off …`,
--   `MxLC_revLoop` generic over the cell); the maps were not, because `vFwd`/`vCas`/`vRevSeg` are
--   built from `cxA 2 3` and friends with ABSOLUTE indices.  `shiftMap` is that half.
-- ★★★★★★ `measAdder_A2` DISCHARGED — the outcome-averaged channel clause, ∀ ρ, no precondition —
-- and with it `measAdder_A` and `measAdderSpecProved : GadgetSpec`, an INHABITED record.
-- MeasAdder is 10 of 10.  Separate module because it is a second transport calculus over the
-- lowering (`CZc` creates the zero at the release cell, `GroverAncilla`'s `PZ`/`KZ` carries it
-- through the tail), not an addition to any existing MeasAdder column.
-- ★★★★★ Lookup's STRUCTURAL, N and A-from-S column.  `segCall_OKb` is an induction on the
-- `unaryQROMSegCoh` RECURSION (not a `#guard`), and off it: `lowers` and `loopsLive` ∀-parametric,
-- `lookup_N` CLOSED, and `A_holds` reduced to `S_holds`.  Four of `LookupObligations`' SEVEN
-- fields; `S_holds`, `R_holds`, `R_depth_holds` remain.
-- ★★★★★★ `lookup_R_count_holds` — `R_holds` DISCHARGED ∀ `d`, ∀ `tbl`, ∀ `W`, ∀ layout.  FIVE of
-- `LookupObligations`' SEVEN fields; `S_holds` and `R_depth_holds` remain.
-- ⚠⚠★★★★★★ 2026-08-20 — `S_holds` WAS A **FALSE** CLAUSE AND IS NOW A CORRECT, OPEN ONE.  It read
-- `lookupS` (the rank-one coherent load) and was PROVED UNINHABITED at `(1, demoTbl)`
-- (`lookupS_holds_is_refuted_at_demoTbl`): Gidney's X-basis release performs `2^d − 1`
-- measurements and `Circ` keeps records and qubits in ONE index space, so the output is rank ≥ 2
-- on the record band and NO LAYOUT REPAIRS IT.  Every consequence drawn under it — including
-- `A_holds` — was therefore VACUOUS.  The field now carries `lookupS_recorded` (`Lookup.lean`
-- §4-bis), the same rank-one `outVec` summed over the `2^(2^d−1)` record patterns at uniform
-- weight.  ⚠ UNPROVED at every point, and NOT vacuous: `lookupS_recorded_fails_at_the_old_lowering`
-- refutes it of the superseded Z-basis release at `d = 1`.  Lookup is the one lane whose
-- `costSym ∘ pevalAt` is NOT an `rfl` — the gadget recurses, so this file carries an induction on
-- the recursion and a convergence algebra (`Reach`) for `Circ.pevalAt`.
-- ⚠ ADDED 2026-08-21.  Both files were GREEN but DEAD: they built as standalone targets and
-- were never in the root graph, so `lake build Exercise` never covered them.
import FormalRV.QParamSpec.QParamBridge
-- ⚠ ADDED 2026-08-21.  The evaluator arms + popcount, shared by DJ and Grover — one home, so a
-- second lane does not grow a second evaluator.
import FormalRV.QParamSpec.QParamEval
-- ⚠ ADDED 2026-08-21.  The SECOND parsed obligation column, and the FIRST on the resource rail:
-- until `FormalRV/Examples/Grover/GroverLegacy.prog` carried a `resource` line, `Meaning.specCostOK` had no
-- consumer anywhere in the tree, and Grover's R column was VACUOUSLY TRUE (`∀ (k,v) ∈ []`).
-- ⚠ ADDED 2026-08-21.  `specLayeringOK` — the `R_depth` half of the `resource` column, and the
-- `resourceIsFullyMeant` gate that keeps the three unbacked keys out of shipped files.
import FormalRV.QParamSpec.QParamLayering
-- ⚠ ADDED 2026-08-21.  THE GADGETS' OWN SPECS, and the program's `resource` column PROVED FROM
-- THEM.  Until this file `GroverLegacy.prog` carried ONE spec block, so the three gadgets it DEFINES had
-- no obligation at all and the program's cost was an unexplained closed form.
-- ⚠ ADDED 2026-08-21.  MeasAdder's `R_count` + `R_depth` as parses.  Its declaration line used
-- `3·n` (U+00B7), which the SPEC grammar cannot read — so `qWidth` was `none` and `Ctx.rbase`
-- silently defaulted to 0.  Fixed at source; `every_lane_qWidth_parses` is the gate.
-- ⚠ ADDED 2026-08-21.  ALL ELEVEN MeasAdder gadgets' `resource` columns as parses, plus the
-- FOUR-LEVEL composition: first+interiors -> forwardProp -> forward -> addMeasured, and the
-- program's column IS the top gadget's at `cb := 3n` (`program_cost_is_the_top_gadget`, `rfl`).
-- ⚠ ADDED 2026-08-21.  THE STRUCTURAL RULES of the resource judgment — the Hoare-sequence
-- analogue and friends, stated ONCE over arbitrary circuits and blocks.  Owner: "there should be
-- Meta rule ... such that these rule apply to all Scenario, and the prover doesn't need to invent
-- a new theorem just for one specific case."
import FormalRV.QParamSpec.QParamCompose
import FormalRV.QParamSpec.SpecTripleConseq
-- ★★★★★★ ADDED 2026-08-22.  THE CANONICAL PROOF PATH, and the corpus rows proved along it.
-- `BasisRail` states `Circ → elabAt → toBaseCom → c_eval` ONCE: one rule
-- (`c_eval_pure_of_basis_action`) with a two-line corollary per gate, plus the ONE way to read a
-- `define` (a `rfl` lookup pin, because `simp` cannot reduce a `String` `==`).
-- ⚠ `CorpusPrimer` was NOT imported anywhere until today — it built only because scratch files
-- imported it, which is exactly `a-green-module-can-be-dead-only-a-consumer-reveals-it`.
import FormalRV.QParamSpec.Basis.Rail
-- ★★★★★★★★ ADDED 2026-09-01.  THE SEQUENCE RULE FOR A BASIS-WRITER MIDDLE — `weakenPost`+`seqBlind`
-- chains NO adjacent pair in the corpus (every arithmetic middle is a writer; `hblind` is not
-- dischargeable for a unitary C2).  Pair-channel side condition, two delete-the-hypothesis controls.
import FormalRV.QParamSpec.SpecTripleSeqBasisWriter
import FormalRV.QParamSpec.SpecTripleCallFrame
-- ★★★★★★ 2026-09-03 — THE LOCALITY RAIL the call rule's `hloc`/`hW` go through: `gIn` (the
--   union-of-intervals window), its family combinators (`ascGate`/`downGate`/the three levels),
--   the `gateCom (ascGate …) = foldl …` bridge between the two shapes a lowered loop is written
--   in, and `CellStep.ofRow` (the call rule with the window FIXED to the callee's own cells).
--   `gIn`/`ofGIn`/`gWithin_shift` were EXAMPLE-NAMED in `Audit/Vanilla/ChainModMulMCP.lean` §1;
--   they are general, so they moved here and that file now imports them.
import FormalRV.QParamSpec.GateLocality
import FormalRV.QParamSpec.CallFrameTwoWindow
-- ★ the MEASURING twin of the call rail: `MxStep` (+ `.seq`/`.pureSeq`/`.ofMxLC`),
--   `specTriple_of_mxStep` and `specTriple_meets_mx`.  Every `CellStep` rule needs
--   `IsPairChannel`, which a `Com.meas` is not; this is what composes a measuring callee.
import FormalRV.QParamSpec.SpecTripleMeasFrame
-- Canonical state-predicate rules and retained prepared/measurement compatibility helpers.
import FormalRV.QParamSpec.Hoare
import FormalRV.QParamSpec.Hoare.PreparedComposition
-- ★★★ 2026-08-28 — the writer rail for `q[lo, hi : s)`.  `Rail` §9b is contiguous-only, and
--   ELEVEN of the corpus's 27 open rows state their bands at STRIDE THREE (`Gidney2025.prog`
--   lays out read/target/carry per bit, so a value lives on `target_idx k = 3k+1`).  Nothing
--   below `Band.wires` was band-specific, so this is an instantiation, not a second rail.
import FormalRV.QParamSpec.Basis.StridedBand
-- ★★★ 2026-08-29 — the `| none =>` ARM, MET ON A BASIS STATE.  `satisfiesKetStab` had exactly two
--   producers: `_of_eq` (a FULL density equality, which no measuring block has) and Lookup's
--   branch-list driver (a MIXTURE).  Neither serves the commonest remaining shape — BOTH sides
--   basis states differing only on wires the `ensures` never names.  ★ `forgetRest_pure` says the
--   marginal of a basis state IS a basis state; `forgetRest_pure_congr` is the arm itself.
--   ⚠ `c_eval_rz_pure` states `specTriple`'s PHASE-BLINDNESS constructively: a diagonal gate fixes
--   `|f⟩⟨f|`, and `unit_smul_pure` is why a `(-1)^…` in an `ensures` cannot be seen by the row.
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.QParamSpec.Basis.BandProjBasis
-- ★ the measuring primitives, moved DOWN out of `Examples/MeasAdder` so a chain may cite them
--   (the rail may not import Examples: layering is one-way).
import FormalRV.QParamSpec.Basis.MeasChainBasis
-- ★ `CellStep.ofCall` with a READ window and a WRITE window; `V := W` recovers the shipped
--   rule verbatim, pinned by `@CellStep.ofCall = @CellStep.ofCall_via_ofCallRW := rfl`.
-- ★★★★★★ 2026-09-04 — THE MEASURING-CALLEE COMPOSITION PRIMITIVES, EXTRACTED DOWNWARD.
--   Every canonical composition rule of `SpecTripleCallFrame.lean` takes `hpair : IsPairChannel`,
--   and a pair channel maps a coherence to a coherence while a MEASUREMENT maps it to a MIXTURE.
--   `MxLC` / `MxLC_seq'` — what a measuring callee DOES satisfy — plus `bandMix`, `Frames`, the two
--   pushes and `specTriple_of_writer_support` were stuck inside `Examples/MeasAdder/`, so
--   `Basis/MxLCFold.lean` and `Basis/ForgetMix.lean` had to import `Examples.MeasAdder.Proof` — an
--   UPWARD edge out of the rail.  They are MOVED here (one definition each; the old addresses are
--   `export` aliases), and both of those files now import only rail modules.
-- ★★★★ 2026-08-29 — …AND THE SAME ARM FOR A **MEASURING** BLOCK.  `MxLC`'s right-hand side is
--   `bandMix`, a normalised `2^k`-fold mixture over the record band's outcomes — which is exactly
--   why no measuring block can meet a full density equality.  `forgetRest_bandMix` collapses it:
--   both halves of every step agree off the band, the `1/2`s pair off, and the marginal of the
--   MIXTURE is the marginal of the CORE.  ⇒ `MxLC_satisfiesKetStab` turns any proved `MxLC` row
--   into `specTriple`'s `| none =>` arm with no branch enumeration.
--   ⚠ NOT a duplicate of `Lookup/ListDriver.forgetRest_branchSum`: that one takes UNIT-weight
--   branches and returns `bs.length • marginal`; `bandMix` carries its own `1/2`s.
import FormalRV.QParamSpec.Basis.ForgetMix
-- ★★★★★ ADDED 2026-08-23.  `DJ`, bound at last — and its §2 is a MEASUREMENT, not a proof:
-- the corpus program and the shipped `programs/DJLegacy.prog` have CHARACTER-IDENTICAL bodies and are
-- still not the same term, because the header puts the record base at `n + 1` where the shipped
-- one has `rec + n`.  Imported so the module cannot go green-and-dead.
-- ⚠ ADDED 2026-08-22.  MeasAdder's 13 spec blocks, bound and pinned.  SPEC half only — its
-- `prog_env` is blocked by a REAL disagreement about where records are based (see the file).
-- ★★★ 2026-08-29 — the reverse sweep's two cells AT A BASE.  Tracing `MxLC_ncTail` down shows the
--   base-zero assumption bottoms out in exactly TWO per-cell lemmas; everything else was already
--   offset-ready.  So the `@ shift(off)` step gadgets need NO permutation-conjugation transport.
-- ★★★★★ ADDED 2026-08-22.  Shor: 25 gadgets + all 26 spec blocks, program half INCLUDED.
-- Unblocked by the `Parser.lean` requires/define fix in the same session.
import FormalRV.Audit.Vanilla.Semantic.Composition.Proof
-- ★★★★★★ ADDED 2026-08-23.  THE FIRST `FormalRV/Arithmetic/` `.prog` BOUND TO LEAN.
-- `Adder/cuccaro.prog`'s `ccAdder` row, discharged through `BasisRail` §12c — the parse IS
-- `cuccaro_n_bit_adder_full` and the row quotes `cuccaro_adder_correct_full`, proving no
-- arithmetic.  ⚠ Without this import the module is GREEN AND DEAD: nothing would build it, and
-- `a-green-module-can-be-dead-only-a-consumer-reveals-it` is exactly that failure.
import FormalRV.Arithmetic.Corpus.CorpusArithCuccaro
-- ★ ADDED 2026-08-23.  `Adder/gidney.prog`'s `gidFinalCxCascade` row, on the STRIDE-3 layout.
-- ⚠ It also records WHY the other three Gidney cascades are not here yet: their recursion
--   has a special case at `1` that costs one `Gate.I` against the uniform fold `unrollAsc`
--   produces, so they need an `applyNat`-level bridge, not a `gateCom` equality.
import FormalRV.Arithmetic.Corpus.CorpusArithGidney
-- ★ ADDED 2026-08-23.  `ModularAdder/gidney_modadd.prog`'s two read-register preparations,
-- lowered.  Both legacy families have the UNIFORM ascending recursion, so each bridge to
-- `BasisRail` §12b′'s `ascGate` is an induction whose step is `rfl`.
import FormalRV.Arithmetic.Corpus.CorpusArithModularAdder
-- ★ ADDED 2026-08-24.  THE RESOURCE COLUMN.  ⚠ WITHOUT THIS IMPORT THE FILE IS OUTSIDE THE
-- BUILD GRAPH: `lake build` never reaches a module nothing imports, so every `specCostOK` in it
-- would go green only when someone named it explicitly, and would rot on the first `.prog` edit.
import FormalRV.Arithmetic.Corpus.CorpusArithResource
import FormalRV.Arithmetic.Corpus.CorpusArithResourceB
import FormalRV.Arithmetic.Corpus.CorpusArithResourceModAdd
import FormalRV.Arithmetic.Corpus.CorpusArithResourceModAddChain
import FormalRV.Arithmetic.Corpus.CorpusArithResourceBabbushQROM
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaroChain
import FormalRV.Arithmetic.Corpus.CorpusArithResourceModExp
import FormalRV.Arithmetic.Corpus.CorpusArithResourceModMultStep
import FormalRV.Arithmetic.Corpus.CorpusArithResourcePhaseup
import FormalRV.Arithmetic.Corpus.CorpusArithResourceSmall
import FormalRV.Arithmetic.Corpus.CorpusArithResourceMeasProgram
import FormalRV.Arithmetic.Corpus.CorpusArithResourceMeasSqrt
import FormalRV.Arithmetic.Corpus.CorpusArithResourceTransport
import FormalRV.Arithmetic.Corpus.CorpusArithResourceWindowed
import FormalRV.Arithmetic.Corpus.CorpusArithResourceMeas
import FormalRV.Arithmetic.Corpus.CorpusArithResourceMeasParam
import FormalRV.Arithmetic.Corpus.CorpusArithModMult
-- ★★★★★★ ADDED 2026-08-25.  THE CALL-CELL LOOP RAIL AND THE TWO ROWS IT UNBLOCKS.
-- `CostCallLoop` re-states `Grover.cost_call_forRange_sum` with `hcell` at the cell's OWN
-- environment, which is the shape every `<g>_cost` lemma in this tree has; `ModMultFold` is the
-- first lane to spend it (`maModMultConst`, `maModMultInPlace`, `maMultTargetSwap`).
import FormalRV.QParamSpec.CostCallLoop
-- ★★★★★★ THE SELF-RECURSION RULE.  Every loop rule in this tree walks a `forRange`; a whole family
-- of gadgets (Phaseup, MeasuredSqrtUnlookup, ulGrayWalk, bqTree, and everything downstream —
-- SEVENTEEN rows, measured) has no loop constructor at all and recurses by calling itself twice.
import FormalRV.QParamSpec.CostSelfRec
import FormalRV.Arithmetic.Corpus.CorpusArithResourceModMultFold
-- ★ THE SECOND LANE ON THE CALL-CELL RAIL, and the FIRST Lean binding of `unarylookup.prog` — it
-- parsed and was "surveyed" for a year, but no `prog_env` for it existed, so nothing had ever
-- priced a row of it through `Circ.cost?`.
import FormalRV.Arithmetic.Corpus.CorpusArithResourceUnaryLookup
import FormalRV.Arithmetic.Corpus.CorpusArithResourceUnaryLookupIter
-- ★★★★★ ADDED 2026-08-25.  THE `Lookup.prog` LANE BINDER.  Until this file existed the three
-- blocks of that corpus file (`lookup`, `unaryQROMCoh`, `unaryQROMSegCoh`) could not even be
-- STATED — `specTriple <Req> …` needs a `Req` and no `qparmspec_def` named one.  §3–§5 of it then
-- MEASURE what stands between the parse and a proof, which is NOT effort: see the file.
-- ★★★★★★ ADDED 2026-08-25.  THE CORRECTED `| none =>` ARM (`specTripleStabilises`) — the name
-- `QParamMeaning.lean`'s own docstring has pointed at for months without it existing — plus its
-- bridge from `specTriple`, both none-arm Rail drivers re-derived through it, and `gadgetPaper`
-- PROVED at generic n/d/a/cb/dim against it.  ADDITIVE: `specTriple` is untouched.
-- ★★★★★★ ADDED 2026-08-21.  LOOKUP'S `resource` COLUMN, AS A PARSE.  The lane's `.prog` carried
-- ONE spec line (`requires`) until today; the corpus's nine `define`s and its `resource` are
-- ported, and `clifford` — a Σ over a `define` CALL over an ARRAY READ, with a second Σ inside
-- the callee — is proved by TWO applications of the one general rule `evalF_sum_nat`.
-- ★ `shor_N_refuted` is now DISCHARGED (`W6` excludes the degenerate base `a ≡ 1 (mod N)`, at
-- which the do-nothing program used to satisfy `S`).  `shorSpec` stays UNINHABITABLE — the
-- blocker moved to slot 5, `shor_R_holds`.
-- ★★ The slot ledger, the post-`W6` vacuity audit, and the CORRECTED `R` adjudication: the
-- blocker is `xCtrlCost`'s DOMAIN, not the program (Shor's modexp cell LOWERS at every `dim` and
-- is `rfl`-identical to the FROZEN `shorProgram`'s own stage).  Also discharges
-- `shor_loopsLive_source` and reduces `shor_S_holds` to one named rail bridge.
-- ★★★★★★ SLOTS 1 AND 2 DISCHARGED — `shor_lowers` and `shor_loopsLive`, ∀-parametrically, by the
-- 25-gadget `_defines`/`_elab_GA` ledger over `FormalRV.QParamSpec.Programs.shor`'s call closure.  ⚠ This is
-- also what REMOVES A VACUITY: `shor_S_holds` and `shor_A_holds` are guarded by
-- `shorLower dim env = some C`, and until `shor_lowers` landed a lowering that refused everywhere
-- would have discharged both for free (`ShorSlots` §2.4).
-- ⚠⚠⚠ THE `R` COLUMN, AUDITED — AND THE TWO RAILS **DISAGREE** ON `ctrl (CCX)`.  `shor_R_holds`
-- (the assembler's THIRD argument) is FALSE and the refutation is re-derived ∀-PARAMETRICALLY;
-- §2 then names the guilty side, at four abstract wires and every `dim`: `Circ.toBaseCom`
-- ACCEPTS a controlled Toffoli (`Com.control?` per `embedU` leaf) while `Circ.cost?`/`Circ.costSym`
-- REFUSE it — `controlled_toffoli_refutes_CostTotalOnLowerable`.  ⇒ THE RESOURCE WALK IS
-- OVER-EAGER; the program is not at fault and `shor_lowers_holds` is NOT endangered.
-- ⚠ `xCtrlCost`'s docstring (*"Exactly `Gate.ctrlBy`'s domain"*) has been STALE since the
-- 2026-08-13 `.ctrl`-arm rewire: `Gate.ctrlBy` is reachable only from `Circ.toGate?`, which is the
-- PPM / contract-IR rail, not the correctness rail.  The repair is a DECOMPOSITION choice in the
-- frozen layer, paired across `costN?`/`costSymN`, and is NOT made — §2.3 says exactly why.
-- ⚠⚠ 2026-08-20 REAP: the draft's five hand-written `Circ` surrogates and the `shor_R_stagewise`
-- clause stated over them are DELETED — that clause priced the modexp stage UNCONTROLLED, i.e. a
-- circuit the program does not contain, at precisely the construct under dispute.  What remains:
-- §1's parametric refutation, §2's verdict, §3's two `Circ`-free fold computations, and §4's
-- surrogate-free reduction of slot 6.  ★ Also refutes `FormalRV/QParamSpec/Shor.lean`'s header claim
-- that `FormalRV.QParam.ExJK_ModExp` is RED — it is GREEN, and this file imports it.
-- ════════════════════════════════════════════════════════════════════════════════════════════
-- ★★★★★★ ADDED 2026-08-26 — THE ROW-CLOSING LANES, SO THAT **ONE TARGET BUILDS THE WHOLE
-- CORPUS.**  ⚠ Until this block existed, `lake build FormalRV.QParamSpec` reached each lane's
-- `Proof.lean` but NOT the files that actually close the rows: `Corpus/Lookup/Rows.lean` and
-- `Audit/Vanilla/RowClose.lean` were built only when named explicitly.  That is the build-side twin
-- of the ledger's own blind spot — it counts SOURCE TEXT, not builds — and it is why a `_correct`
-- could be counted by the survey while nothing in CI ever elaborated it.
-- ════════════════════════════════════════════════════════════════════════════════════════════

-- ★ THE GENERAL CONTEXT-CONGRUENCE FAMILY.  Promoted out of `Corpus/Lookup/SegCohCtxCongr.lean`:
-- it mentions no corpus block, and both polarities live here — `CtxAgreeOff` (agreement OUTSIDE a
-- finite list, §0–§4f) and `CoversOn` / `specTriple_of_agreeOn` (agreement ON a covering list, §5,
-- which is the one a `<block>_correct` at an ARBITRARY `c : Ctx` needs).
import FormalRV.QParamSpec.QParamCtxCongr
import FormalRV.QParamSpec.DefEnvCongr
import FormalRV.QParamSpec.RenameCongr

-- ★★★★★★ THE SEMANTIC **LOOP** RULE.  `QParamCompose` §S/§F gave the semantic column a SEQUENCE
-- rule and a FRAME lemma; the loop form was missing on that column while the RESOURCE column has
-- had `SpecCost.unrollAsc`/`unrollAscSum` all along.  That asymmetry is what left every `Loop`
-- gadget of `Gidney2025.prog` unstatable.  Indexed invariant, symbolic trip count, no unrolling.
import FormalRV.QParamSpec.SpecTripleLoop

-- ★★★★★★ THE FOURTH CONGRUENCE — two artifacts whose blocks differ only in COLUMNS `specTriple`
-- DOES NOT READ (`requires`, `resource`, `outcomes`, `unit`).  The other three transport a WHOLE
-- `SpecBlock`, so none of them composes across `Lookup`/`GE2021`'s `unaryQROMSegCoh`, whose
-- `assumes`/`ensures` agree byte for byte while their `requires` do not.
import FormalRV.QParamSpec.BlockFieldCongr

-- ★★★★★★ THE THREE `Lookup.prog` ROWS, at an arbitrary `c : Ctx`, generic in `d`, `W`, all four
-- band bases, `posStride`, both slack parameters, the record base, `dim` and the table.
-- …and the Lookup lane's terminal control/finding files, which nothing else imports.
-- ⚠⚠ THE ONLY MODULE IN `QParamSpec/` OR `PPM/` THAT **NOTHING BUILT** (measured 2026-08-26: the
-- lakefile has ONE `lean_lib` with `defaultTargets = ["FormalRV"]` and NO glob, so unreachable
-- means never compiled).  `Rows.lean:35` CITES its `strideBasisClaim_fails_at_posStride_zero` — the
-- negative control proving `0 < posStride` load-bearing — in a COMMENT, without importing it.
-- A control that CI never runs is not a control.

-- ★★★★★★ THE `Shor.prog` PROGRAM ROW.  `RowClose` pulls in `ProgramRow`, `ModexpInduction`,
-- `SlEmbedClosure`, `ControlLift` and `WorkBandLinearity`; `ControlMatrixLift` is terminal.
import FormalRV.Audit.Vanilla.Semantic.Composition.RowClose
import FormalRV.Audit.Vanilla.Semantic.Composition.CtrlDescend
import FormalRV.Audit.Vanilla.Semantic.Composition.ControlMatrixLift

-- ★ THE 41 EXAMPLE MODULES MOVED OUT to FormalRV/Examples/<Example>/ and are
--   registered by `FormalRV/Examples.lean`.  A LANE ROOT MUST NOT IMPORT ITS OWN
--   EXAMPLES: the general rail they were tangled with now lives in
--   `FormalRV/QParamSpec/Basis/` and is imported by name where it is used.

-- ⚠⚠ `Grover.prog`'s readiness pin is three fuel short of what it reads as (`comReady` at 12,
-- `isGround` only at 15).  Grover itself is SAFE — `groverFuel = 32` — and the file proves it.
open FormalRV.QParamSpec.BasisAncillaFreshness
