/-
  FormalRV.Audit — one reader-facing audit file per paper.

  Each `FormalRV/Audit/<Paper>/` holds ONLY that paper's specific implementation +
  scheduling, and imports ONLY general/reusable code from the framework folders
  (`Shor`, `LatticeSurgery`, `QEC`, `System`, `PPM`, `Framework`, `Verifier`, …) —
  never another paper.  Its layer files expose the relevant theorems with `#check` /
  `#verify_clean`, framed by a docstring that states the paper's headline claim, the
  SETTINGS a reader should check against the paper, OUR APPROACH, the GAP we
  determined, and what is STILL UNSOLVED.

  A reader verifies any single paper with, e.g.,
      lake build FormalRV.Audit.Gidney2025
  Compilation confirms every cited theorem type-checks; the `#print axioms` lines
  reveal the exact trust base.  See FormalRV/Audit/README.md for the index table.
-/
import FormalRV.Audit.HEADLINES         -- build-gated headline ledger (direct imports — detachment-proof)
import FormalRV.Audit.Peng2022          -- the cross-cutting order-finding success bound
import FormalRV.Audit.Gidney2025
import FormalRV.Audit.GidneyEkera2021
import FormalRV.Audit.CainXu2026
import FormalRV.Audit.Pinnacle
import FormalRV.Audit.Babbush2026
import FormalRV.Audit.Xu2024
import FormalRV.Audit.CainXu2026.ShorLP315Admission
import FormalRV.Audit.CainXu2026.OracleGateCensus
import FormalRV.Audit.CainXu2026.ModMultCXCount
import FormalRV.Audit.CainXu2026.ShorResourceHeadline
import FormalRV.Audit.CainXu2026.ToffoliBracket
import FormalRV.Audit.CainXu2026.ShorCompiledHeadline
import FormalRV.Audit.CainXu2026.FaithfulSchedule

/-! ## ★★★ THE RESOURCE COLUMNS — WIRED IN, 2026-08-25

⚠⚠ **THESE THREE MODULES HAD ZERO IMPORTERS AND WERE INVISIBLE TO `lake build`.**  Between them
they carry every proved `resource` column of the three papers, and a regression in any of them
would NOT have turned the build red — only an explicit module target caught them.  That is the same
blindness `ppm-spec-layer-is-outside-the-build-graph` records, and it is why a `61 = 63` gadget-count
pin in `CainXu2026/ProgramProof.lean` "kept compiling" as a REPLAY for hours while the `.prog` had
grown two gadgets underneath it.

★ A proof nobody builds is a proof nobody has.  Importing them here puts them on the default target.

✅ **THE CainXu2026 HOLE IS CLOSED, 2026-08-26.**  This section used to end: *"`FormalRV.Audit.
CainXu2026.ResourceProof` is deliberately NOT here yet — it is mid-cascade from the coset-prep fix
(`00143407`) as of 05:26 and is red.  Add it the moment it is green."*  It is green
(`lake build FormalRV.Audit.CainXu2026.ResourceProof` → EXIT 0) and it is now here.  All three
papers' resource lanes — 33 + 19 + 25 = **77 columns** — are on the default target.

★★ AND THE FOUR SIBLING MODULES BESIDE THEM.  `Gidney2025/ResourceWitness.lean` and
`ResourceWitnessApprox{,Sum}.lean` had **ZERO IMPORTERS** — exactly the blindness the paragraph
above describes, in the same folder that describes it.  They are the numeric ANTI-VACUITY CONTROLS
for §31 and §32 (what the witness actually prices; whether BOTH table channels are load-bearing;
whether the prime-indexed Σ really varies with `i`), and they live in separate modules for a
MEASURED memory reason, not a stylistic one.  ⚠ Nothing depends on them, which is precisely why
nothing was building them: **deleting them would have left every column true and every column
untested.**  `ResourceWitnessAdmissible` (already imported below) is the fourth.

⚠⚠ **AND A MEASUREMENT THAT QUALIFIES THIS WHOLE SECTION: `lake build FormalRV.Audit` IS RED AT
HEAD, AND WAS RED BEFORE THESE FIVE IMPORTS WERE ADDED** (checked 2026-08-26 by reverting this file
and rebuilding: same eight failures, byte for byte).  They are `Shor.Program.GidneyWeld`,
`Shor.ProgramAdapters.Semantics.Core.CircProgramSeam`, `…Semantics.BaseCom.CircBaseComCPTP`,
`Descent.CallInv`, `…GE2021.LoopLeafSemantics`, `…GE2021.Unlookup.SweepDeferral`,
`…GE2021.IdealQFT.ReadCellLowering` and `Audit.Babbush2026.Verifier` — none of them in a resource
lane, none of them touched here.  ★ THE POINT IS THAT A TARGET WHICH IS ALREADY RED CANNOT
DISCRIMINATE: while those eight are broken, importing a module here does NOT actually put it under
a green gate, and the seven resource modules above have to be built by NAME to be checked.  Each of
the five imports added on 2026-08-26 was built by name and is EXIT 0.

⚠ EACH OF THE THREE `ResourceProof` MODULES IS NOW A THIN RE-EXPORT of a
`FormalRV/Audit/<Paper>/Resource/` directory (7 + 7 + 10 files, split 2026-08-26).  Importing the
`ResourceProof` module still brings every column of that paper into scope — that is what makes
these three imports still sufficient. -/
import FormalRV.Audit.GidneyEkera2021.ResourceProof
import FormalRV.Audit.Gidney2025.ResourceProof
import FormalRV.Audit.CainXu2026.ResourceProof
import FormalRV.Audit.Gidney2025.ResourceWitness
import FormalRV.Audit.Gidney2025.ResourceWitnessApproxSum

/-! ## ★★★ THE SEMANTIC COLUMNS — WIRED IN THE SAME DAY THEY OPENED, 2026-08-25

★ The `assumes ⟹ ensures` half of the same audit, beside the `resource` half above.  On the
default target from the first row rather than after the fact — the section above records what
being off it cost.

⚠ SCOPE, said before any coverage number is quoted anywhere: `specTriple` is the state column
ONLY, and it is PHASE-BLIND.  `outcomes` (the Born read-off) is a separate obligation and is
proved for nothing in either module.

★ WHERE THE WORK IS, measured by `scripts/survey_basis_rows.py` (which was extended the same day
to follow `qparmspec_def` bindings into `FormalRV/Audit/` — before that the paper lanes had NO
ledger at all): `80_CainXu2026.prog` 29 of 33 blocks basis-reachable, `60_GE2021.prog` 6 of 19,
and **`70_Gidney2025.prog` 0 of 25** — every one of its blocks reaches `measure`/`CZ`/`H`
transitively, which have no `gate_*_acts_on_basis`.

⚠⚠⚠ **A CORRECTION TO THE PARAGRAPH ABOVE (2026-08-25).**  It used to end: *"that lane … has no
`SemanticProof.lean` for that reason rather than by oversight."*  **That inference was wrong, and
it is the more dangerous half of the sentence** — the census number it rests on is right.
`0 of 25 basis-reachable` means *not reachable by `specTriple_of_basis_relabel`*, the
`Gate.applyNat` rail.  It does NOT mean *not reachable*.  `specTriple` has a second arm — band
STABILISATION — which `50_Shor.prog`'s `measurePhase` has used since it was closed, and which is
indifferent to whether the gadget measures.  What decides reachability is the shape of the
`ensures`, and `mzDescending`'s is the bare writer `|0⟩_band`.

★ `FormalRV/Audit/Gidney2025/SemanticProof.lean` NOW EXISTS and closes `mzDescending` through that
arm.  The cost was one rail generalisation, not a new layer: `GroverReadout.ez_recordBandAt` was
hard-coded to the contiguous wire family `B + x`, and reading its proof showed `B + x` was only
ever discharging INJECTIVITY.  `ez_recordBandAtWires` takes the family and the loop-variable name
as parameters; the contiguous form is now DERIVED from it, not a second induction. -/
import FormalRV.Audit.GidneyEkera2021.SemanticProof
import FormalRV.Audit.CainXu2026.SemanticProof
import FormalRV.Audit.Gidney2025.SemanticProof
-- ★ 2026-08-26 — `scatterBand`, the FIRST Σ row in the Gidney2025 lane.  It needed a RAIL change,
--   not a proof: `specTriple_of_hband` was contiguous-only, and `70_Gidney2025.prog` lays EVERY
--   register out at stride three, so the whole file was unreachable from that rail.
--   `QParam.Ex1_HBandWires` generalises the band's linear algebra to an arbitrary distinct-wire
--   family and `Ex1_ParallelH` §4a derives the contiguous case FROM it — one rail, not two.
import FormalRV.Audit.Gidney2025.Semantic.ScatterBand
-- ★★★ 2026-08-28 — MEASURED: `70_Gidney2025.prog`'s measured-adder CORE is `30_MeasAdder.prog`'s,
--   eleven gadgets under the same names with the same bodies, and that lane is 13 of 13 PROVED.
--   So the adder semantics behind `gLoop2Step` is a TRANSPORT, not fresh arithmetic.  ⚠ pinned at
--   concrete arguments only; the generic version is the `SegCohTransport` §4-§5 shape.
import FormalRV.Audit.Gidney2025.Semantic.MeasAdderShared
-- ★ `prepConst` / `prepMaskedP`, lowered -- the last pieces between the shared adder and
--   `gLoop2Step`.  Same circuits as `Arithmetic/ModularAdder/gidney_modadd.prog`'s
--   `maPrepConst`/`maPrepMasked`, so the `Gate` content is reused; only the elaboration plumbing
--   is local, because the two artifacts differ in the LOOP BINDER (`j` against `k`).
import FormalRV.Audit.Gidney2025.Semantic.PrepGadgets
-- ★ `addConstNoCarry` / `conditionalAddPNC`, lowered -- the two gadgets `gLoop2Step` is built
--   from, each a `prep ; adder ; prep` conjugation over the pieces above.  Assembly only.
import FormalRV.Audit.Gidney2025.Semantic.ConstAdders
-- ★★★ 2026-08-28 — and the ARITHMETIC: that conjugation's data map IS `(x + d) mod 2^W`.
--   The weld is `vAll_eq_gidAdderG_off_carry` — `30_MeasAdder.prog`'s MEASURED map and
--   `gidney_modadd.prog`'s UNITARY one are the same three post-states, so the two lanes finally
--   cite each other.  ⚠ OFF THE CARRIES only: `gidAdderG` is the PATCHED chain and `vAll` the
--   unpatched one, and they genuinely differ on the carry wires.
import FormalRV.Audit.Gidney2025.Semantic.AddConstIsAddition
-- ★★ 2026-08-28 — `gidneyModAddBack`, LOWERED.  The leaf-most of the ELEVEN strided rows, and
--   the only one whose flag lands on `adder_n_qubits` EXACTLY, so it misses the off-by-one that
--   `AddConstIsAddition` §8 records.  ⚠ its shape was MEASURED by `#eval` on the elaborated
--   `Circ`, not guessed: flag wire `3*(bits+1)+2`, record slot `cb+bits` as an ABSOLUTE wire.
import FormalRV.Audit.Gidney2025.Semantic.ModAddBackRow
-- ★★★ 2026-08-29 — the carry-free chain leaves the CARRY BAND CLEAN.  `gLoop2Step` runs two
--   measured adders in sequence and the second one's arithmetic takes a carry-zero input, so
--   composing them needs the first's output carries pinned -- which the off-carry agreement is
--   silent about by construction.  ⚠ the clean-IN hypothesis is required: with arbitrary input
--   carries, 32 of the 64 width-2 states come out dirty.
import FormalRV.Audit.Gidney2025.Semantic.CarryClean
-- ★★★ 2026-08-29 — the BORN column for `mzDescending`.  `specTriple` does NOT read an `outcomes`
--   line, so a row's `_correct` cannot discharge it; this is the separate `<stem>_outcomes`
--   theorem the survey counts apart.  ★ It is tractable because an `outcomes` needs only the
--   ONE-SIDED `P * ρ = ρ`, and because a Z-basis measurement of a basis state is DETERMINISTIC —
--   so the whole descending sweep is a PURE channel, not a mixture.
import FormalRV.Audit.Gidney2025.Semantic.MzOutcomes
-- ★ 2026-08-26 — `cxCascade`, and the PROOF THAT ITS REPAIR WAS RIGHT.  Its `requires` separated
--   the two bands at the SAME INDEX only, which lets them interleave; the block was false at 148
--   of the 482 settings it admitted.  The repaired cross-index form is exactly `cascActS_at`'s
--   hypothesis, so this row is the general statement the numeric sweep could only sample.
import FormalRV.Audit.Gidney2025.Semantic.CxCascade
-- ★ 2026-08-27 — `gGradientPrep`, and a phase arm the tree did not have.
--   `specTriple_of_phase_eigen` is for a GLOBAL phase — every basis state picks up the same
--   factor, so the state is an eigenvector.  A phase GRADIENT stamps `|k⟩` with `ω(-k, 2^g)`,
--   which depends on `k`: there is no eigenvalue to name and the row goes term by term.
--   `QParamSpec.Corpus.PhaseBandBasis` is that arm.
import FormalRV.Audit.Gidney2025.Semantic.GradientPrep
-- ★★★ 2026-08-29 — `gLoop2Step`'s ARITHMETIC: its two statements ARE `loop2Step`.
--   ★ NUMERICALLY VALIDATED FIRST (173,712 states over 498 admissible settings, 0 mismatches;
--   four mutation controls all reject), per the standing rule that a spec may itself be wrong.
--   ⚠ The block's `requires` conjunct `modulus * 2^(n-cl) < 2^n` is LOAD-BEARING: the circuit
--   adds `2^(n+1) - thr` while the `define` subtracts `thr % 2^(n+1)`, and those two agree only
--   below that bound -- above it Nat subtraction saturates and they part company.
import FormalRV.Audit.Gidney2025.Semantic.Loop2Arith
-- ★★★ 2026-08-29 — `ventCorrectAt`, the deferred-phase vent, in BOTH halves.
--   §5 is the `specTriple` row: every cell is a classically-controlled DIAGONAL gate, so on a
--   basis state the branch is deterministic and the register comes back unmoved.  It is this
--   lane's first `| none =>`-arm row proved from `Corpus/ForgetBasis`.
--   ⚠⚠ §6 EXISTS BECAUSE THE ROW IS NOT THE WHOLE BLOCK: `specTriple` compares DENSITY matrices,
--   in which the `ensures`'s `(-1)^popCount(mr ∧ y)` cancels against its own conjugate.  §6 proves
--   that phase on the VECTOR, where it is visible -- and THAT is where the `requires`'s
--   cross-index separation is spent; the state column never needs it.
import FormalRV.Audit.Gidney2025.Semantic.VentCorrect
-- ★★★★ 2026-08-29 — `gLoop2Step`, the LONG-DIVISION STEP.  Its two adders (`addConstNoCarry` at
--   width `n+1`, `conditionalAddPNC` at width `n`) run over an `n+2`-cell register, and the row is
--   the join of four things that were already built: `ConstAdders.MxLC_gLoop2Step` (the channel),
--   `AddConstIsAddition` (each map IS the corresponding adder gate), `CarryClean` (the carries),
--   and `Loop2Arith` (the arithmetic, NUMERICALLY VALIDATED FIRST).
--   ★ The missing glue was ONE lemma: `Gate.applyNat (shiftGate b g) = shiftMap b (Gate.applyNat g)`
--   -- this tree's two shift functions take their argument in OPPOSITE order, and that bridge lets
--   `shiftMap_comp` collapse the whole gadget's map into the shift of a single base-zero map.
--   ⚠ BOTH arithmetic `requires` conjuncts are SPENT, for different reasons: `cl ≤ n` on the
--   `SExpr.sub` inside `l2thr` (ℂ subtraction vs ℕ monus) and `modulus*2^(n-cl) < 2^n` on the
--   add-versus-subtract reconciliation.  ⚠ And `modulus = 0` IS admitted -- the naive route needs
--   `c < 2^bits` and would have silently required `0 < modulus`; `prepareConstRead_mod` removes it.
import FormalRV.Audit.Gidney2025.Semantic.Loop2Value
import FormalRV.Audit.Gidney2025.Semantic.ConstAdderMaps
import FormalRV.Audit.Gidney2025.Semantic.Loop2StepRow
-- ★★★★ 2026-08-29 — `gUnloop2Step`, the step's INVERSE.  ★ THE SAME TWO ADDER MAPS AS
--   `gLoop2Step`, IN THE OTHER ORDER, WITH OTHER CONSTANTS — so `ConstAdderMaps` is parameterised
--   by the constant and NOTHING about the adders is re-proved; this row is the ledger assembly,
--   the arithmetic, and the assembly.  It built first try.
--   ★ Its `requires` is WEAKER than `gLoop2Step`'s and still suffices: `modulus < 2^cl ∧ cl ≤ n`
--   DERIVES `modulus*2^(n-cl) < 2^n`, so the conjunct the forward block states is redundant here.
--   ⚠⚠ NEITHER BLOCK SEPARATES THE RECORD BAND FROM THE DATA BAND.  Both rows carry `hqcb` as a
--   hypothesis the `requires` omits — the `measuring-specs-omit-their-wire-separation-precondition`
--   defect class, and it is load-bearing: under overlap the records land on data wires.
import FormalRV.Audit.Gidney2025.Semantic.Unloop2StepRow
-- ★★★★★ 2026-08-29 — `gLoop2`, THE LOOP OVER THAT STEP.  Its call, lowered from `gGadgets`, is a
--   mixture ledger on the block's OWN declared record band `(D-cl)*(D+cl-2)`
--   (`gLoop2_call_is_a_mixture_ledger`).  Three pieces, none of which unrolls anything: the call
--   inlines and the `for` becomes `unrollAsc` (`gLoop2_lower`), the trips are CITED through
--   `MxLC_gLoop2Step` and composed by `MxLC_foldl` (`MxLC_gLoop2`), and the trip widths are shown
--   to SUM to the artifact's declared extent rather than merely fit inside it.
--   ⚠⚠ IT WAS AN ORPHAN UNTIL NOW — written, built by name, and NEVER in the default target.  The
--   lakefile has no glob, so `lake build` was not checking it at all.  Registered here.
--   ⚠ `toBaseCom_unrollAsc`'s unbounded `∀ k` could not be used: past the artifact's own trip
--   bound the body's argument `(D-1)-u` Nat-truncates and the cell is a DIFFERENT circuit.  Hence
--   `ExE_Loops.toBaseCom_unrollAsc_lt`, the third instance of that same defect shape.
import FormalRV.Audit.Gidney2025.Semantic.Loop2Row
-- ★★★★★ 2026-08-29 — `gLoop2`'s VALUE COLUMN.  `pyLoop2`, the function its `ensures` cites, IS the
--   `D-cl`-trip fold of `loop2StepNat` at index `D-1-t` — the SAME order and index the state
--   column runs, so the two meet with no re-indexing (`gPyLoop2_value`).
--   ⚠⚠ `pyLoop2At` IS A RECURSIVE `define`, HENCE FUEL-BOUNDED, and past the fuel the clause reads
--   `= 0` rather than failing (`pyLoop2At_at_zero_fuel_reads_zero`).  Cost measured, not guessed:
--   TWO per level on top of `loop2Step`'s four, so every statement is at `2*k + F + 5` and none at
--   a numeral.  Same defect class as `Corpus/Small/Proof.lean` §7's `xorN`.
--   ⚠ The parser folds the source's TWO equations into ONE `iteCmp .eq k 0` body with the
--   recursive argument spelled `k-1`; the pins are read off that parse, not off the `.prog` text.
--   ⚠ THE SHIPPED MODEL `Gidney2025Direct.pyLoop2` COULD NOT BE CITED: `Shor/Program/GidneyWeld`
--   in its closure fails with nine `cmp!`/`rep` errors, pre-existing residue of the 2026-08-17
--   `Circ.inv` deletion (`77429008`).  Measured: `ExE_Loops` is not upstream of it and the file is
--   unmodified.  §1 proves the model's fold body IS `loop2StepNat` on the raw arithmetic instead.
import FormalRV.Audit.Gidney2025.Semantic.Loop2LoopValue
-- ★★★★★★ 2026-08-29 — THE TWO COLUMNS OF `gLoop2` MEET.  `l2Fold_target`: the state column's
--   bit-action, read at every target wire of the block's own strided band, IS the `loop2StepNat`
--   fold that `gPyLoop2_value` identifies with the `ensures`' `pyLoop2`.
--   ★ NOTHING RE-INDEXES.  Circuit trip `u` runs at `n = D-1-u`, value trip `t` at `D-1-t`; the two
--   were built from opposite ends and already agree.
--   ★ THE STEP IS `l2sBoth_state_at`, THE WIDTH-GENERIC MAP LEMMA — NOT `gLoop2Step`'s ROW.  A loop
--   cannot cite its step's row: that binder is `∀ x < 2^(n+2)`, the step's OWN register width, and
--   the loop feeds it values from a register `2^k` times larger.
--   ⚠ `l2Base` spells its index `(D-3-u)+2`, not `D-1-u`: under `Nat` monus they differ once
--   `u+3 > D`, and only the first spelling makes the shift identity hold for EVERY `u`.
import FormalRV.Audit.Gidney2025.Semantic.Loop2FoldState
-- ★★★★★★★★ 2026-08-29 — **`gLoop2` MEETS ITS SPEC.**  `gLoop2_row_at_the_lowered_call`: what
--   `elabAt` produces from `Circ.call "gLoop2"` against `gGadgets` satisfies `gL2Row`, both PARSED
--   from `70_Gidney2025.prog`.  Neither side is hand-written.
--   ★ THE `ensures` IS A THREE-FACTOR TENSOR, so the row asserts the arithmetic AND ancilla
--     cleanliness on the carry and helper bands; both fall out of one whole-basis-function
--     equality (`Loop2FoldState` §3b).
--   ⚠ THE FUEL IS THE `ensures` TEXT: `pyLoop2` is a recursive define costing two per trip, so the
--     row is at `2*(D-cl) + F + 6`.  At less the clause reads `= 0` and is a DIFFERENT claim.
--   ⚠ ANTI-VACUITY IS CHECKED, not assumed: at `D=4, cl=2, modulus=3` the `ensures` moves ALL
--     TWELVE admissible inputs (`0 |-> 12`), so it is not the `assumes` restated — the failure mode
--     six headline blocks in this tree actually had.
import FormalRV.Audit.Gidney2025.Semantic.Loop2RowCorrect
-- ★★★★★★★★ 2026-08-29 — **`unloop2Step` INVERTS `loop2Step`, UNCONDITIONALLY.**  `gUnloop2`'s spec
--   is NOT the mirror of `gLoop2`'s: its `assumes` is `pyLoop2(x0)` and its `ensures` is `x0`, so
--   the row needs the INVERSE property, which was not in this tree.
--   ★ AND IT NEEDS NO HYPOTHESES — not the forward lane's `thr < 2^n` (spare, and
--     `inverse_holds_where_the_forward_threshold_fails` exhibits a point where it is FALSE and the
--     inverse still holds), not a bound on `x`.  Swept first over cl, modulus BEYOND 2^cl, n, and
--     x BEYOND the register width: zero exceptions.
--   ★ ONE PAIR OF LEMMAS, NOT FOUR: all four `define`s are `lowRepl` — keep the bits at and above
--     `M`, replace the ones below by a shift mod `M` — and the two shifts are exact inverses.  The
--     guards both test bit `n`, which neither half can move.
--   ⚠ `pyUnloop2_inverts_pyLoop2` peels the forward fold at its TAIL and the inverse fold at its
--     HEAD: the two run their indices in OPPOSITE orders, so the cancelling pair is the loop's LAST
--     trip against the unloop's FIRST.  Peeling both at the same end never brings a pair together.
import FormalRV.Audit.Gidney2025.Semantic.Loop2Inverse
-- ★★★★★★ 2026-08-29 — `gUnloop2`'s STATE COLUMN (ledger + lowering), and it is SIMPLER than the
--   forward loop's: trip `u` runs at `n = cl+u`, so the widths GROW and never Nat-truncate.  Where
--   `gLoop2`'s layout identity is FALSE past `k = D-2`, this one holds for EVERY `k`.
--   ⚠ `gUnloop2Step_lower` and the width-generic `u2sBoth_state_at` were MISSING, not unproved --
--     without them the inverse lane could not reach the artifact at all.
import FormalRV.Audit.Gidney2025.Semantic.Unloop2Row
import FormalRV.Audit.Gidney2025.Semantic.Unloop2LoopValue
import FormalRV.Audit.Gidney2025.Semantic.Unloop2FoldState
-- ★★★★★★★★ 2026-08-29 — **`gUnloop2` MEETS ITS SPEC.**  ⚠ NOT the mirror of `gLoop2`'s row: the
--   `assumes` writes `pyLoop2(x0)` and the `ensures` demands `x0` back, so the row is true only
--   because `Loop2Inverse.pyUnloop2_inverts_pyLoop2` holds.  The circuit computes `pyUnloop2`; what
--   closes the gap is arithmetic, not transport.
--   ⚠ The `ensures`' second factor is a ONE-WIRE band `q[dlogBase+3*(D-1)]`, on the `%3=0` residue,
--     so the same carry lemma discharges it.
--   ⚠ ANTI-VACUITY MEASURED, AND THE FIRST VERSION WAS FALSE: over `gUnloop2`'s own domain `2^D`
--     (not the forward block's `modulus*2^(D-cl)`) there IS one fixed point, so "differs everywhere"
--     was refuted by `decide`; the shipped control says 15 of 16.
import FormalRV.Audit.Gidney2025.Semantic.Unloop2RowCorrect

/-! ## ★★★★★★★ WHAT "SHOR IS CORRECT" MEANS — AND A COMPILED PROOF THAT THE `ensures` COLUMN
DOES NOT SAY IT (2026-08-29)

⚠⚠⚠ `Com.cskip` — THE EMPTY CIRCUIT — SATISFIES `specTriple` OF `70_Gidney2025.prog`'s TOP-LEVEL
`program gidney2025` BLOCK.  That is a THEOREM (`cskip_satisfies_the_gidney2025_row`), not a
warning: all three papers' top-level `ensures` clauses are all-`|0⟩` bands whose wires the
`assumes` already sets to `|0⟩`, so they assert ANCILLA CLEANLINESS and nothing else.

★ THE OBLIGATION THAT DOES DISTINGUISH THE CIRCUIT is `SQIRPort.MultiplyCircuitProperty` — and
`no_identity_satisfies_MultiplyCircuitProperty` proves no idle circuit meets it.  Feed
`ModMulImpl` to `Shor_correct_var` and `shor_factoring_succeeds_good_base` and you get a FACTOR
with probability `≥ κ/(log₂N)⁴`; the tree ALREADY does this for its own modmult
(`Arithmetic/ModExp/ModExpCorrectness`).  What the three paper lanes owe is the SAME closure for
THEIR circuits — which no `ensures` in any of them currently asks for. -/
import FormalRV.Audit.SemanticEnforcement

/-! ## ★★★★★★★ THE GOLDEN CRITERION — THE FACTORING SUCCESS PROBABILITY, FOR GIDNEY'S ADDER

`gidney_adder_modexp_factors_N`: for a good base, the algorithm whose modular-multiplication
oracle is `our_modmult_family` -- which chases down to
`gidney_adder_full_faithful_no_measurement_patched` -- outputs a NONTRIVIAL FACTOR of `N` with
probability `≥ κ/(log₂ N)^4`.  Axiom-clean.

⚠⚠⚠ AND ITS THREE GAPS ARE NAMED IN THAT FILE, because the theorem is easy to over-read: it does
NOT cover (1) the MEASUREMENT-based AND-uncompute -- Gidney's actual saving, and the `MxLC` ledgers
are BASIS-state statements that do not imply the action on a SUPERPOSITION; (2) the windowed /
lookup optimisations; (3) the Ekerå–Håstad short-dlog variant, which is what the `.prog`'s own
`outcomes` line claims. -/
import FormalRV.Audit.Gidney2025.GoldenCriterion

/-! ## ★★★ THE ANTI-VACUITY COLUMN — IS THE WITNESS A POINT THE BLOCK PERMITS? (2026-08-26)

⚠⚠⚠ `specCostOK` IS NOT CONDITIONED ON `requires`, so every `*_column_is_satisfiable` above is
proved UNCONDITIONALLY and its whole value is that the witness point is one the block ADMITS.
FIVE witnesses in this tree sat at points where their own block is provably FALSE, and every one
of them built EXIT 0 throughout — the cost arithmetic was never the thing that was wrong.

★ `ResourceWitnessAdmissible.lean` closes that hole for `spec gidney2025`: all 44 of its own
conjuncts, evaluated at the witness, BOTH as numbers (§4, the `cainxu2026` model) and against the
PARSE (§5, `SProp'.holds` of the `SProp'` the module itself reads off `70_Gidney2025.prog`).

⚠⚠ **`lake build` REACHING THIS MODULE IS NOT THE SAME AS CHECKING IT.**  Lake's module trace is
the source hash plus the imports' traces, and a `.prog` edit is neither — so this import gets the
module into the default target, and the CI step
`lake env lean FormalRV/Audit/Gidney2025/ResourceWitnessAdmissible.lean` is what makes it
cache-proof, for exactly the reason the two `.prog` acceptance steps exist. -/
import FormalRV.Audit.Gidney2025.ResourceWitnessAdmissible

-- reparse-2026-08-29
-- ★★★★★★★★ 2026-08-29 — **THE BOUND IS A NUMBER, AND THE EVENT IS A REAL CONSTRAINT.**
--   `AllShorVersionsBornBound` leaves `bound` EXISTENTIAL, and an existential bound is compatible
--   with `0 <= Pr[...]` -- which says nothing.  This file evaluates it: `1/8` for all three papers,
--   `rfl` off the parse, so the headline carries a NUMBER rather than a variable.
--   ★ `<paper>_succeeds_with_probability_at_least_one_eighth` -- given the artifact's own
--     `outcomes` row, the LOWERED program assigns Born probability >= 1/8 to the event the
--     artifact itself names (the Ekera-Hastad good pair with nonzero first word).
--   ⚠⚠ AND THE EVENT EXCLUDES THE TRIVIAL OUTPUT.  Until 2026-08-29 all three bounds held with
--     probability ONE for a circuit that outputs zeros (`ehGoodPair(m,l,d,0,0)` is TRUE).  The
--     `_event_excludes_zero_first_word` pins are `rfl` against the parse, so the repair cannot
--     drift back out without breaking this file.
--   ⚠ `50_Shor.prog` does NOT declare `1/8` -- it declares `4e^-2/(pi^2 (log2 N)^4)`, and
--     `the_bounds_are_not_all_equal` stops a reader transferring one headline's number to another.
--   ⚠ `hprog` (the `outcomes` row) remains a HYPOTHESIS; discharging it is the quantum analysis.
import FormalRV.Audit.ShorSucceedsWithBoundedProbability
import FormalRV.Audit.AllShorVersionsBornBound
-- ★★★★★★ 2026-08-30 — **THE FOUR-COLUMN WELD, AND WHAT IT FOUND.**  `Meaning.specSat` is this
--   tree's own "PROGRAM ⊨ SPEC" (lowers ∧ `specTriple` ∧ `specCostOK` ∧ `specOutcomesOf`) and it
--   had ZERO USES repo-wide -- every lane proves its columns separately and none is ever welded.
--   `specSat_of_columns` is the weld: four columns at ONE ctx, and one shared `∃ C`, so a consumer
--   cannot discharge `specTriple` at one lowering and `specOutcomesOf` at another.
--   ⚠⚠⚠ STATING IT EXPOSED A DEFECT IN `specSat` ITSELF: it built a bare `{ vars := … }` and never
--     set `rbase`, so EVERY `c`-space band it read was offset by `0` instead of by the unit's
--     declared `q:` width.  `Ctx.rbase`'s own docstring names the consequence -- DJ's `c[0,n)` then
--     denotes the PADDING band, not the records -- and the corpus already knew, since `DJParsed.
--     djCtx` sets it and proves DJ's columns THERE.  Nothing caught it because nothing used
--     `specSat`.  Counterexample: `c_band_wires_move_with_the_record_base`; `q_band_wires_do_not_move`
--     confines the defect to the record column.  REPAIRED via `Meaning.blockCtx`.
import FormalRV.Audit.SpecSatWeld
-- ★★★★★★★★ 2026-08-30 — **THE `resource` COLUMN IS CLOSED IN BOTH DIRECTIONS.**  `specSat` moved
--   nothing may be proved that is not read from the `.prog`; the MIRROR of it is that nothing may be
--   WRITTEN in the `.prog` that is not proved.  `specCostOK` prices five `ResKey`s and ends
--   `| _ => True`, leaving 321 written lines that no obligation reads:
--     depth 78 · ops 122 · qubits 74 · toffdepth 25 · width 22
--   ★ EACH IS NOW A THEOREM, NOT AN AUDIT FINDING: `<key>_line_binds_nothing` says that adding the
--     line to a PARSED block changes the obligation NOT AT ALL, and is provable exactly WHILE the
--     hole is open.  The day someone prices `depth`, its theorem goes false and the build breaks —
--     the signal arrives from the compiler instead of from another grep.
--   ⚠ THESE ARE TRIPWIRES.  Deleting one IS the deliverable; keeping one is the defect.
--   ★ `toffoli_line_does_bind` is the contrast, so the five are not read as "the checker checks
--     nothing".  And nothing here builds a `SpecBlock` by hand — each takes a parsed `b`.
import FormalRV.Audit.SpecLinesThatBindNothing
