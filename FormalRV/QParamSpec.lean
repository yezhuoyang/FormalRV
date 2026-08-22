/-
  Exercise — THE OWNER'S ALGORITHM SUITE (2026-08-14).

  Five parametric algorithms justifying, end to end, the four design decisions of this project:
    the LANGUAGE SYNTAX      (`Circ` — parametric circuits with loops, calls, control, measurement)
    the UNIQUE PROOF PATH    (`elab = Circ.instantiate` ⟶ `lower = Circ.toBaseCom` ⟶ target semantics)
    the UNIQUE SEMANTICS     (`c_eval` / `uc_eval` through the one extractor — no rails)
    the UNIQUE SPEC NORM     (`W/S/A/R/N` — `Exercise/SPECS.md`, format from `FormalRV/Lang/SPEC_NORM.md`)

  A SEPARATE library on purpose: it imports `FormalRV`, never the reverse, and nothing in the
  project tree may depend on it.  In `defaultTargets` on purpose — an unbuilt suite protects nothing.

  | # | file | algorithm |
  |---|---|---|
  | 1 | `Exercise/DJ.lean`       | Deutsch–Jozsa, parametric `n`, oracle as a gadget parameter |
  | 2 | `Exercise/Grover.lean`   | Grover, one-solution oracle, parametric `n` and iteration count |
  | 3 | `Exercise/MeasAdder.lean`| Gidney's measurement-based-uncomputation adder (GE2021 §measurement) |
  | 4 | `Exercise/Lookup.lean`   | the windowed table lookup (QROM) of GE2021 |
  | 5 | `Exercise/Shor.lean`     | vanilla Shor, assembled from 1–4's machinery |

  Specs: `Exercise/SPECS.md` (one spec, one place — the Lean files CITE, never restate).
  Tutorial: `Exercise/TUTORIAL.tex` (the mathematics, for owner review).
-/
-- ★★★★★★ ONE SYNTAX.  `Exercise/Parser.lean` is the ONLY concrete syntax for `Circ`, and it
-- targets `Circ` DIRECTLY — no surface AST, no elaboration step, no second grammar.
--
-- ⚠⚠ WHAT WAS DELETED, AND WHY.  `Exercise/Core/Syntax.lean` defined `SCirc`, a SECOND surface
-- AST, with `Core/Elab.lean` elaborating it into `Circ`; `Core/{Smoke,Programs2,Programs3,WF,
-- WFDemo}.lean` were its harness, and `Core/{Typed,Linear}.lean` were two FURTHER prototype
-- syntaxes (`Fin`-indexed widths; linear qubit resources).  Four syntax definitions for one
-- language, none of which any `.prog` file could be written in — the shape
-- `one-canonical-proof-path-no-second-rail` forbids, at the syntax level.  All nine modules are
-- deleted.  Their FINDINGS are kept where findings belong: `Exercise/LANGUAGE.md` §6 (`Fin`
-- launders range errors into aliasing; linearity dissolves aliasing and gives nothing for
-- cleanliness), and the two compiled refutations below.  Their MECHANISMS are superseded — the
-- declared width, the declared classical width and the call-site map are now parsed and checked
-- by `Exercise/Parser.lean` §7, and `measure q` makes `Circ.classicalOK` true by construction
-- rather than by a check.
--
-- 2026-08-16, LANE PLACEMENT: the COMPILED REFUTATION of the recorded plan for removing the 68
-- hsep/hdim side conditions, and the honest measurement of what the declared layout DOES buy
-- (19 of 68, not 62).  `normE` and its soundness are all that survives of `Core/Syntax.lean`.
import Exercise.Core.Normalise
import Exercise.Core.PlacementLimit
import Exercise.Core.DeclaredLayout
-- 2026-08-14, LANE DECIDE: LEVEL 2 (registers + affine strided layouts) evaluated by CENSUS, not
-- by assertion.  `WireCensus` walks every wire expression of the five programs and their gadget
-- closures and `#guard`s the classification (exactly ONE is not affine).  `Disjoint` is the
-- decision procedure that census licenses.
import Exercise.Core.WireCensus
import Exercise.Core.Disjoint
-- 2026-08-16, LANE LEDGER: THE ONE STRUCTURAL TRAVERSAL of an elaborated `Circ`.  Eight columns
-- across five files had each re-inducted the same `skip`/`⨾`/`unrollAsc` fold; `Core.Ledger`
-- derives the walk ONCE from a unit and a binary compose.
import Exercise.Core.Ledger
import Exercise.Oracles
import Exercise.Programs
import Exercise.Show
import Exercise.GadgetLibrary
import Exercise.Parser
import Exercise.ParserCheck
-- ★★★★★★ THE `.prog` FILES ARE THE SOURCE.  `Exercise.Programs.<p>` IS the parse of
-- `Exercise/programs/<P>.prog` (`prog_def`, `Exercise/FromProg.lean`) — not a term compared to it.
-- `Exercise/ProgramsQ.lean` §2 does the other half: every `gadget` block equals its canonical
-- library entry, so the WHOLE file is the source rather than only its `program:` section.
import Exercise.FromProg
import Exercise.ProgramsQ
import Exercise.DJ

-- 2026-08-14, LANE SPEC: the five specs as LEAN RECORDS (`GadgetSpec`), so a missing W/S/A/R/N line
-- is a TYPE ERROR rather than an invisible omission.
--
-- ⚠ THESE IMPORTS WERE MISSING, AND THAT WAS THE DEFECT.  Until this line existed, no
-- `Exercise.Spec.*` olean was ever produced: `Exercise.lean` imported none of them and the lakefile
-- declares no glob, so the entire spec column was a CLOSED, UNCOMPILED ISLAND.  Every
-- "builds green / `#verify_clean` ACCEPTS" claim recorded about those six files was a claim about a
-- build that never ran.  This is the same failure class as the untracked artifact — an obligation
-- that cannot be checked is not an obligation — in its build-visibility form.
--
-- Adding them is EXPECTED to redden this target until the specs actually compile.  That is the
-- point: a red build that tells the truth beats a green one that certifies nothing.
import Exercise.Spec.Norm
import Exercise.Spec.DJ
import Exercise.Spec.Grover
import Exercise.Spec.GroverDepth
import Exercise.Spec.GroverIterate
import Exercise.Spec.GroverMcz
import Exercise.Spec.GroverDiffusion
import Exercise.Spec.GroverClosedForm
import Exercise.Spec.Placement
-- ★★★★★ `grover_A` DISCHARGED — Grover is 5 of 6.  Separate module because it is a full
-- transport calculus (`PZ`/`KZ`) over the lowering, not an addition to Grover.lean's columns.
-- ★★★★★ `BandSpan` PROVED — Grover's L1 loses its last hypothesis.
import Exercise.Spec.GroverBandSpan
import Exercise.Spec.GroverAncilla
-- ★★★ `grover_S` levels: L2 (state ⟶ amplitudes) and the record-band read-off.  L1 is
-- `GroverIterate` (unconditional via `GroverBandSpan`), L3 is `GroverClosedForm`.
import Exercise.Spec.GroverL2
import Exercise.Spec.GroverRead
import Exercise.Spec.GroverBridge
import Exercise.Spec.GroverInit
import Exercise.Spec.GroverAssembly
-- ★★★★★★ `grover_S` DISCHARGED — Grover is 5 of 6.  Only `grover_R_count_symbolic` remains, and
-- `Grover.lean` §8 keeps that deliberately FALSE at `rknown := []`.
import Exercise.Spec.GroverSClose
import Exercise.Spec.MeasAdder
-- ★ MeasAdder's two obligation columns.  These were written, compiled and left UNTRACKED in
-- `.refactor/`, so `lake build Exercise` covered NONE of them and the exercise read as 0 of 10.
-- Wiring them in is what makes their four discharged hypotheses part of the suite's green.
import Exercise.Spec.MeasAdderStructure
import Exercise.Spec.MeasAdderResource
-- ★★★★★ `measAdder_R_depth` DISCHARGED — MeasAdder is 5 of 10.
import Exercise.Spec.MeasAdderDepth
import Exercise.Spec.MeasAdderSpace
-- ★★★★★★ `hS`’s QUANTUM half CLOSED — `measAdder_hS_of_classical` reduces the last hard
-- MeasAdder obligation to a bit-function statement.
import Exercise.Spec.MeasAdderState
-- ★★★★★★ `measAdder_classical_S` DISCHARGED — and with it `hS`, `hNmoves` and `A`'s per-branch
-- half `A1`.  MeasAdder is 9 of 10; only `measAdder_A`'s SECOND conjunct `A2` (the
-- outcome-averaged channel clause, ∀ ρ) is still an open hypothesis.
import Exercise.Spec.MeasAdderClassical
-- ★★★★★★ `measAdder_A2` DISCHARGED — the outcome-averaged channel clause, ∀ ρ, no precondition —
-- and with it `measAdder_A` and `measAdderSpecProved : GadgetSpec`, an INHABITED record.
-- MeasAdder is 10 of 10.  Separate module because it is a second transport calculus over the
-- lowering (`CZc` creates the zero at the release cell, `GroverAncilla`'s `PZ`/`KZ` carries it
-- through the tail), not an addition to any existing MeasAdder column.
import Exercise.Spec.MeasAdderAncilla
import Exercise.Spec.Lookup
-- ★★★★★ Lookup's STRUCTURAL, N and A-from-S column.  `segCall_OKb` is an induction on the
-- `unaryQROMSegCoh` RECURSION (not a `#guard`), and off it: `lowers` and `loopsLive` ∀-parametric,
-- `lookup_N` CLOSED, and `A_holds` reduced to `S_holds`.  Four of `LookupObligations`' SEVEN
-- fields; `S_holds`, `R_holds`, `R_depth_holds` remain.
import Exercise.Spec.LookupStructure
import Exercise.Spec.Shor
-- ★ `shor_N_refuted` is now DISCHARGED (`W6` excludes the degenerate base `a ≡ 1 (mod N)`, at
-- which the do-nothing program used to satisfy `S`).  `shorSpec` stays UNINHABITABLE — the
-- blocker moved to slot 5, `shor_R_holds`.
import Exercise.Spec.ShorNF4
-- ★★ The slot ledger, the post-`W6` vacuity audit, and the CORRECTED `R` adjudication: the
-- blocker is `xCtrlCost`'s DOMAIN, not the program (Shor's modexp cell LOWERS at every `dim` and
-- is `rfl`-identical to the FROZEN `shorProgram`'s own stage).  Also discharges
-- `shor_loopsLive_source` and reduces `shor_S_holds` to one named rail bridge.
import Exercise.Spec.ShorSlots
-- ★★★★★★ SLOTS 1 AND 2 DISCHARGED — `shor_lowers` and `shor_loopsLive`, ∀-parametrically, by the
-- 25-gadget `_defines`/`_elab_GA` ledger over `Exercise.Programs.shor`'s call closure.  ⚠ This is
-- also what REMOVES A VACUITY: `shor_S_holds` and `shor_A_holds` are guarded by
-- `shorLower dim env = some C`, and until `shor_lowers` landed a lowering that refused everywhere
-- would have discharged both for free (`ShorSlots` §2.4).
import Exercise.Spec.ShorStructure
