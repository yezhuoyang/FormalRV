/-
  FormalRV.Audit.GidneyEkera2021.ResourceProof — ★★★★★ **GE2021's `resource` COLUMN, GADGET BY
  GADGET, AND THE PAPER'S OWN ESTIMATOR AS THE OBLIGATION.**

  ⚠ REBUILD MARKER 2026-08-25/b: a `.prog` edit does NOT invalidate this olean (lake does not track
  `.prog`, and `touch` does not help — it hashes content).  After editing `60_GE2021.prog`, change
  THIS file or every constant below silently keeps the OLD parse.

  ## ★★★ WHAT THIS FILE IS

  The first resource columns proved for `60_GE2021.prog`, on the canonical path and nothing else —
  `FormalRV/Audit/CainXu2026/ResourceProof.lean` is the template and every lemma shape here is one
  of its two:

    `specCostOK <parsedReq> geDefs 64 <ctx> <cost>`         -- the parsed block HOLDS of a cost
    `SpecCost env aenv <the elaborated CALL> <parsedReq> …` -- …AND the circuit PRICES to it

  ⚠⚠ THE `∃` INSIDE `SpecCost` IS LOAD-BEARING: `Circ.cost?` is `none` on any surviving `.call`, so
  a `∀`-shaped wrapper would be satisfied by a program that REFUSES TO PRICE.  §5 checks that
  refusal on this file's own subject terms rather than asserting it.

  ## ★★ NOTHING IS RE-DERIVED

  `SpecCost.intro` and `Grover.cost_unrollAsc_const` are the whole calculus, and they mention no
  lane.  This file contributes no cost walk, no loop rule and no leaf cost.

  ## ⚠⚠ WHICH KEYS ARE ACTUALLY PROVED — SAID BEFORE ANY NUMBER IS QUOTED

  `specCostOK` constrains **five** keys (`toffoli t clifford rot meas`); `depth`, `width`, `ops`,
  `qubits` read as `True`, which is why the `rcases` chains below end in `trivial`s.  **This file
  does NOT prove the depth, width, ops or qubit columns of anything.**  `depth` would need
  `specLayeringOK` (`MeasAdderParsed.ma_R_depth_parsed_holds` is the worked example); the other
  three have no checker in the tree.

  ★ THE BLOCKS DO NOT ALL DECLARE THE SAME KEYS, and the chains differ accordingly — measured off
  the artifact, not assumed: `hadamards` and `holdCtrl` declare 9, `copyWindowTo` 8,
  `gExpAllMeasure` 6.  A uniform nine-long chain would simply not have closed.

  ## ★ THE LEAF COSTS ARE QUOTED, NOT INVENTED

  `xCtrlCost 0 = xCtrlCost 1 = hCtrlCost 0 = some { cliff := 1 }` and
  `Circ.costN? 0 … (.measure _ _) = some { meas := 1 }` (`QParam/GateLang.lean:2007`).  A body of
  `n` `H`s therefore costs `{ cliff := n }`, which is what the shipped `resource` line already
  said — the spec was not adjusted to fit a proof.

  No `sorry`, no `axiom`, no `native_decide`.

  ## ★★★ 2026-08-26 — **THIS FILE IS NOW A THIN RE-EXPORT.**

  The 9,820 lines below were one module until 2026-08-26.  They are now seven, under
  `FormalRV/Audit/GidneyEkera2021/Resource/`, chained in the order the proofs depend on each other:

    Bindings.lean    §1-§4    the `prog_env` / `qparmspec_def` bindings, the context, the parse
                              pins and the cost witnesses.  ⚠ THE `.prog` REBUILD MARKER LIVES
                              THERE NOW — that is the file to touch after editing `60_GE2021.prog`.
    Leaves.lean      §5-§7    `hadamards` `holdCtrl` `copyWindowTo` `gExpAllMeasure`, welded, plus
                              their anti-vacuity witnesses and negative controls.
    Composites.lean  §8-§13   the `gRunwayAdd` deviation and its retraction, `readout`,
                              `gRunwayAdd`, `powerProduct`, `maskedPhaseFlips`.
    Status.lean      §10″/§10′/§10  what is and is not done, the two SUPERSEDED counts kept so the
                              correction is readable, and the `#print axioms` block for §1-§13.
    Loops.lean       §14-§18  `mulInPlaceConst`, `unaryQROMSegCoh`, `mulFromLowConst`,
                              `cosetPrepFromZero` (retracted in §14j, re-closed in §17), `gIdealIQFT`.
    Chain.lean       §19-§23  `ge2021Unlookup` → `gLaRunwayAt` → `gLaRwAtLoaded` →
                              `gMultiplyAddRwLoaded` → `gModExpIdealLoaded`.
    Program.lean     §24      `ge2021Ideal`, the whole-program column.

  ⚠ NOTHING MOVED NAMESPACE.  Every declaration is still
  `FormalRV.Audit.GidneyEkera2021.ResourceProof.*`, and importing THIS module still brings all
  nineteen columns into scope, so every existing importer and every `scripts/Probe*` is unaffected.

  ⚠ THE ANTI-VACUITY WITNESSES AND NEGATIVE CONTROLS WERE **NOT** GATHERED INTO ONE FILE.  They
  stay beside the column each one guards.  `specCostOK` is not conditioned on `requires`, so a
  column can be simultaneously true and vacuous; the only place a reader can check that it is not
  is next to the statement.  A `Controls.lean` would have made all nineteen of them harder to find,
  not easier.

  ⚠ THE COUNT DID NOT MOVE: nineteen `*_R_count_parsed_holds` before the split, nineteen after.
-/

import FormalRV.Audit.GidneyEkera2021.Resource.Bindings
import FormalRV.Audit.GidneyEkera2021.Resource.Leaves
import FormalRV.Audit.GidneyEkera2021.Resource.Composites
import FormalRV.Audit.GidneyEkera2021.Resource.Status
import FormalRV.Audit.GidneyEkera2021.Resource.Loops
import FormalRV.Audit.GidneyEkera2021.Resource.Chain
import FormalRV.Audit.GidneyEkera2021.Resource.Program

-- reparse-2026-08-29
