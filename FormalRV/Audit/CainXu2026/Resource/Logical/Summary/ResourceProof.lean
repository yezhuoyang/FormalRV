/-
  FormalRV.Audit.CainXu2026.ResourceProof — ★★★★★ **CAIN–XU's `resource` COLUMN, GADGET BY GADGET.**

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean.  After editing
  `CainXu2026.prog`, change THIS file (not just `touch` it: lake hashes content) or the
  constants below silently keep the OLD parse.

  ## ★★★ THE CANONICAL PATH, AND NOTHING ELSE

  Every theorem here is one of exactly two shapes, both already in the tree:

    `specCostOK <parsedReq> cxDefs 64 <ctx> <cost>`     -- the parsed `resource` block holds of a cost
    `SpecCost env aenv <circ> <parsedReq> cxDefs 64 <ctx>`  -- …AND the circuit prices to it

  The second is `QParamCompose.lean`'s **welded** judgment,
  `∃ cost, Circ.cost? env aenv circ = some cost ∧ specCostOK …`.  ⚠⚠ THE `∃` IS LOAD-BEARING:
  `Circ.cost?` is `none` on any un-inlined `.call`, so a `∀`-shaped wrapper is satisfied by a
  program that REFUSES TO PRICE.  `FormalRV.Examples.MeasAdder.Parsed.lean` records that trap; do not restate the
  column without the weld.

  ## ★★ WHAT IS REUSED — the lane supplies no calculus of its own

  `SpecCost.intro` / `.seq` / `.unrollAsc` / `.conseq` (`QParamCompose.lean` §3) are the whole
  composition story, and they mention no lane: `p`, `q`, the blocks, the environment and the
  context are all arbitrary.  A lane's ONLY input is `ResourceSum` / `ResourceScale` — arithmetic
  facts about what two or three parsed lines READ TO, discharged by `push_cast`/`omega`.
  ⇒ nothing in this file re-derives a cost walk, a loop rule, or a sequence rule.

  ## ⚠⚠ NINE KEYS, NOT FIVE — and only five are constrained

  `MeasAdder.prog` writes five `resource` keys; **Cain–Xu writes nine** (`toffoli t clifford rot
  meas depth width ops qubits`), so every `rcases` chain below is nine long.  `specCostOK`
  constrains only the first five — `depth`/`width`/`ops`/`qubits` are `True` — which is why each
  proof ends in four `trivial`s.  ★ That asymmetry is `speccostok-checks-five-of-ten-reskeys`, and
  it is the honest reading: **this file does NOT prove the depth, width, ops or qubit columns.**

  ## ★ THE NUMBERS WERE CHECKED AGAINST THE FROZEN LEAF COSTS BEFORE BEING WRITTEN

  `xCtrlCost 2 = some { t := 7, toff := 1 }` (`GateLang.lean:2081`, FROZEN) and
  `xCtrlCost 1 = hCtrlCost 0 = some { cliff := 1 }` (`:2078`, `:2084`).  A body of `n` `CCX`s
  therefore costs `{ t := 7*n, toff := n }`, which is exactly what `qclaInitG`'s shipped line says
  (`toffoli: n, t: 7*n`).  The spec was not adjusted to fit a proof; it already agreed.

  No `sorry`, no `axiom`, no `native_decide`.

  ## ★★★ 2026-08-26 — **THIS FILE IS NOW A THIN RE-EXPORT.**

  The 9,482 lines below were one module until 2026-08-26.  They are now seven, under
  `FormalRV/Audit/CainXu2026/Resource/`, chained in the order the proofs depend on each other:

    Bindings.lean    §1-§3    the context, the parse pins and the cost witnesses.
    Leaves.lean      §4-§9    the leaf columns, welded, with their `*_defines` pins, pricing
                              lemmas, anti-vacuity witnesses and negative controls — plus §8, the
                              REFUTATION and its resolution (the circuit moved, the lines did not).
    Composites.lean  §11-§13  `cxExpMeasure` (the first MEASURING column), `relocAdder` (the first
                              composite, and the first `define`-valued line), `cPrepConst` /
                              `cPrepMasked` (the first data-dependent columns).
    Loops.lean       §15-§18  the carry tree, Draper out-of-place, Draper
                              mod-2ⁿ in-place, the runway adders.
    MulSigma.lean    §19      `mulInPlaceConst` / `cosetPrepFromZero` — the Σ over a MOVING
                              constant, including the `low`-wide family from `00143407`.
    Program.lean     §20-§21  the whole-program column `cainxu2026`, its controls, and §21j's two
                              retractions of the admissibility point.
    Status.lean      §10      what remains and why, and the `#print axioms` block.

  ⚠ NOTHING MOVED NAMESPACE.  Every declaration is still
  `FormalRV.Audit.CainXu2026.ResourceProof.*`, and importing THIS module still brings all
  thirty-three columns into scope, so `FormalRV.lean` and every `scripts/Probe*` is unaffected.

  ⚠ ONE `private` WAS DROPPED, AND ONLY ONE: §17's `look_n1p` is spent by §19, and a `private`
  cannot cross a module boundary.  The split is what made that crossing visible; the statement and
  proof are unchanged.

  ⚠ THE ANTI-VACUITY WITNESSES AND NEGATIVE CONTROLS WERE **NOT** GATHERED INTO A `Controls.lean`.
  They stay beside the column each one guards.  `specCostOK` is not conditioned on `requires`, so a
  column can be simultaneously true and vacuous; the only place a reader can check that it is not
  is next to the statement.

  ⚠ THE COUNT DID NOT MOVE: thirty-three `*_R_count_parsed_holds` before the split, thirty-three
  after.
-/

import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Bindings
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Leaves
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Composites
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Loops
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.MulSigma
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Program
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Status

-- reparse-2026-08-29
