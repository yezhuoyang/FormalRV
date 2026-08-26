# CLOSE THE LAST FOUR ROWS — AND THREE OF THEM ARE NOW ONE STEP AWAY

You are continuing formal verification of the **QParam** (circuits) / **QParamSpec** (specs) corpus
at `c:\Users\yezhu\Documents\FormalRV`.

## ⚡ STATE, PRECISELY (2026-08-25, end of session)

**65 of 69 counted.** The four open rows are no longer open in the same way:

| row | what is PROVED today | what stands between it and the ledger |
|---|---|---|
| `unaryQROMSegCoh` | `SegCohD2Run.unaryQROMSegCoh_row_at_d2` — **closed Prop, no hypotheses**, against the REAL lowering | **generalise `ctx2` in `d` AND `T` AND `W`** — ⚠ see §1c, `d` alone is NOT enough |
| `unaryQROMCoh` | `SegCohD2Run.unaryQROMCoh_row_at_d2` — same, and it came FREE from the above | the same, and it inherits the SAME degeneracy |
| `lookup` | `LookupD1.lookup_row_of_residual` + `lookupResidual` (d=1, dim=6, a NINE-op circuit, numerics true) | **discharge `lookupResidual`** — strictly easier than the sibling: ONE measurement, not three |
| `shor` | Goal 1 closed; **(R2) closed at GENERIC `m,bits,N,a,ainv`**; both transports built | **wire them** — `R2_Residual` |

⚠ **THE LEDGER STILL READS `40_Lookup 0 of 3` AND `shor` OPEN, AND THAT IS CORRECT.** Nothing got a
`_correct` name it does not deserve — see §1, which is the most important section in this file.

## §0 FIRST FIVE MINUTES
1. `git log -15` — other sessions commit constantly; two of my edits were swept into another
   session's commit today. Put rationale in DOCSTRINGS, not only commit messages.
2. `python scripts/survey_basis_rows.py` — read the counts, **and attribute any delta** (§1).
3. `lake build FormalRV.QParamSpec.Corpus.Rail` — confirm you start green.
4. Read: `the-ledger-counts-text-not-builds`, `unsatisfiable-hypothesis-passes-every-gate`,
   `conjugation-predicates-are-phase-blind-but-control-is-not`,
   `shor-goal2-zeroat-is-one-sided-not-a-sigma-gap`, `prog-edit-does-not-invalidate-the-olean`.

## §1 ⚠⚠⚠ THE NAMING RULE — IT IS WHY THE LEDGER HAS NOT MOVED

`survey_basis_rows.py` counts a row PROVED when some `<block>_correct` theorem applies `specTriple`
to that block's `Req`. **It never inspects hypotheses, and never inspects how GENERAL the statement
is.** And **every existing `<block>_correct` in this corpus is GENERIC** — quantified over
`c : Ctx`, `dim`, and the block's own parameters (`mcz_correct`, `gidneyInterior_correct`,
`djOracle_correct`, `gadgetPaper_correct`, …).

⇒ **A point instance under a `_correct` name would be counted equal to those 65. It is not equal to
them.** That is why today's two proved Lookup obligations are named `_row_at_d2`.
**Renaming them is the ONLY step between here and the ledger moving — do it when `d` is free.**

Two further things the ledger cannot see, both of which fired today:
* it counts theorems in files that **do not compile** — it counted 5 rows from a file with 4 errors;
* a CONDITIONAL theorem under a `_correct` name reads as closed. A draft `shor_correct` assumed the
  still-open band 2; renamed `shor_row_given_all_bands` before landing.

## §1c ⚠⚠⚠ THE d=2 LOOKUP POINT IS **DEGENERATE** — A SINGLE CNOT SATISFIES THAT ROW

Found by an adversarial re-check of my own landed work, and it is the trap this handoff would
otherwise have walked into.

`ListDriverLane.ctx2` pins far more than `d = 2, dim = 10`. It pins `W = 2`, the whole wire layout,
and — the load-bearing one — **the QROM table to a CONSTANT**: `ListDriver.lean:656`
`arrs := [("T", fun _ => ((1:Nat):ℂ))]`, matched circuit-side by `aenvT := [("T", fun _ => 1)]`.

At a constant table `xorLow(W, y, u*T[tOff+base+k])` **is independent of the address `k`**, so the
block's data action collapses — `SegCohD2Run.outVec_is_cnot` states exactly that:
`outVec = uc_eval (CNOT 6 4) * inVec`. Measured: a bare `Com.embedU (BaseUCom.CNOT 6 4)` — one gate,
no address register, no ancilla, no measurement — satisfies the SAME `specTriple` at every admitted
`(jy < 4, ju < 2)` and six α, **residual exactly 0.0**.

⇒ **Freeing `d` and renaming to `_correct` would put a row in the ledger that a single CNOT
satisfies.** The generalisation must also free `T`, or at minimum instantiate a non-constant one.
★ `LookupD1.lean` (same commit) DID pick `T = [1,2]` and advertises that its two lowered leaves
differ. Apply that standard to the seg/coh lane too.

⚠ Related gap: no theorem anywhere proves `SProp'.holds lkDefs 64 ctx2 lkSegReq.requires` (13
conjuncts). `ctx2` does satisfy them, and `CohD2.lkCoh_requires_holds_at_d2` proves the `lkCohReq`
version (10 conjuncts) — but `ListDriver.lean:647` §5b asserts the seg one in prose. Harmless for
vacuity (`specTriple` never consumes `requires`) but it is asserted and unproved.

## §1b HOW TO FINISH EACH ROW, CONCRETELY

**`unaryQROMSegCoh` / `unaryQROMCoh` — generalise in `d`.** The d=2 proof already found the thing
that makes this tractable: ★ **the outer and inner recursion levels are the SAME LEMMA.** At d=2
the net data unitary at depth d-1 is a single `CX(an,tg)`, so the outer prefix has the same
five-gate shape as the inner one, and **one parametric `block_run` at `(an,ct,ad,tg,r)` is
instantiated three times**. What is missing is only the induction on recursion depth composing
`2^d − 1` of them. The band-side driver is already general:
`ListDriver.satisfiesKetStab_of_full_band` over `allMasks` of a `2^d − 1` band.
⚠ At every level the `when` body's `CZ` is a RELATIVE phase (it depends on the address), not a
global one; `recC5` (`Bd·X_r·Bd = X_r`) is what cancels it. Do not read `H;CX;H` as invisible.

**`lookup` — discharge `lookupResidual`.** Nine ops, one measurement, two branches:
`X 4 ; CCX 4 0 1 ; CX 1 3 ; CX 4 1 ; CX 1 2 ; CX 4 1 ; H 1 ; measure 1 ↦ 5 ; cif 5 {H 0;CX 4 0;H 0;X 1}`.
Copy `SegCohD2Run.lean`'s `block_run` / `branch0` / `branch1` / `recC5` structure verbatim.

**`shor` — wire `R2_Residual`.** Everything else is proved:
`ModexpInduction.shor_hR2` (generic) → `WorkBandLinearity.shorWorkClean_wire_of_R2` →
`ProgramRow.shor_row_one_goal`. What is needed is `OuterRelabel dim C2 (modexpLoop m bits N a ainv m)`
for the real loop, from `ControlLift.outerRelabel_control?` (or the stronger
`ControlMatrixLift.channelDecomp_control?`) plus `SlEmbedClosure.slEmbed_c_eval_outerRelabel`.
⚠⚠ **USE `outerRelabel_control?` FED BY `relabels_gateCom`, NOT `outerRelabel_control?_gate`.**
The `_gate` route goes through `Gate.ctrlBy`, whose `.CCX` arm is `none`; `modmult_MCP_gate 3 3 2 2`
is **722 gates** full of Toffolis, so that route returns `none` and is DEAD here
(`GateLangLower.lean:143-180` says so itself). `Com.control?` works per-`embedU`-leaf via
`BaseUCom.control` and is in range for CCX.
★ `ModexpInduction.ctrlAct c g = ControlLift.ctrlRelabel c g` by `rfl` — the per-trip obligation
IS ControlLift's conclusion.
⚠ `ControlMatrixLift` is imported by NOTHING yet, and needs `Com.LeafWT C` on top of the compile.

## §2 ✅ THE `none`-ARM FLIP IS DONE — DO NOT REDO IT

`specTriple`'s `| none =>` arm is `satisfiesKetStab de fuel c dim post.ket (c_eval C ρin)` —
equality **after forgetting the wires the `ensures` never names**. Landed `2b46b4df` on the owner's
decision. `forgetRest` is built from `Com.meas`, so no partial-trace theory entered the tree. The
old shape is kept under its honest existing name `specTripleTooStrong`.

`gadgetPaper` **CLOSED** by it (`StabArm.gadgetPaper_correct`, generic `n d a cb dim`, axiom-clean).

**What the flip cost, measured — because three sessions of notes priced it wrong:**
* "~11 proved rows re-route" → **ZERO did.** They reach the arm through `specTriple_of_phase_eigen`
  / `_of_conjugation`; repairing those two producers carried every consumer.
  ★ **COUNT PRODUCERS, NOT ROWS.**
* "`SpecTriple.seq` becomes unprovable — a real cost" → true, it gained `hblind` (with `seqFull`
  recovering the old rule when `restWires = []`), but it had **ZERO callers** outside its own file.
  ★ **`grep` the caller count before pricing a rule change.**
* The two things that WERE expensive are the two a caller census cannot find:
  `PPM/Proofs/TransportDriver.lean:59 tripleBody` (a hand-written copy pinned by `:73 := rfl`), and
  StabArm's duplicate `resetAt`/`forgetRest`/`satisfiesKetStab` constants — same bodies, different
  constants, so `isDefEq` gave up until they were deleted. ★ **ONE VOCABULARY PER NOTION.**

## §3 THE LOOKUP LANE (3 rows) — the driver is built; what is left is the channel

`FormalRV/QParamSpec/Corpus/Lookup/ListDriver.lean` (landed `8fbd9fff`) ships, axiom-clean:
* `satisfiesKetStab_of_branches` / `_of_full_band` — the `2^d − 1`-fold driver. §2c derives the
  one-wire `_of_two_branches` as the `|rs| = 1` case, so it SUBSUMES the StabArm version.
* blindness of `forgetRest` at an **arbitrary** member of the rest-band. The head-only lemma is
  never applicable: `restWires` returns ascending order, so the wire the top-level `measure` writes
  is the LAST one.
* BOTH controls — it accepts what full equality refused, and still refuses a real named-wire error.
★ Both sides measured off the parse at one point: the wires the `ensures` does not name and the
  record slots the ELABORATED CIRCUIT writes are BOTH `[7,8,9]`.

⚠⚠⚠ **AND ITS `d = 2` REDUCTION SHIPPED VACUOUS AND WAS DELETED (`6ac4e0cd`) — READ THIS.**
`lkSeg_row_at_d2_of_run`/`_of_branches` quantified their hypothesis `∀ (jy ju : Nat)` **UNBOUNDED**,
because the proof opened `specTriple`'s prefix with `intro jy _ ju _ g` and threw the bounds away.
`specTriple`'s prefix is `∀ y < 2^W . ∀ u < 2 . ∀α`. The `assumes` writes `|u⟩_q[ctlW]` — ONE wire —
so it only sees `Nat.testBit u 0`, while the `ensures` reads bit 1 of `u`: hence
`inVec jy 0 g = inVec jy 2 g` exactly while the targets differ by `1.25e-01`. No `C` satisfied it.
`SegCohD2.lkSeg_run_hypothesis_is_unsatisfiable` proves `∀ C, ¬h`.
★ **WHEN YOU `intro` A BINDER PREFIX, THE BOUNDS ARE PART OF THE CLAIM.**
★★ And the anti-vacuity witness I shipped with it covered only ONE CONJUNCT of the hypothesis, not
that the hypothesis had a MODEL. **An anti-vacuity witness must be about the WHOLE hypothesis** —
exhibit a concrete object satisfying all of it (the corrected `SegCohD2` supplies the real
`elabAt … |>.toBaseCom` channel, not a `∀ C`).

**What is left:** `Corpus/Lookup/SegCohD2.lean` states the whole remaining goal as ONE compiling
`def`, `lkSegResidual`, with `lkSeg_row_at_d2_of_residual` deriving the row from it and
`lkSegC_is_the_lowering` pinning the channel to the REAL lowering. On the correct binder range the
equation is TRUE against that lowering: worst residual `1.8e-16` over 40 points, `3.1e-15` over 240
random-complex-α points, with **eleven controls** (only the band `[7,8,9]` passes). Prove
`lkSegResidual`, then generalise in `d`.
⚠ `lkProgC_pin`: the `.prog` TEXT writes `cb` as `0` but the PARSE carries `ctlW + 1` — the reader
injects the unit's `q:` width into the record-base argument. **Read `cb` off the pin, never off the
source line.**

## §4 ⚠ SPECS THAT DO NOT SAY WHERE THEIR RECORD BAND IS — and one now REPAIRED

Whenever you touch a measuring block, CHECK THE RECORD BAND FIRST. Six were found in one session.
✅ **`shor`'s `requires` was UNSATISFIABLE and is now FIXED** (`6092f1ae`): `∀ r < N` distributed
over a `requires` asserting `0 < r` (via `Order`), so `specSat shShorReq` was vacuously true. The
order condition is a HYPOTHESIS about `r`, so it is now the ANTECEDENT of an implication — which is
what the block meant ("if `r` is the order of `a` mod `N`, then …"), i.e. Shor's theorem. No
language change was needed: the grammar already had `→` (`Parser.lean:902`) and `Order` already
used it. Binder scoping was deliberately NOT touched — 60 of 75 design blocks open with a binder.
Anti-vacuity witnesses shipped: `sh_pre_is_satisfiable` and `sh_antecedent_is_met_at_r_eq_2` (the
second matters — without it, satisfiability could hold only because `BasicSetting` is unmeetable,
which MOVES the vacuity rather than removing it).

## §5 `shor` — GOAL 2, AND THE OLD DIAGNOSIS WAS WRONG

`FormalRV/QParamSpec/Corpus/Shor/ProgramRow.lean` (landed `23a3a8ee`) has the `prog_def shProgC`,
the obligation, bands 1 and 3, `kf_of_straightLine`, **Goal 1 CLOSED** (`shorLoopClean`), and
`shor_row_one_goal` deriving the row from exactly ONE hypothesis, `ShorWorkClean`.

### ✅ `ShorWorkClean` IS **TRUE** — measured, residual EXACTLY 0
Simulated at two independent `requires`-legal settings on the spec's own input. All 16 `nparH`
branches leave all twelve work wires at `|0⟩`; `⟨1|ρ_q|1⟩ = 0/16` exactly (the loop is a basis
permutation, so residuals are rationals, not `1e-16`). The `u < N` obstruction is real and sharp
(`≥ N` → 12–15 of 16 branches dirty, up to `8.75e-01`) but **never reached on the spec's own
input**: `assumes` writes `rev(bits,1)`, so `u₀ = 1` and every cell output is `(a'·u) % N < N`.

### ★★★ THE "NOTHING COMPOSES IT OVER A SUPERPOSITION" BLOCKER DOES NOT EXIST
`Corpus/Shor/WorkBandLinearity.lean` (landed `20972372`) refutes it. **`ShorWorkClean` is a `ZeroAt`
claim, and `ZeroAt dim q ρ` is `proj q dim false * ρ = ρ` — one-sided, hence linear.** The
superposition never has to be reassembled. `zeroAt_outer` needs `u q = false` about the LEFT label
of `|u⟩⟨v|` and nothing about `v`, so the `2^m × 2^m` cross terms cost ZERO hypotheses.
⇒ "carry `u < N` across the superposition" collapses to "∀ x in the support, `g (F x) q = false`" —
a per-BASIS-STATE obligation, the shape `modmult_MCP_gate_apply_encode` already speaks in.
The `nparH` half is DISCHARGED (`bandMat_on_bg` + `nparH_call_lowers`); ⚠ `Ex1.hLayer_lowers` does
NOT apply to a CALL — `elab_call_idM` substitutes arguments as `GExpr.lit`s.

### WHAT IS ACTUALLY LEFT — plumbing, and its REACH IS NOW PROVED IN TERMS
Everything reduces to `OuterRelabel dim C_loop g` for the controlled-modmult loop. Two modules
landed against this (`bd1bd035`, corrected `1f1065ad`) — **neither closes its hole, and each now
carries a THEOREM saying exactly what it does not reach.** Read those before starting.

* **(G2-1)** `Corpus/Shor/ControlLift.lean`. Gives `Com.control?` a semantics **on the phase-free
  basis-permutation fragment** carved out by a new vector-level predicate `Relabels`, with
  `outerRelabel_of_relabels` as the arrow back down to what consumers want.
  ⚠ The MATRIX `useq` lift `(P₀+P₁A)(P₀+P₁B) = P₀+P₁(AB)` — §13c's named missing step — is still
  NOT proved. `control_compile_adequate` is used only at leaves.
  ⚠⚠ **`negI_not_relabels_any` proves the fragment is strictly narrower than `Com.control?`'s
  DOMAIN**: no `g` satisfies `Relabels (embedU negI) g`, yet `negI_in_domain` shows `control?`
  accepts that term. A Hadamard body too (`h_in_domain`). For a `Gate` tree the `hrel` slot is free
  (`relabels_gateCom`); **for any other body shape the obligation got HARDER**, since `Relabels` is
  strictly stronger than `OuterRelabel`.
  ★ Do NOT try the obvious signature — `outerRelabel_is_NOT_enough` REFUTES it. A conjugation
  predicate is phase-blind; a control makes a global phase RELATIVE. Witness `negI = Z;X;Z;X`.
* **(G2-2)** `Corpus/Shor/EmbedOuterRelabel.lean`. The `pureOf → OuterRelabel` upgrade, ∀-offset,
  and it is one identifier: `straightLine_collapses` concludes `c_equiv`, which is FUNCTION
  equality, so `congrFun` fires at any density matrix — the `pureOf` restriction was only ever in
  the leaf lemma cited afterwards. Nothing traded away (`*_pureOf_recovered`), and the upgrade is
  STRICT (`outerRelabel_strictly_stronger_than_pureOf`, via the full-dephasing channel).
  ⚠⚠ **BUT IT DOES NOT REACH `modMulMCP`, AND THAT IS PROVED.**
  `modMulMCP_shape_is_never_straightLine` : `straightLine (seq A (seq (embed o B) C)) = false` at
  ALL `A B C o` — which IS modMulMCP's elaboration (`Proof.lean:7733`). So its `hfrag` slot there
  is a proof of `false = true`. **(G2-2) asked for a fragment CLOSED UNDER `.embed`; that closure
  is the residual.** `fragment_is_broad_except_for_embed` shows the limit is `.embed` specifically.
* **(R2)** only then the per-`x` modexp induction, carrying `u_j = a^(x mod 2^(j+1)) mod N < N`.

⚠ Two other named blockers were REFUTED with compiling Lean: the outer `@shift(m)` transport EXISTS
(`CircTwoRailBridge.embed_c_eval_pureOf`, ∀-offset, already consumed by `modMulMCP_channel`), and
the `!rev!`/`Circ.inv` uncompute route is DEAD — `50_Shor.prog` has no `!rev!` and `Circ.toBaseCom`
REFUSES `.inv` outright.

## §6 METHOD — WHAT ACTUALLY WORKS HERE

* **NUMERICALLY TEST A SPEC BEFORE PROVING IT.** Every construction built after a numerical test
  compiled first try. `sh_pre_is_satisfiable` was hand-written and compiled first try because the
  witness had been arithmetically checked first. If a spec is FALSE, saying so with numbers is worth
  more than a proof.
* **`#eval` THE ARM BEFORE FILING A ROW UNDER A BLOCKER.** `asWriter` returns `none` iff the ket is
  a **Σ-SUM**, not because the block measures.
* **A "STRUCTURAL BLOCKER" IN A DOCSTRING IS A HYPOTHESIS.** Five have now been refuted by testing
  them, including this file's own §5.
* **VERIFY AGAINST THE BUILT OLEAN.** ⚠⚠ And `lake env lean <F>` is **NOT** sufficient: it re-reads
  only the `prog_def`/`qparmspec_def` lines written in `F` itself. After editing `50_Shor.prog`,
  `lake env lean` on `ProgramRow.lean` reported 0 errors *including on a theorem the edit was
  designed to falsify*, because `shShorReq` came from `Shor/Proof.olean`. **Delete the olean of the
  module that owns the `qparmspec_def`** — often not the file with your theorem in it.
* **`lake build … | tail` REPORTS TAIL'S EXIT CODE.** A trailing `grep` does the same.
* **COMMIT THE MOMENT A STEP VERIFIES**, by explicit path, never `-a` (the index is shared).
  Untracked files are the highest risk — this tree has lost hours to one.
* Agents: fan out READ-ONLY, forbid `lake build` (it takes a global lock others share), require
  COMPILING Lean plus `#print axioms`, and **re-verify their work yourself before believing it**.

## §7 WHAT LANDED LAST SESSION

`2b46b4df` the `none`-arm flip + `gadgetPaper` (64 → 65) · `23a3a8ee` the `shor` program row, Goal 1
closed · `6092f1ae` `shor`'s unsatisfiable `requires`, repaired with witnesses · `8fbd9fff` the
Lookup list driver against the corrected arm · `20972372` the work-band linearity result that
dissolved Goal 2's superposition blocker.
