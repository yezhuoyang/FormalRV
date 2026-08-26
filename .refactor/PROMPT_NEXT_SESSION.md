# THREE ROWS LEFT — ALL THREE PROVED AT A POINT, ALL THREE BLOCKED ON THE SAME THING

You are continuing formal verification of the **QParam** (circuits) / **QParamSpec** (specs) corpus
at `c:\Users\yezhu\Documents\FormalRV`.

## ⚡ STATE (2026-08-25, end of session): **66 of 69**

`gadgetPaper` and **`shor`** both closed this session. Only `40_Lookup.prog`'s three rows remain,
and every one of them has its obligation **PROVED as a closed Prop, no hypotheses, against the real
lowering** — at a pinned context. What is left is generalisation, and it is ONE obstruction.

| row | proved | pinned at | non-degenerate? |
|---|---|---|---|
| `lookup` | `LookupD1Run.lookup_row_at_d1` | d=1, W=2, dim=6, `T=[1,2]` | ✅ **YES** — address-dependent Toffoli pair |
| `unaryQROMSegCoh` | `SegCohD2Run.unaryQROMSegCoh_row_at_d2` | d=2, W=2, dim=10, `T≡1` | ❌ **NO** — see §1c |
| `unaryQROMCoh` | `SegCohD2Run.unaryQROMCoh_row_at_d2` | same (free from the sibling) | ❌ **NO** |

## §0 FIRST FIVE MINUTES
1. `git log -15`. Other sessions commit constantly and **the tree is often not quiescent** — I hit
   32 lake + 31 lean processes from other sessions, and `lake build` failed four times in a row on
   oleans being deleted mid-write before winning on the fifth. If a build fails with
   `object file '….olean' … does not exist`, that is CONCURRENCY, not your change. Retry in a loop.
2. `python scripts/survey_basis_rows.py` — read counts, attribute any delta (§1).
3. Read: `the-ledger-counts-text-not-builds`, `unsatisfiable-hypothesis-passes-every-gate`,
   `conjugation-predicates-are-phase-blind-but-control-is-not`,
   `shor-goal2-zeroat-is-one-sided-not-a-sigma-gap`, `prog-edit-does-not-invalidate-the-olean`.

## §1 ⚠⚠ THE LEDGER: THREE THINGS IT CANNOT SEE, AND ONE IT MISSES ENTIRELY

`survey_basis_rows.py` counts a row PROVED when a `<block>_correct` theorem applies `specTriple` to
that block's `Req`. It does **not** check hypotheses, does **not** check generality, and counts
theorems in files **that do not compile** (it counted 5 rows from a file with 4 errors today).
Every legitimate `<block>_correct` here is GENERIC in `c : Ctx`, `dim` and the block's parameters.
⇒ the three Lookup theorems above are `_row_at_dN`, NOT `_correct`. Renaming them without
generalising would inflate the count.

⚠ **AND IT MISSES PROVED ROWS TOO.** It only scans lean files that THEMSELVES bind a `Corpus/`
`.prog`. `shor_correct` was proved and UNCOUNTED until `RowClose.lean` got its own
`qparmspec_def` + a `rfl` pin (`shShorReqRow_is_the_corpus_req`). If you prove a row in a new file,
**bind the block in that file** or the ledger will not see it.

## §1c ⚠⚠⚠ THE ONE OBSTRUCTION LEFT: `T ≡ 1` IS LOAD-BEARING, AND IT IS PROVED

`ListDriverLane.ctx2` pins the QROM table to a CONSTANT (`arrs := [("T", fun _ => 1)]`,
`aenvT := [("T", fun _ => 1)]`). At a constant table `xorLow(W, y, u*T[…])` does not depend on the
address, so the seg/coh block's data action collapses to a single `CNOT(6,4)`
(`SegCohD2Run.outVec_is_cnot`) — and measured, a bare `Com.embedU (BaseUCom.CNOT 6 4)` satisfies
the SAME `specTriple` at every admitted point, residual exactly `0.0`.

**`SegCohGeneric.lkSeg_leaves_differ_at_a_nonconstant_table` proves the table is load-bearing**
(`decide`): at `T ≡ 1` all four leaves are `CX(·,4)`; at `T = [1,2,2,2]` the leaves at base 1,2,3
are `CX(·,5)`. The exact obstruction: `branch0g`/`branch1g` collapse the five-gate prefix because
BOTH sub-blocks contribute the SAME involutive `L`. The induction carries verbatim for any such
`L` — but NOT when `L₀ ≠ L₁`, which is precisely a non-constant table.

⇒ **freeing `d` alone is NOT enough.** The debt is `d` AND `T` AND `W`.

## §1b HOW TO FINISH, CONCRETELY

**The depth induction already exists**: `SegCohGeneric.segChan_run`, generic in
`d, dim, addrB, ancB, tg, ct, cb`, with `recBand`, `mix`/`mix_append`, and `XCov` (the "another
sub-block's record wire is invisible to this one" step that makes the recursion compose).
`segChan_c_eval_eq_lkSegC` proves it is channel-equal to the REAL lowering, not a lookalike.
Two named residuals remain, both shown satisfiable at d=2: `segChan_is_the_lowering` (the
elaborator at symbolic `d`) and `lkSeg_spec_side_generic` (the spec side at symbolic `d`).

**The non-constant-table case is already worked once** — in `LookupD1Run.lean`, where `T = [1,2]`
forces `dataF`/`wD`/`vU2` in place of the CNOT. That is the template for redoing `block_run_g` with
`L₀ ≠ L₁`. Do that first; it is the actual mathematics, and everything else is assembled.

⚠ `elabAt` cannot produce a ground term at symbolic `T` at all — the base case is
`for 0≤j<W: if (T[…] >> W-1-j) % 2 = 1: CX(…)`, so the circuit SHAPE is a function of `T`'s bits.
Genericity in `T` therefore has to go through a `wordPop(W,T[k])`-long fold whose spec-side partner
is the `xorLow` recursion, not through a fixed gate product.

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
