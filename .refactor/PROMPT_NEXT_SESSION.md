# CLOSE THE LAST FOUR ROWS OF THE 69-BLOCK CORPUS

You are continuing formal verification of the **QParam** (circuits) / **QParamSpec** (specs) corpus
at `c:\Users\yezhu\Documents\FormalRV`.

## THE GOAL

The design corpus is **65 of 69 proved**. Close the remaining **four**:

| row | file | what it actually needs |
|---|---|---|
| `lookup` | `40_Lookup.prog` | circuit work — the driver exists |
| `unaryQROMSegCoh` | `40_Lookup.prog` | ONE equation on the channel at `d = 2`; then generalise in `d` |
| `unaryQROMCoh` | `40_Lookup.prog` | the same, over the full `2^d − 1` record band |
| `shor` | `50_Shor.prog` | Goal 2 — and its diagnosis has CHANGED, see §5 |

⚠ **THE LEDGER'S DENOMINATOR IS NOT 69.** The three PAPER lanes (`80_CainXu2026` 33,
`70_Gidney2025` 25, `60_GE2021` 19) make `survey_basis_rows.py` report out of **146**. Those 77 are
not your task unless the owner says so.

## §0 FIRST FIVE MINUTES

1. **`git log -10`** — other sessions commit on top of you constantly. **20+ commits landed during
   the previous session, and one of them swept two of my edits into someone else's commit.** Never
   blame your own change before checking. Put rationale in the DOCSTRING, not only the commit
   message — a docstring travels with the code no matter whose commit carries it.
2. `python scripts/survey_basis_rows.py` — read the counts, **and attribute any delta** (§1).
3. `lake build FormalRV.QParamSpec.Corpus.Rail` — confirm you start green.
4. Read these memories in full: `spectriple-none-arm-is-known-wrong-and-never-fixed`,
   `shor-goal2-zeroat-is-one-sided-not-a-sigma-gap`, `the-ledger-counts-text-not-builds`,
   `a-definition-can-have-a-rfl-twin-that-no-census-finds`,
   `prog-edit-does-not-invalidate-the-olean`.

## §1 ⚠⚠ THE LEDGER COUNTS **TEXT**, NOT BUILDS — AND NEVER READS HYPOTHESES

Two independent leaks, both of which fired on 2026-08-25:

1. **It counts theorems in files that do not compile.** Mid-session the total jumped 71 → 77 while I
   had closed exactly ONE row. The other +5 was a concurrent session's uncommitted `qclaFanout`
   block in `Audit/CainXu2026/SemanticProof.lean` — **4 errors, does not build.** Counted anyway.
   ⇒ never quote a ledger delta without attributing it.
2. **It never inspects hypotheses.** It matches the stem `<block>_correct` and checks the statement
   applies `specTriple` to the `Req`. A theorem that assumes the hard half still reads as CLOSED.
   The previous session's draft `shor_correct` did exactly that; I renamed it
   `shor_row_given_all_bands` before landing.

⇒ **Naming a theorem `<block>_correct` is an assertion to the ledger. Earn it.** `_of_run`,
`_given_all_bands`, `_row_one_goal` are all fine and are used deliberately in the tree.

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
* `lkSeg_row_at_d2_of_run` — `unaryQROMSegCoh` at `d = 2` from ONE hypothesis, an equation on `C`.
  ★ Both sides measured off the parse at one point: the wires the `ensures` does not name and the
  record slots the ELABORATED CIRCUIT writes are BOTH `[7,8,9]`.

**What is left:** prove that hypothesis. ⚠ **TEST IT NUMERICALLY FIRST** (§6). Then generalise in `d`.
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

### WHAT IS ACTUALLY LEFT — plumbing, and it is named
Everything reduces to `OuterRelabel dim C_loop g` for the controlled-modmult loop:
* **(G2-1)** `Com.control?` has no adequacy theorem. The LEAF is done —
  `QPE/ControlCompileAdequacy.lean:73 control_compile_adequate` gives
  `uc_eval (control q u) = pad_u q proj0 + pad_u q proj1 * uc_eval u`. What is missing is the
  `useq` lift. ★ `OuterRelabel` is the right target because it is CLOSED UNDER `useq`
  (`outerRelabel_useq`), so the lift is done ONCE, at the leaf.
  The sketch: with `M = P₀ + P₁·U` and `q ∉ u.support`, `M·|f⟩ = |if f q then g f else f⟩` — the
  `f q = false` branch dies under `P₁` because `u` cannot move `q`. The `useq` step needs
  `∀ f, g f q = f q` carried through the induction, or the composition is FALSE.
  `GroverAncilla.lean:364 freshC_control?` is the same four-arm induction with another conclusion.
* **(G2-2)** `.embed`'s transport is `pureOf → pureOf`; it needs upgrading to `OuterRelabel`.
  Claimed to be `conj_outer_product₂` for `conj_outer_product` and nothing else — TEST THAT.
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
