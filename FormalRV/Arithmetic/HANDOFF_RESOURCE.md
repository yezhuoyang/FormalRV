# NEXT SESSION — FINISH THE RESOURCE COLUMN, THEN THE SEMANTIC ONE

**Your goal: every gadget under `FormalRV/` carries a spec, and every spec is DISCHARGED.**
Resource first, semantics second. Consolidate the unique proof path as you go — that is not a
side quest, it is the thing that makes the campaign finite.

Session of 2026-08-24 took the resource column from **0 proved to 53**. This is what it learned.

---

## 0. RUN THESE FIRST — do not trust any number below

```
grep -rn "theorem.*_specCostOK" --include=*.lean FormalRV/Arithmetic/ | wc -l   # expect 53
grep -rn "theorem.*refutes"     --include=*.lean FormalRV/Arithmetic/ | wc -l   # expect 91
PYTHONIOENCODING=utf-8 python scripts/check_arith_progs.py                      # expect 16/16
python scripts/check_orphan_docstring.py                                        # expect 0
```

⚠ **`FormalRV.QParamSpec` IS RED AT HEAD AND IT IS NOT YOURS.**
`ParserCheck.lean:613` — *clause-(1b) control (read a slot the CALLEE wrote): expected accepted,
got slotReadBeforeWrite*. It fails standalone. Looks like fallout from the `recWrites` `.call`-arm
change. **Until it is fixed the aggregator gate is unavailable to everyone**, so "my module builds"
is a weaker signal than usual — build your module by name.

---

## 1. THE STATE OF THE OBLIGATION — read this before planning anything

| column | definition | proved rows |
|---|---|---|
| `specCostOK` (resource) | `QParamMeaning.lean:728` — an **equality** against `Circ.cost?` | **53** |
| `specTriple` (state) | `QParamMeaning.lean:~690` | 6 |
| `specSat` (state ∧ cost) | `QParamMeaning.lean:746` | **0 — zero uses repo-wide** |
| `outcomes` | not inside `specSat` at all | 0 |

⚠⚠ **`specCostOK` CONSTRAINS FIVE KEYS** — `toffoli`, `t`, `clifford`, `rot`, `meas`. `ops`,
`qubits`, `depth`, `toffdepth`, `width` dispatch to `True`. Every `trivial` in the 53 columns is a
key that is **decoration, not a claim**. "The resource column is closed" means five keys. Closing
the rest is a change to `QParamSpec` itself and it is a real, scoped piece of work.

---

## 2. THE RESOURCE COLUMN — SIX PIECES PER ROW, AND FIVE OF THEM CAN BE FAKED

```lean
g_resource_is_the_parse    -- `gR.resource = [...] := rfl`      anti-drift pin
g_resource_is_not_empty    -- ⚠⚠ `specCostOK` is `∀ (k,v) ∈ resource, …`; an EMPTY list
                           --    holds of EVERY cost. Without this the column is green and dead.
g_cost                     -- `Circ.cost? env [] (elabAt …) = some {...}`   the priced parse
g_specCostOK               -- the column
g_refutes_a_wrong_clifford -- ⚠⚠ at an ARBITRARY `Cost`. Everything else shows the block is
                           --    SATISFIED; only this shows it can REJECT.
#print axioms              -- exactly [propext, Classical.choice, Quot.sound]
```

★ **The resource column is INDEPENDENT of the state column.** `Circ.cost?` walks the elaborated
`Circ` directly — no `toBaseCom`, no `Gate`, no basis action. That is why 53 rows were reachable
while only 6 state rows exist.

### The rules — USE THEM, NEVER WRITE A LOOP INDUCTION

⚠⚠ **THE #1 FAILURE ON THIS TASK.** I wrote `cost_unrollAsc_bitmask`, proved it, confirmed it
axiom-clean — and then found `cost_unrollAsc_sum` fifteen lines above `cost_unrollAsc_const`, on a
rail that had just been consolidated from two inductions to one. **A clean `#print axioms` tells
you a proof is sound; it tells you nothing about whether the lemma should exist.** Deleted.

* `Grover.cost_unrollAsc_sum` — loop, VARYING cell (the general rule)
* `Grover.cost_unrollAsc_const` — loop, constant cell (an instance of the above)
* `Grover.sum_bitmask` / `popcN` — ★ added this session: turns a bitmask cell's componentwise sum
  into `popcN C m * w`, i.e. the `.prog`'s `popc(n,x)`. For every `if (C >> k) % 2 = 1` loop.
* `Core.Ledger.unrollAsc_head_rest` — loop whose FIRST cell differs (`if i ≠ 0 then … else …`)
* `MeasAdder.cost_unrollAsc_head_rest` — the `Cost`-carrier instance of it
* `ExE.unrollDown_eq_unrollAsc_rev` — DESCENDING loops, via reflection. No fourth rule needed.
* `cost_seq` (`QParam/ExC_MeasCif.lean:793`) — sequencing
* `evalF_*_any` (`QParamEval.lean` §1) — ⚠ the PRIMED forms are pinned at literal fuel 64; prefer
  `_any`. `toI_of_natCast_eq` (`:199`) closes each arm.

### Traps already paid for — do not re-pay

* **FUEL MUST BE A NUMERAL.** `elabAt … (F+4) …` does not reduce; the `rfl` then fails with a
  metavariable mismatch that **reads like a wrong cost**.
* **`elabAt` IS `Circ.instantiate` and `simp` WILL NOT UNFOLD IT.** Use `elab_call_idM`, or state
  the row so the term closes.
* **`rw [evalF_lit_any]` CLOSES its goal by `rfl`** — a trailing `simp` is then "No goals to be
  solved". Use the lemma as a TERM: `toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)`.
* **`specCostOK`'s body is a `match` on the key.** `have := h _ _ hmem` leaves it STUCK; a TYPE
  ASCRIPTION on the `have` reduces it.
* **`SExpr.sub` is TRUE subtraction over ℂ** while `Cost.cliff` is ℕ. Writing the row at `n = m+1`
  / `m+2` (which is the row's own `requires 0 < n` / `2 ≤ n`) DISSOLVES the cast — no
  `Nat.cast_sub` side condition needed. This is the trick that unlocked the parametric cascades.
* **NEVER `lake build` to check a `.prog`-dependent fact** — a `.prog` edit does not invalidate an
  olean; lake replays a stale green. Use `lake env lean ./_scratch_x.lean`.
* **NEVER read `$?` off a pipeline.** A piped `lake build` reported exit 0 while lake exited 1 and
  I nearly reported a failed build as green. Use `${PIPESTATUS[0]}`.
* Scratch files at the REPO ROOT with a leading `_`; DELETE them. **Never** create files or
  directories under `FormalRV/Arithmetic/` — the gates `os.walk` that tree.

---

## 3. ⚠⚠⚠ WHAT IS STILL OPEN — REFUTED vs DEFERRED, AND THE DISTINCTION IS THE POINT

Each of the six `CorpusArithResource*.lean` files carries its own refusals section. **REFUTED**
means the declared number is WRONG. **DEFERRED** means the number is right and the statement shape
is wrong. Collapsing them loses exactly what you need.

### REFUTED — fix these first, the arithmetic is already established

* **`cmaGidneyBackend`** (`ControlledModAdd/ctrlmodadd.prog`) and **`mrGidneyBackend`**
  (`ModAddReg/modaddreg.prog`) — declare `toffoli: 10*(bits+1)`; measured `10*bits+12` at
  bits=3,4,5,6,7. That is `10*(bits+1) + 2`: **the two unpriced `CCX`s already corrected in
  `maCtrlModAddConst` this session.** Both alias that gadget and were missed. Two-number fix plus
  re-proof.
* **`gidneyMeasReverse`** (`30_MeasAdder.prog`) — declares `clifford: 8*n − 3`, priced `10*n − 3`.
  Short by exactly `2n`. A **parametric** refutation proof is already written in
  `CorpusArithResourceMeas.lean`. **`gidneyAddMeasured`** inherits it (`12*n−6` vs `14*n−6`);
  **`measAdder`** carries it and is currently unstatable.
* **`mcz`** in `FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog` — same defect class, OUTSIDE the
  Arithmetic corpus. The `CZ` mispricing is not local to `FormalRV/Arithmetic/`.

★ **THE CAUSE OF THE `CZ` FAMILY, ALREADY DIAGNOSED.** Blocks counted `CZ` as ONE gate; the
canonical pricer charges THREE (`crzCost 0`, `QParam/GateLang.lean:1726`). Four rows were fixed
and re-proved this session (`c9448205`, `f802e3e2`). ⚠ **The pricer ITSELF has a filed defect** —
`crzCost-undercounts-by-one-rotation` (2026-08-20, NOT FIXED): the emission is 3 S-class rotations
+ 2 CNOT, so the honest charge is **5**, not 3. Repairing it moves every `Circ.CZ`, `cphase` and
QFT ladder in GE2021/Gidney/Shor. **When it is repaired the four fixed rows move again to
11 / 10 / 12 / 9.** Decide deliberately whether to repair the model before or after finishing the
column; doing it after means touching every `CZ`-bearing row twice.

### DEFERRED — the numbers are confirmed, the statement shape is not

* `maAddConst`, `maSubConst`, `maCondAdd`, `maModAddDirty`, `maFlagUncompute`, `maModAddConst`,
  `maCtrlModAddConst`, `maModMultConst`, `maModMultInPlace` — all blocked on **`gidAdder`'s
  parametric cost**, which descends into a DESCENDING loop. `ExE.unrollDown_eq_unrollAsc_rev` is
  the intended route and is unused so far. Close `gidAdder` and nine rows fall out.
* `phPhaseWalkSkeleton`, `phPhaseupFullSkeleton`, `phOneHotRead`, `phPhaseupSkeleton`,
  `msuMeas*`, `mmStep`, `mmConstGate`, `mmInPlace`, `mxModMult*`, `adGidneyAt` — numbers
  CONFIRMED at 3–5 points each; blocked on self-recursive `ulGrayWalk`/`bqTree` (**fuel-bounded**:
  a `∀ n` claim is FALSE past the fuel, so scope the statement).
* `UnaryLookup`, `Windowed`, `BabbushQROM` — **NO FILE EXISTS**; that cluster died on an API error.
  ~26 rows, untouched.

⚠⚠ **A RECORDED REFUSAL IS A HYPOTHESIS — THREE WERE OVERTURNED TODAY, ONE OF THEM MINE.**
I filed `gidLast`/`gidLastRev` as needing `elab_ite_true` by hand. They do not: at `GExpr.lit (m+1)`
the elaborator's `GPred.eval` sees `Nat.beq (Nat.succ m) 0`, which reduces to `false`
**structurally**, so the branch is taken during elaboration and the cost is plain `rfl`. **Check
every DEFERRED label above before inheriting it.** And the guard IS load-bearing: the same gadget
at `i = 0` prices at `clifford 0`, not the declared `1` — a symbolic-`i` row would be FALSE.

---

## 4. THEN THE SEMANTIC COLUMN — AND IT IS WEAKER THAN IT READS

⚠⚠⚠ **FOUR VACUITY MODES, EACH WITH A COMPILED CONTROL** (a threat-model sweep produced Lean files
that exit 0 while proving nothing). Fix these BEFORE adding state rows; otherwise you are adding
rows to a corpus whose anti-vacuity discipline is broken.

1. **`specTriple` NEVER READS `requires`.** Only `specSat` applies `SpecBlock.pre`, and `specSat`
   has zero uses. At `bits = 0` the bands are empty, `padBand = 1`, and `ensures` becomes
   `1·ρ·1ᴴ = ρ` — true of every channel. Compiled control proves `specTriple` for an ARBITRARY `C`.
2. **THE REPO'S OWN `_row_is_satisfiable` GUARDS ARE VACUOUS.** `∃ C, specTriple …` never mentions
   the program, and `pad_u` is `0` for `q ≥ dim`, so the zero channel discharges it.
3. **Binder bounds read `0` for absent names** (`Ctx.lookupVar … .getD 0`), so `∀ x < N` at a `Ctx`
   without `N` means `∀ x < 0`. **38 of 116** blocks bind on a bare parameter name.
4. **Fuel below threshold makes `hC` uninhabited**, so the row proves anything. Shipped rows are
   safe (`maModAddConst` 26 vs threshold 20; `ccAdder` 8 vs 5) but nothing pins fuel to the body.
   **`#eval (elabAt …).comReady` is computable, instant, and closes this.**

★ **THE VERIFIER** the owner asked for is designed but NOT built (its agents died on session
limits). The core principle worth keeping: **the typechecker is the verifier** — generate the
obligation from the `.prog` in a file the Verifier controls, then elaborate
`example : <generated obligation> := UserProof.thm …`. No regex on statements; Lean decides.
Then `#print axioms` the composed term, and have the Verifier **discharge satisfiability itself**
rather than trust a companion theorem (see hole 2).

---

## 5. ⚠⚠ THE WORKING TREE IS SHARED AND HOSTILE — THIS COST MORE THAN THE PROOFS DID

* **Another session commits every few minutes and reverts files under you.** Two finished,
  green-building generations of proofs were **deleted from the working tree before staging** — the
  second despite chaining generate→build→add→commit as one step. A 10-minute Lean build sits
  inside the revert window, so **atomicity on your side cannot win.**
* **`git add <explicit path>` does NOT protect you** — it commits the *file*, and both sessions
  edit the same files. I swept another lane's work into my commits **three times** and had to
  amend messages to name both authorships.
* **What actually works: a filename no other lane is touching.** That is the only reason
  `CorpusArithResourceMeas.lean` survived. Prefer a NEW file with its own `prog_env` /
  `qparmspec_def` (a re-read of the same text is not a second source) over editing a lane's
  corpus file. **Consider `EnterWorktree` — it would have prevented all of it.**
* Oleans are invalidated mid-run; `git` blocks on `index.lock`. Expect both.
* **Delegation is currently unreliable**: three workflows died on session limits (~2.6M subagent
  tokens, zero rows). The fourth succeeded and produced 5 files / 36 rows — so it CAN work, but
  budget for the failure and always re-verify agent output (build it, `#print axioms` it, re-price
  at held-out points, and check for smuggled-in loop inductions).

---

## 6. THE STANDARD

* **A spec is a CLAIM; a discharged column is a PROOF.** Editing a `resource` number to match
  `Circ.cost?` is just a different guess until `specCostOK` closes on it.
* **A CHECK WITH NO NEGATIVE CONTROL IS NOT A CHECK.** Every column here ships one, and the best of
  them (`_refutes_the_old_number`) re-runs the predicate against the number it rejected, so a fix
  cannot silently regress.
* **READ THE PARSE, NEVER THE SOURCE TEXT.** `#eval repr <g>R.resource` before pinning.
* **FIT AT ≥3 POINTS, CONFIRM AT A HELD-OUT FOURTH.** A form fitted at one point is a guess — and
  a coincidence at a symmetric point hid a real defect in `maModMultInPlace` today.
* **NEVER EDIT THE `.prog` TO MAKE A PROOF CLOSE.** A disagreement is a FINDING. Settle which side
  is wrong by pricing, with a control, and say so in the commit.
