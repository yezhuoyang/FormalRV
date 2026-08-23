# NEXT SESSION — close the remaining corpus specs

**Read this file first, then `MEMORY.md`'s standing rules, then `Corpus/Rail.lean`'s section
headers. Do not start proving until you have run the survey.**

```
python scripts/survey_basis_rows.py       # the ONLY number you may quote
```

---

## 0. WHERE THINGS ARE (reorganised 2026-08-23)

**One example, one folder. The `.prog` and its proof live together.**

```
FormalRV/QParamSpec/Corpus/
  Rail.lean               ← THE ONE PROOF PATH.  shared by every example.  NOT an example.
  Primer/      01_primer.prog      Proof.lean
  DJ/          10_DJ.prog          (no proof yet — 0 basis rows)
  Grover/      20_Grover.prog      Proof.lean
  MeasAdder/   30_MeasAdder.prog   Proof.lean
  Lookup/      40_Lookup.prog      (no proof yet — 0 basis rows)
  Shor/        50_Shor.prog        Proof.lean
  GE2021/      60_GE2021.prog      (not in the survey)
  Gidney2025/  70_Gidney2025.prog  (not in the survey)
```

Module name = file path: `Corpus/Shor/Proof.lean` is `FormalRV.QParamSpec.Corpus.Shor.Proof`.
⚠ **The NAMESPACES inside were deliberately NOT renamed** — `Proof.lean` still opens
`namespace FormalRV.QParamSpec.CorpusShor`. Only `import` lines changed, so every downstream
`open FormalRV.QParamSpec.CorpusShor` still resolves. Do not "fix" this; renaming the namespaces
would touch hundreds of references for no gain.
⚠ Folders cannot be `50_Shor/` — a Lean module component may not start with a digit. The **file**
keeps its number (`50_Shor.prog`); the folder does not.

**Two stragglers, deliberately left in place:** `CorpusArithCuccaro.lean` /
`CorpusArithGidney.lean` and their `FormalRV/Arithmetic/Adder/*.prog`. `CorpusArithGidney.lean` and
`gidney.prog` had **uncommitted edits from another session** when the move happened; moving a file
somebody is editing breaks their next save. Move them the same way once that work lands.

---

## 1. STATE: 34 / 34 BASIS ROWS CLOSED, 0 OPEN

```
01_primer   12 blocks    4 basis    4 proved
10_DJ        1           0          0
20_Grover    8           2          2
30_MeasAdder 13          6          6
40_Lookup    3           0          0
50_Shor     26          22         22
TOTAL       63          34         34      0 open
```

**The remaining 29 blocks are NOT basis-reachable.** They need the PHASE / SUM / MEASUREMENT
layer, which does not exist yet. That is your job, and it is a different problem from everything
above — see §4.

---

## 2. HOW A BASIS ROW GETS CLOSED (the pattern, now proven 34 times)

A row owes **four** things. None of them is mathematics — the mathematics is already in
`FormalRV/Arithmetic/`.

| obligation | what discharges it |
|---|---|
| CIRCUIT   | a `_lower_G` pin: the parse IS some `Gate` from `FormalRV/Arithmetic/` |
| SEMANTICS | `Rail.lean` §12 `c_eval_gateCom`, or §12c's transplant driver |
| ASSUMES   | a `_basisOf`: the parsed writer IS the prior design's encoding, wire for wire |
| ENSURES   | the prior design's own correctness theorem, verbatim |

Then `_correct` (via `Rail.lean` §4 `specTriple_of_basis_relabel` or §12c
`specTriple_of_gate_transplant`) and a `_row_is_satisfiable` anti-vacuity witness.

### ⚠⚠ THE SINGLE HIGHEST-VALUE HABIT: SEARCH `FormalRV/Arithmetic/` FIRST

Four times this session I began deriving something that already existed, and deleted the work:
`modmult_acc_spec_from` (the whole mod-mult accumulator), `CuccaroCompare`, `BitReverseVal`, and a
Com-level wire transport that `straightLine_c_eval_pureOf` already provided.

**The tell:** when a `.prog` expression looks oddly un-simplified, it was transcribed from a Lean
definition. `modMulConst`'s control is written `2+(2*bits+1)+w`; `mult_control_idx bits j` is
`2 + (2*bits+1) + j`. Character for character. Grep the corpus expression **verbatim** before
proving anything.

---

## 3. THE TWO ARROWS — know which one you need

`Circ` reaches semantics two ways, and they are NOT interchangeable:

* **`Circ.toBaseCom aenv dim env off`** → `BaseCom`. Carries a wire **offset**. All the `_lower_G`
  pins are on this arrow, and every one is stated at `off = 0`.
* **`Circ.toGate?  env aenv`** → `Gate`. **Offset-free**, and it applies `gateShift` at its own
  `.embed` arm (`QParam/GateLang.lean:1530`).

**Use `toGate?` whenever a `@ shift(k)` placement is involved.** `@ shift(k):` parses to
`Circ.embed`, whose lowering recurses at `off + k`, and the rail has no `toBaseCom` transport to a
non-zero offset. `straightLine_c_eval_pureOf`
(`Shor/ProgramAdapters/Semantics/Gate/CircTwoRailBridge.lean:88`) **takes `off` directly** and hands
you the channel. Do not build a transport; I did, and deleted it.

The full `toGate?` tower for `50_Shor` is already built (`Corpus/Shor/Proof.lean`, section
`GateArrow`): three loop shapes, the Cuccaro chain, the prep folds, and every gadget up to
`modMulMCP`. Copy its shape for other files — **a gadget pin is its `toBaseCom` twin with `dim`,
`venv` and `off` deleted**, and the leaf pins are `rfl`.

⚠ `straightLine` and `slFwd` both EXCLUDE `.embed`. A body containing one cannot go to
`straightLine_c_eval_pureOf` whole — split with Rail §13's `c_eval_useq_basis` and give the embedded
statement to `embed_c_eval_pureOf`. (Extending `straightLine` with an `.embed` arm would make this a
one-liner; see §5.)

---

## 4. WHAT IS ACTUALLY LEFT: THE PHASE / SUM / MEASUREMENT LAYER

Run the survey for the live list. The 29 blocked blocks fail `basis-reachable` because their
`assumes`/`ensures` contain something the basis rail cannot express:

* `|+⟩` / `|−⟩` writers, `Σ`, `ω(...)`, `sqrt`, `cos`/`sin`, `(-1)^…`, `α` — the `NONBASIS_KET`
  pattern in `scripts/survey_basis_rows.py:38`;
* `H`, `Rz`, `Rx`, `Ry`, `S`, `T`, `Z`, `CZ`, `SWAP`, `measure`, `when`, `ctrl`, `uncompute` gates —
  `NONBASIS_GATE`, same file line 35.

**What exists already and must be reused, not rebuilt:**

* Rail §11 — `toVec_smul`, `toVec_sum`: the PHASE and Σ arms of the writer→vector map.
* Rail §8b — `valN_sum`, `foldl_add_castC`: the Σ arm of the value calculus.
* `Rail.lean` §1 `c_eval_pure_of_basis_action` is basis-only **by construction**. A phase row needs
  a genuinely different driver; do not try to force it through §4.
* `kickback-must-be-an-operator-identity` (memory) — DJ's 9/9 closed by making kickback an
  **operator** identity rather than a state calculation. That is the shape to copy.
* `grover_S_parsed` is the one obligation in the tree that is STATED but not PROVED (needs
  de Moivre). It is the natural first target for the phase layer.

**Suggested order.** `01_primer` and `10_DJ` have the smallest phase blocks — start there, build the
phase driver against them, then `20_Grover` (which needs `mcz`, and ⚠ `mcz` has **no matrix
semantics** yet — see memory `mcz-has-no-matrix-semantics-blocks-two-obligations`).

---

## 5. KNOWN DEFECTS AND CLEANUPS (none blocking, all real)

1. **⚠⚠ The `Gate` wire shift is defined THREE times** — `gateShift` (`QParam/GateLang.lean:567`),
   `Gate.shift` (`Arithmetic/ModMult/ModMultDef.lean:84`), and `shiftGate`
   (`Arithmetic/GateShift.lean:28`) — plus `relabelGate` which subsumes all three. The first two are
   character-identical; `shiftGate` puts the offset on the **right**, so it is NOT defeq to them.
   ~1100 references. `gateShift_eq_shift` (in `Corpus/Shor/Proof.lean`) joins the first two.
   **Do not add a fourth.**
2. **⚠⚠ Borrowed `WellTyped` lemmas conclude at the wrong dimension.** Twice this session a row
   silently required more than its own `requires` gave: `modmult_prefix_gate_wellTyped` concludes at
   `3*bits+11`, `encode_to_mult_adapter_wellTyped` at `4*bits+11`, and neither follows from the
   corpus's `(4*bits)+3 ≤ dim`. Both needed tight re-derivations from the sub-gates.
   `gate_wellTyped_mono` only ever RAISES a dimension — it cannot rescue you.
   **Check what dimension a borrowed `WellTyped` concludes at before building on it.**
3. `straightLine` / `slFwd` exclude `.embed` although both consuming arrows handle it. Extending the
   predicate (plus the ~4 inductions over it) would turn every future placed row into a one-liner.
4. `check_spec_one_home.py` is **permanently RED** and that is an owner decision, not a bug: the
   corpus rows run on `SExpr`/`SpecBlock`, which that gate bans. ℂ-valued `SExpr` and Nat-valued
   `GExpr` cannot merge without giving `GExpr` a ℂ semantics.
5. `modMulMCP_correct` is the one `_correct` that takes its lowering as a hypothesis instead of
   naming a `gateCom` — the embedded statement has no `Com` name on this rail. `modMulMCP_lowers`
   witnesses that the hypothesis is inhabited. Documented at the theorem.

---

## 6. TRAPS THAT COST REAL TIME (all paid for already)

* **`0 + k` and `1 * j` do not reduce at a symbolic `k`/`j`.** `elab_forRange` emits `("w", lo+k)`
  with `lo` the literal `0`, so cell pins must be **stated** at `0+k` and normalised afterwards
  (`simpa using …`). A contiguous band is `strideWires a 1 n`, so its reads are at `a + 1*j`.
* **A leaf pin needs a literal successor in its fuel.** `elabAt` matches on fuel first; at a bare
  `F` it is stuck. State leaves at `F+1`.
* **Fuel budgets differ between a standalone call and an inlined one.** `adder`'s cells sit at `F+4`
  from an outer `F+8`, but a standalone `majChain` at `F+8` has its cells at `F+6`. Keep both an
  unroll-level and a gadget-level pin.
* **Two envs.** A loop cell is elaborated under `("w", 0+k) :: env1` but its `toGate?` runs at the
  outer `env2`. Gadget-level `toGate?` pins take both. `straightLine` pins take one (the predicate
  has no env).
* **`refine ⟨?_, ?_⟩` before `simp`** when using Rail §4 — the driver's `act` arrives as an
  unreduced beta-redex `(fun c' => …) cc` and `simp only` will not rewrite under it.
* **`rw [toBaseCom_seq]` cannot fire** — it takes the sub-lowerings as arguments, and the goal's
  `MapExpr.gen (GExpr.var "#i")` / `F+1+21` / literal-vs-expression spellings are defeq but not
  syntactic. Normalise with `show` first.
* `cond` is a `match`, not an `if` — rewrite with the Bool equation, not the `¬` form `by_cases`
  hands you.

---

## 7. WORKING RULES (non-negotiable — these are the owner's)

* **The obligation must BE the parse.** Never hand-write a Lean `def` for something the `.prog`
  states. Run `python scripts/check_specs_parsed.py`.
* **Commit after every row**, and `#print axioms` it. Expect `[propext, Classical.choice,
  Quot.sound]` and nothing else.
* **Report `PROVING X/75` every turn**, from the survey, never from memory.
* **Every parametric rule ships a `*_is_satisfiable` witness that computes.** An unsatisfiable
  hypothesis passes every gate.
* **Fix a defective spec rather than widening the language** — but ask before changing what a
  shipped number means.

### ⚠⚠⚠ THIS WORKTREE IS SHARED WITH OTHER LIVE SESSIONS

This bit me **four** times in one session. Two files were clobbered and recovered; one commit had to
be reverted.

* **Base every write on `git show HEAD:<path>`, never on a read taken before a build.** A read
  taken minutes earlier will silently revert whatever landed in between.
* **After every commit, verify HEAD** — `git show HEAD:<file> | grep -c "theorem <name>"` should be
  `1`. A concurrent `commit -a` can sweep your working tree in and duplicate a section; a duplicate
  builds green in the working tree while HEAD does not.
* `lake build` succeeding proves the **working tree** compiles, not HEAD.
* Oleans disappear and reappear under you. If `lake env lean` reports a missing olean for a module
  you did not touch, rebuild and retry rather than diagnosing.
