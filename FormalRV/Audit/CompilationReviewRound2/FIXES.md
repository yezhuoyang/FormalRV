# The round-2 compilation review, closed

All nine findings are fixed and every artifact regenerated. `verify_fixes_round2.py` beside
this file asserts each one ABSENT; `evidence_after_fixes_round2.json` is its output. The
review's own `reproduce_channels.py` / `agent_sys_probe.py` pin the DEFECTIVE shapes and are
left untouched — they are the record of the review, not tests of the repair.

```
progc --check                      22 byte-identical, 0 differ, 0 refused
lower {Examples,Audit,compiler/examples} --write --force   then re-run: 66 unchanged (idempotent)
corpus FormalRV                    34 compiled, 0 refused
selftest                           5 codes wf=ok, LP2-bad wf=BAD (the new gate's witness)
verify_fixes_round2.py             9/9
verify_fixes.py (round 1)          14/14 — no regression
```

## What each fix was

| # | Where | The change |
|---|---|---|
| 1 | [sys_ast.ml](../../../compiler/lib/sys_ast.ml), [rules2.ml](../../../compiler/lib/rules2.ml) | `PpmRotate` gains `pneg`; the printer emits `angle=-pi/2^e`; the operands ride in the op's own `sites` with their axis in `spauli` (no opcode widening). Operand supports come from `Code.logical_support` through a new shared `factor_logical_sites`, which the seam ladder now also uses — one rule, one place. `10_DJ`'s three rotations are again distinguishable: `-pi Z[a]`, `-pi Z[b]`, `+pi Z[a] Z[b]`. |
| 2 | [rules1.ml](../../../compiler/lib/rules1.ml) | A producer's `(source index → .qec band)` map is exported through `lenv`, lifted out of loops with the binder and its range, and instantiated at each call site. A read solves the binder by affine identity and discharges range CONTAINMENT before accepting. **36 of 98** unresolved slots resolved (CainXu 11→0, Gidney 85→62). The residual is tagged depth 0 so `shift_rec` cannot alias it onto a real writer's band, and every one is NAMED in the driver (`SLOT …`). |
| 3 | rules1.ml, rules2.ml, [ssa_check.ml](../../../compiler/lib/ssa_check.ml) | Recursion is lowered in TWO passes: pass A measures the body with the self-call at zero, pass B lays it out against the solved child width `W(d) = local·(k^(d+1)−1)/(k−1)`, with `k` counted rather than assumed 1. Guards refuse a `local` that depends on the depth and a `k ≥ 3` whose closed form needs a division. R2's `pa_width`/`syn_width` get the same treatment through the existing `solve_self_span`, whose linearity test now works symbolically. |
| 4 | rules2.ml | A destructive logical read of a **data** block is followed by an encoded reset — `idle_extract` over the whole block for `d` rounds plus its decode. An ancilla PORT is genuinely consumed and is not re-encoded. `c.live` deliberately untouched. |
| 5 | rules2.ml, [surgery.ml](../../../compiler/lib/surgery.ml) | The split emits its ancilla read-out and **nothing else**. Derivation: `conn = L ⊗ X[sg]` and `bare = X[sg]` differ by `L`, so `conn·bare = L`; `Z[sg]` anticommutes with each individually but COMMUTES with their product, which is supported on the data alone — so `L` survives with eigenvalue `(−1)^(a+b)` and no residual Pauli reaches the data. `01_primer`: 204 frame updates → **143**, exactly one per `.qec` frame statement, i.e. 61 invented ones removed, one per split. |
| 6 | [prog.ml](../../../compiler/lib/prog.ml), [qec_ast.ml](../../../compiler/lib/qec_ast.ml), [ppmc.ml](../../../compiler/lib/ppmc.ml), [progc.ml](../../../compiler/lib/progc.ml) | `callee_of`/`is_reversed` move to `prog.ml` (the lowest layer that needs them) and `qec_ast` delegates — one implementation of the standing rule instead of three. `counts_with` looks the memo up through `callee_of`, so `!rev!g` is charged its callee. `mcz` at n=3: **7 → 14** T states. |
| 7 | ppmc.ml, progc.ml | `counts` gains `ceil`, set by the `Cond` and `Ite` arms and by a loop column closed at its dominating endpoint (a `Σ` column stays exact), and propagated through add/scale/fold/subst. The label is now four-way: `exact` \| `upper` \| `lower-bound` \| `unknown`. `93_PauliCond` reads `bound: upper`. Corpus: 9 exact, 11 upper, 4 unknown, 1 lower-bound, 4 library. |
| 8 | rules2.ml | `Alloc` multiplies by `code.n` for `ALogical` **only** — `APhys` is already in physical qubits, as `qec_ast.ml`'s `areg` says. `01_primer` requests `count=8` where it requested `count=72`. Separately, `release_at_last_use` now recurses into a `Guard`, so the requests inside all 910 guarded blocks are released. |
| 9 | [code.ml](../../../compiler/lib/code.ml), [main.ml](../../../compiler/bin/main.ml) | `check_wf` gains clause (5): the logicals must form a SYMPLECTIC basis. `LP2` is repaired to `logX = X{0,1}, X{1,2,4}` / `logZ = Z{0,2,4}, Z{0,1}` — matrix `[[1,0],[0,1]]`, all four commuting with all four checks, `d = 2` preserved, and `logX[0]` still weight 2 so the emitted `c[]` band widths do not move. `selftest` carries `LP2-bad`, the exact shipped declaration, as the gate's negative control. |

## What moved in the checkers

* `ANCILLA SSA`: 24 OK / 1 VIOLATED → **25 OK / 0 VIOLATED**. `ancilla[8685] ALLOCATED TWICE`
  on the review's lookup witness is gone.
* `VIRTUAL RESOURCE`: 5 units still VIOLATED, all the pre-existing
  `surfaceRoundLogicalAncilla` class (an extraction gadget naming an ancilla frame the
  listing never requests). Unrelated to any of the nine.
* `INDEX BOUNDS`: **the check was inert and is now live.** It compared a GROUNDED access
  against a SYMBOLIC declaration, so `| Lit n` never matched on a parametric unit and the
  fallthrough passed it — `40_Lookup` reported OK while its recursive callee wrote
  `ancilla[8685]` against a declaration grounding to 261. With the witness substituted into
  the bound it reports 23 OK / 5 VIOLATED. Of those five:
  - `agent_ppm_lookup_witness` — the review's own F3 probe — is now **OK**;
  - `10_DJ`, `ex_Shor`, `20_ZZmerge` are a pre-existing witness/declaration mismatch: a
    gadget walked ALONE grounds a wire formal (`a = 5`) from the global default witness, a
    point no caller uses, and touches `data[45]` against its own `data: 36`;
  - `40_Lookup`/`ex_Lookup` expose a CHECKER inconsistency, not a compiler one: a standalone
    walk of a recursive gadget expands the recursion by FUEL while grounding the header at
    the witness's `d`, so the two disagree by construction. With a real parameter point (the
    witness file) it passes.

  None of these is a newly-introduced compiler defect; all are newly-visible check results.
  Filing them as their own finding is the honest disposition — an inert check is a false
  green, and the fix for it is a parameter point, not a looser bound.

## What is NOT closed, and why

* **Finding 2's residual — 62 slots in `70_Gidney2025`.** The export map resolves a read
  whose producer is in the SAME unit (including across a call the unit itself makes). It
  cannot resolve a read INSIDE a callee whose producer is a sibling call in the caller,
  because a gadget body is lowered ONCE for every call site at once — the band it should
  name does not exist when the body is lowered. The complete fix is an INPUT-RECORD FORMAL:
  the gadget declares the incoming band and the caller passes the producer's. That is a
  seventh synthetic formal and a `.qec` signature change, and it should be argued on its own.
  The 7 distinct shapes are listed by `SLOT …` lines in the compiler's own report.
* **Finding 3's R2 classical twin.** R1's band layout is fixed (`SSA OK`,
  `ANCILLA SSA OK`, `INDEX BOUNDS OK` on the witness). R2's `syn_width` recurrence does not
  fit the constant-per-level model `A + K·W(d−1)` — because R1 now writes the tree's own
  arithmetic into the call arguments — so it falls back to the measured cursor and
  `CLASSICAL SSA` stays VIOLATED on that witness. Falling back rather than refusing is
  deliberate: refusing would turn four compiling units into four that do not, over a model
  mismatch.
* **The synthesis-span scope question** the review documents in `agent_prog_findings.md`
  (`ppmrot`'s `anc[0,synthAnc[e])` / `c[0,synthBits[e])` are RANGES NAMING SITES per
  `QParamPPM/Ast.lean`, but R2 treats them as private opcode scopes) is untouched. It is a
  contract decision, not a defect, and finding 1's repair deliberately did not widen the
  opcode to carry them: they are identical across the three rotations of every group in the
  corpus, so they disambiguate nothing.

## ⚠⚠⚠ The Lean side, still

Round 1 already put four pieces of surface syntax into the artifacts that the Lean readers
refuse (`when` blocks in `.qec` and `.sysprog`, `prepare |Y+>`, the `guards:`/`preps:`
resource keys) — see `../ExamplePipelineReview_2026_09_04/FIXES.md`. Round 2 adds one more:

* `.sysprog` `ppm_rotate` now prints `angle=-pi/2^e` and a trailing SITE LIST.
  `QParamSys/Parser.lean` strips the literal `angle=pi/2^`, so a leading `-` makes that arm
  fail; the trailing sites need no parser change (`parseOp` already routes leftover fields
  through `parseSites`, and `parseSite` already reads an optional leading Pauli).
  `System/SysProg.lean`'s `ppmRotate (exp magic rounds bits)` needs a `neg` field.

⚠ `Code.two_logical`'s repair changes `50_Shor_LP2.qec`'s `codes:` block and the
`measure Z[…]` band widths that follow from `logZ[0]`'s new weight 3.
⚠ `FormalRV/Audit/CompilationReviewRound2/agent_sys_probe.py` asserts the DEFECT
(`matrix == [[0,0],[0,0]]`) and will now fail — it is a record of the review, and
`verify_fixes_round2.py` is its companion.

## ⚠ A concurrent session refactored a source mid-run

`60_GE2021.prog` was split into a root plus `60_GE2021.shared.prog` at ~23:05 while this
work was in progress. The round-1 findings-12/13 edits (`1 < w`, `outcomes Pr[c[cb+i]]`)
were carried into `shared` by that refactor and survive; `verify_fixes.py` was taught to
follow a `use` so it reads what the compiler reads rather than passing vacuously on a
22-line root.
