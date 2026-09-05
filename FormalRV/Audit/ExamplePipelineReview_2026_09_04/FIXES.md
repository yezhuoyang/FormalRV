# The September 4 review, closed — and what it cost the Lean readers

`Review.md` states thirteen findings. All thirteen are fixed and the artifacts are regenerated.
`reproduce.py` pins the DEFECTIVE shapes, so it now fails on its first assertion — that is the
intended outcome, and it is why `verify_fixes.py` exists beside it: the same thirteen
counterexamples, asserted ABSENT. `evidence_after_fixes.json` is its output.

```
compiler/_build/default/bin/main.exe progc --check          22 byte-identical, 0 differ, 0 refused
compiler/_build/default/bin/main.exe lower FormalRV/Examples   48 unchanged (idempotent)
compiler/_build/default/bin/main.exe lower FormalRV/Audit      10 unchanged (idempotent)
compiler/_build/default/bin/main.exe lower compiler/examples    8 unchanged (idempotent)
compiler/_build/default/bin/main.exe corpus FormalRV           34 compiled, 0 refused
python .../verify_fixes.py                                     14 checks, all green
```

## What changed, by finding

| # | Where | The change |
|---|---|---|
| 1 | `rules2.ml` `merge_circuit` | Each factor compiles at its OWN representative and kind; the ladder emits the CONTROLLED version of that Pauli (`CZ` for Z, `CNOT` for X, both halves for Y). `check_representative` refuses a representative that does not commute with a declared check. |
| 2 | `qec_ast.ml`, `rules1.ml` | A seventh synthetic formal `rv_database`. A gadget body writes `LogicData[rv_database + k]`; the call site passes its accumulated `@ shift(…)`, so nested embeddings compose by addition. |
| 3 | `qec_ast.ml`, `sys_ast.ml`, `qec_print.ml`, `rules1.ml`, `rules2.ml` | `QECProg.guard` / `SysProg.guard` — a runtime-guarded BLOCK, printed `when <selector>:`. `drops.cond_flattened` is 0 on every unit in the corpus (it was 111 on `30_MeasAdder` alone). Nested guards conjoin their selectors. |
| 4 | `qec_ast.ml`, `rules1.ml`, `rules2.ml` | `QECStmt.prepState` — `prepare \|Y+> -> LogicalAncilla[…)`. Realised as `H; S` on one seeded physical qubit plus `d` rounds of the declared code's own checks and their decode. No factory. |
| 5 | `ppmc.ml` | A measurement-record cursor threaded exactly as the ancilla cursor is — through runs, conditionals, branches, calls and loop trips. `probe` writes six distinct `m[…]` where it wrote two. |
| 6 | `ppmc.ml`, `prog.ml` | `loop_arm` prices its body footprint SYMBOLICALLY (`Prog.bound_over_e`, the mirror of R2's own rule) and lays trips at `base + (v - lo)*W`. A footprint no endpoint dominates is refused by name. |
| 7 | `ppmc.ml`, `gexpr.ml`, `prog.ml` | A loop's resource column is bounded over its binder where a ceiling exists, and is otherwise a real bounded sum `(Σ v < e . body)` with the binder α-renamed to the reserved `rv_` prefix. |
| 8 | `sys_ast.ml`, `ssa_check.ml` | `shift_pa_regs` rebases `work` as well as `sites` and `consumes`; the freshness walk counts a factory workspace as an allocation, and the virtual-resource walk counts a draw as the CLAIM on it. `VIRTUAL RESOURCE VIOLATED` went from 9 units to 5, and `30_MeasAdder` is now OK. |
| 9 | `rules2.ml` `merge_circuit` | The seam's clock advances by `rounds * period`, not by one trip, before the decoder is stamped. On `01_primer` the decoder started 8400 ns early; it now starts at exactly 25050 ns, when its last input completes. |
| 10 | `rules2.ml`, `gexpr.ml` | A loop's PERIOD is bounded over its own binder by the same rule its widths already used, and `Gexpr.extremes` bounds a remainder by its MODULUS. `93_PauliCond` reads `every 25 ns` where it read `every cst/2^i%2*25 ns`. |
| 11 | `80_CainXu2026.prog` | `W ≤ pieceCount(bits, gSep)*gSep` — the fit condition the runway's output layout needs. The review's witness (`W = 8`, largest admissible 6) is excluded. |
| 12 | `60_GE2021.prog` | `1 < w` in `spec gLaRunwayAt` and `spec ge2021Unlookup`, so no caller of `powerProduct` supplies a zero half-width. Its only caller passes `wExp + wMul` under `0 < wExp ∧ 0 < wMul`, which already entails it. The circuit and every pinned count are unchanged — a `k = 0` base case would have put an `if` in `powerProduct`'s body, and a branch is priced as the SUM of its arms one layer down. |
| 13 | `60_GE2021.prog` | `outcomes Pr[ c[cb + i] = 1 ] = 1/2` — the record its producer writes, which the callee's own line already named. |

## ⚠⚠⚠ THE ACCEPTANCE TEST NO LONGER TESTS WHAT ITS NAME SAYS

`progc --check` compares against the artifact ON DISK, and the artifacts on disk are now the
OCaml compiler's own output. Before this change that comparison was OCaml **against the Lean
emitter**, and `compiler/README.md` calls byte identity "the acceptance test, and nothing else
would do". It is now byte identity with itself, which is idempotence and not agreement.
Re-running `scripts/EmitQppmExamples.lean` would produce the OLD text — including the defects
findings 5, 6 and 7 name — so the two producers have deliberately diverged and the Lean emitter
is the one that is behind.

## ⚠⚠⚠ FOUR PIECES OF SURFACE SYNTAX THE LEAN READERS REFUSE

Findings 3, 4 and 7 needed constructors the languages did not have. The OCaml side has them;
the Lean side does not, and every failure below is LOUD except the last, which is listed first
because a silent one is worse.

| What the artifacts now contain | Lean verdict | Deciding site |
|---|---|---|
| `.qec` gadget formal `rv_database`, body leaf `LogicData[rv_database + k][0]` | **positionally FINE, semantically DOUBLE-BASED** — `patchAt` adds the reader's own `LogicDatabase` on top | `QParamQEC/File.lean:1100`, `:1112`; the positional read at `:2264` counts from the END so an extra LEADING formal does not disturb it |
| `.qec` `when c[0,3):` block | REFUSED | `QParamQEC/ParserProgram.lean:532`, `QParamQEC/File.lean:2321`; `QECProg` (`QEC/Kernel/Syntax.lean:348`) has no guard node |
| `.qec` `prepare \|Y+> -> LogicalAncilla[0,1)` | REFUSED | same two lines; `QECStmt` (`QEC/Kernel/Syntax.lean:234`) has no `prepare` |
| `.qec` `resource { …, guards: N, preps: N }` | REFUSED — "AN UNKNOWN KEY IS REFUSED, NOT IGNORED" | `QParamQEC/File.lean:3043` (`countedColumn`, `:2947`) |
| `.sysprog` `when <band>:` block | REFUSED | `QParamSys/Parser.lean:289` |
| `.sysprog` `resource { …, guards: N }` | ignored | `QParamSpecSys/Spec.lean:1866` iterates `countedKeys`, not the listing's keys |
| `.qppm` `resource`/`within` column `(Σ v < e . body)` | the spelling `QParamSpec/QParamParser.lean:261` already reads into `SExpr.sum` | — |

★ THE SUM IS DELIBERATELY WRITTEN IN THE TREE'S OWN SPELLING. A `sum(v, lo, hi, e)` of my own
would have been a second syntax for one idea AND would have carried COMMAS into a `.qppm`
`resource` value, which `QParamPPM/File.lean:399` splits with a non-depth-aware `splitOn ","` —
a SILENT truncation to `sum(rv_i`. `Σ v < e . body` has no comma in it, and the GE2021 corpus
already writes `3*(Σ i < W . czMasked(…))` in a `resource` line.

⇒ **The Lean AST and readers need the matching arms before these artifacts can be proof inputs
again.** That is a large piece of work and none of it is guesswork: one constructor on
`QECProg`, one on `QECStmt`, one on `SysProg`, two counted columns, and the reader arms that go
with them. The 457 `| .forRange` match sites over `QECProg` are the size of it.

## Not in the thirteen, and still open

* `VIRTUAL RESOURCE VIOLATED` survives on `cuccaro`, `gidney`, `modmult` and `01_primer`: the
  extraction gadget `surfaceRoundLogicalAncilla` names an ancilla frame the listing never
  requests. Pre-existing, and unrelated to any finding here.
* `20_ZZmerge.qppm` reports `INDEX BOUNDS VIOLATED`: its header declares `q: 2` and the global
  witness grounds `a = 5`, so the walk reads `data[45]`. A witness/declaration mismatch in the
  example, not a compiler defect.
* `Audit/CompilationReviewRound2/agent_ppm_*` are review fixtures and violate SSA as written.
* `compiler/` is NOT tracked by git, so none of the compiler changes above are under version
  control and there is no baseline to diff them against.
