# ⚠ PENDING, UNCOMMITTED — the GateLang move, held on Agent A's rename

**2026-08-21.** Work that is **complete and verified but deliberately not committed.** It lives in
the working tree and in a git tag. Read this before touching `FormalRV/QParam/GateLang.lean` or
`scripts/check_{layering,semantics_rails}.py`.

## Restore point

```
git tag  gatelang-move-restore-point   ->  ccf9586b
```

Created with `git stash create` (a dangling commit; it did **not** touch HEAD, the branch, or the
working tree). Verified to contain: the moved file at **2250** lines, the rewritten imports, and
both tooling repairs. **If the working tree is lost, recover from this tag.**

## What the change is

`FormalRV/Shor/Program/GateLang.lean` → **`FormalRV/QParam/GateLang.lean`** (staged as `R100`, a
100 %-similarity rename). The QParam circuit language — `Circ`:401, `GExpr`:40, `GPred`:169,
`MapExpr`:280 — was misfiled under a directory named for one algorithm.

**Why:** `check_layering.py`'s R2 forbids `FormalRV/QEC/**` from importing `FormalRV.Shor.*` with an
empty exceptions list, but permits `FormalRV.QParam.*`. That misfiling is the *only* thing that made
ruling **R-2** ("`IdxExpr` is deleted, merged into `GExpr`") unimplementable. **The move unblocks a
real deletion instead of an exception.** Full argument: `EXPIRY_REGISTER.md` §1.

⚠ **The namespace `FormalRV.Shor.Program.GateLang` is deliberately UNCHANGED** — only the module
path moved. That is what kept this to 25 edited lines instead of 443, and it matches the repo's
existing filename/namespace divergence for QParam/QParamSpec. Renaming the namespace is a separate,
much larger job. **Do not "fix" the divergence.**

## Everything in the change

| what | detail |
|---|---|
| the move | 1 file, `git mv` only — never the `git mv A B \|\| mv A B` form that destroyed a file here |
| imports | **25** files, end-of-line-anchored rewrite so `GateLangLower`'s 19 imports were not caught |
| `SEMANTICS_ALLOWLIST.txt` | 8 keys re-qualified. ⚠ Count stays **39** — a key rename, NOT growth, so the shrink-only ratchet holds |
| `check_semantics_rails.py` | `ANCHOR` → `FormalRV.QParam.GateLang`. **Functional** — it scopes the detector to the `Circ` closure, which held at 572 |
| `check_layering.py` | R11 SYNTAX tier gains `FormalRV.QParam.GateLang` as an **EXACT** module, not the `FormalRV.QParam.` prefix — siblings (`Unitary`, `Elab`, `Ex*`) must stay refused. A **tightening** |
| `check_layering.py` self-test | +2 cases: admits the exact module, **refuses a sibling**. Without the negative the new entry is a permission, not a control. 20/20 → **22/22** |

**Gates, all green:** `check_layering` · `check_semantics_rails` · `check_one_grammar` ·
`check_specs_parsed` · `check_system_ledger`.

## ⚠ Why it is NOT committed

Four of the 25 importers — `QParam/Elab.lean`, `QParamSpec/Core/{Normalise,SpecAst}.lean`,
`QParamSpec/Oracles.lean` — are `AM`: **staged as part of Agent A's uncommitted `Lang/`→`QParam/`
rename.** Committing them by path commits their work (§0 rule 2); omitting them leaves HEAD's
`FormalRV/Lang/Elab.lean` importing a module path that no longer exists.

⇒ **Owner's decision, 2026-08-21: wait for Agent A's rename to land, then commit by path.**

## The build: red, and provably not from this change

`LEAN_NUM_THREADS=2 lake build FormalRV` → **exit 1**, 25 failing targets.
⚠ The harness reported "exit code 0" — that was `tail`'s status through the pipe. **Capture
`${PIPESTATUS[0]}`.**

**None of the 25 are attributable to this move:**

1. The rename-aware diff of `GateLang.lean` is **17 insertions / 17 deletions, all comment-only**
   (Agent A's path updates, already in the worktree). **Zero constructor lines changed.**
2. `System/ShorToQec.lean` **does not import `GateLang`**. It fails because `lowerG` covers 9 of
   `GExpr`'s 10 constructors — missing **`ifLt`** — in a git-clean file last edited 2026-08-17.
   ⚠ **That fails at HEAD too, and is a genuine pre-existing defect worth fixing.**
3. `QParam/Ex2_Adder.lean`, `QParamSpec.lean` etc. are `AM` — Agent A's in-flight work, failing on
   `sorryAx`.
4. **Positive test:** `GateLangLower`, `CircGateBridge`, `CircSyntax`, `PPMCompile`, `QParam.Elab` —
   importers whose only change is the rewritten import line — all build **exit 0**.

★ A broken import rewrite produces *name-resolution* errors. These are `sorryAx` and failed `rfl`.

## Known debt this move creates

**427 `.lean` docstrings and 9 `.md` files still cite `Shor/Program/GateLang`.** Prose only — no
build impact, since the namespace is unchanged and scripts' `open FormalRV.Shor.Program.GateLang`
still resolves. Deliberately left: a bulk prose rewrite is exactly the change that goes wrong
quietly, and it should not ride inside this commit.
