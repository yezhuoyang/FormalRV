# Gidney-2025 consolidation & refactor — execution brief

You are refactoring the **Gidney-2025 column above the PPM/QEC layer** in the FormalRV Lean 4
repository. The mathematics is finished and the root build is GREEN (14808 `#verify_clean` ACCEPTS,
0 REJECTS, 0 `sorry`). **Your job is structure, not proof.** Do not weaken, restate, or "simplify"
any theorem. If a move breaks a proof, fix the move — never the theorem.

---

## 0. HARD CONSTRAINTS — read before touching anything

These are not style preferences. A violation of the first one previously crashed the user's machine.

* **NEVER run two builds concurrently.** One `lake build` at a time, always.
* **Always `LEAN_NUM_THREADS=2`.**
* **Never pipe `lake build` through `head`** (SIGPIPE kills the build mid-write and corrupts oleans).
* **If you delegate to subagents: they are READ-ONLY and FORBIDDEN from running any build command.**
* **Prefer `lean-lsp` over `lake build` for iteration.** `mcp__lean-lsp__lean_diagnostic_messages`
  elaborates a single file in seconds and reports every goal state; a `lake build` cycle is minutes.
  Use `lake build` only to confirm a finished file and for the final root build.
* **`decide` / `native_decide` are BANNED in theorem proofs.** `#guard` (kernel evaluation) is fine.
* Every public theorem carries `#verify_clean`. Keep the gates when files move.

---

## 1. Scope

**IN scope**
* `FormalRV/Shor/ProgramAdapters/Gidney2025/**`
* `FormalRV/Shor/ProgramAdapters/Circ*.lean` (the semantic rails) — Phase 4 only, lowest priority
* `FormalRV/Audit/Gidney2025/**` — **only** to *receive* the main theorem and the cost audit

**OUT of scope**
* Anything under `FormalRV/QEC/**` or PPM.
* `FormalRV/Shor/Program/**` — this is the **FROZEN** transcribed-program layer. Do not edit it.
  Read `SYSTEM_MODEL_ASSUMPTIONS.md` first if you think you need to.
* **`Audit/Gidney2025/`'s 87 files that define gadget-level `def`s.** Moving those is the single
  biggest change and touches other sessions' work. ⚠ **A decision on this is PENDING from the user —
  do NOT start it.** Ask before touching.
* Other papers' columns (`GidneyEkera2021/`, `CainXu2026/`, `Babbush2026/`, …). ⚠ Another session
  is actively editing `GE2021/IdealQFT/` and `CainXu2026/` — expect untracked files there that are
  not yours. Leave them alone; do not `git add` them.

---

## 2. Measured starting state (verified, not assumed)

| location | files | issue |
|---|---|---|
| `ProgramAdapters/Gidney2025/Direct/` | 54 | flat; 7 `Loop*`, 2 `Unloop*`, no grouping |
| `ProgramAdapters/Circ*.lean` | 28 | flat at top level |
| `Audit/Gidney2025/` | 113 | 87 define gadget `def`s (**out of scope, see §1**) |
| `Arithmetic/` | — | already has `Adder/`, `Cuccaro/`, `ControlledModAdd/`, `BabbushQROM/` — **this is the convention to mirror** |

---

## 3. The plan — execute in this order

### Phase A — rename `Direct/` → `Program/`
`ProgramAdapters/Gidney2025/Direct/` → `ProgramAdapters/Gidney2025/Program/`.
"Direct" is a leftover and means nothing; this layer is the transcribed program's adapter.
Update every `import` and every `namespace …Direct…` occurrence. Do this FIRST so nothing moves twice.

### Phase B — naming
Fix these (all introduced recently; all verified sloppy):

| current | replace with |
|---|---|
| `u2Lo` / `u2W` | `unloop2LowWord` / `unloop2Register` |
| `toffAt` / `l2` (CostArgAudit) | `toffoliCountAt` / `gLoop2CallAt` |
| `hAND1_at`, `hmz1_at`, `hAND2_at`, `hmz2_at`, `u2_hAND1_at`, … | `loadConst_applyNatDefined_at_lvlE`, `admBody_mzFragment_at_lvlE`, … (say what they ARE, not which hypothesis slot they fill) |
| `PairRailConsumers` | `ShippedGadgetSuperposition` |
| `Verdict` | `Gidney2025MainTheorem` |
| `lvlE` / `u2lvlE` | keep — short but documented and locally conventional |

### Phase C — move the main theorem and the audit into `Audit/`
* `Program/Verdict.lean` → `Audit/Gidney2025/MainTheorem.lean`
* `Program/CostArgAudit.lean` → `Audit/Gidney2025/CostArgumentAudit.lean`

Both must **import** the gadget layer and define nothing gadget-level. `Audit/` states the paper's
claim and proves the headline theorem; everything else is imported.

### Phase D — split the grab bag, and separate spec from proof
`ModulusArgSwap.lean` currently holds four unrelated things. Split into:

1. `ProgramAdapters/Semantics/DenoteCongruence.lean` — `foldl_congr_step`, `denote_seq_congr`,
   `denote_embed_congr`, `loadConstBodyG_denote_congr`, `prepMaskedPBodyG_denote_congr`.
   ⚠ These are **general**, not G25-specific — they belong outside the Gidney2025 tree.
2. `Program/Loop2/ShippedCallSite.lean` — `modulus_idx_to_lit`,
   `gLoop2_shipped_call_denote_eq`, `gLoop2_least_residue_at_shipped_args`.
3. `Program/Unloop2/ShippedCallSite.lean` — `gUnloop2StepInlined_denote_congr`,
   `gUnloop2_shipped_call_denote_eq`, the ascending-level (`u2lvlE`) lemmas.
4. `Program/Unloop2/StepShape.lean` — `stage2_post_agrees_wide`, `widen_then_stage2`,
   `u2_step_post_agrees_of_stage1`.

**Spec/proof separation, gadget by gadget** (this is a hard requirement): each gadget gets
`<Gadget>Spec.lean` holding the `def`s and the *statement*, and `<Gadget>.lean` holding the proof.
A reader must be able to audit a spec without reading a proof.

### Phase E — group `Program/` by subject
Mirror `Arithmetic/`'s convention:
`Program/{Loop1,Loop2,Loop3,Loop4,Unloop2,Unloop3,PerPrime,Density,Value,Cost,Hoare}/`.
Start with the 7 `Loop*` and 2 `Unloop*` files — clearest win, lowest risk.

### Phase F — semantic rails (LOWEST priority, do last or defer)
The 28 flat `ProgramAdapters/Circ*.lean` → `ProgramAdapters/Semantics/{Density,Pair,Born,Gate,Measured}/`.
⚠ Touches many sessions' work. Confirm with the user before starting.

### Phase G — delete, with evidence only
`.recycle_design/` validation scripts, `.audit_digest*.md`, `..recover_preview.txt`, and any module
`.audit/liveness.py` shows unreachable. **Never delete on suspicion** — run the liveness audit and
show the output first.

---

## 4. Verification protocol

After **each** file move or rename:
1. `mcp__lean-lsp__lean_diagnostic_messages` on the changed file — expect 0 errors.
2. Once a phase is complete: one `LEAN_NUM_THREADS=2 lake build <target>`.
3. At the end of every phase: one full `LEAN_NUM_THREADS=2 lake build`.
   Success = **0 errors, 0 REJECTS, 0 `sorry`**, and the ACCEPTS count **must not drop**
   (baseline: **14808**). A drop means a `#verify_clean` was lost in a move — find it.
4. `git status --porcelain FormalRV/ | grep '^??'` — every file you create must be `git add`ed.
   ⚠ Untracked-but-imported files have silently broken this repo before.
5. Update `FormalRV.lean`'s import list for every add/rename/delete.

---

## 5. Traps that will cost you hours if you don't know them

* **`set_option autoImplicit false`** at the top of every file you create. Without it an unopened
  identifier becomes a silently ∀-quantified variable, and the theorem is vacuous while
  `#verify_clean` still passes.
* **Namespaces do not follow folders here.** `Gidney2025.Direct.Loop2Value` lives in a
  `FormalRV.Shor.ProgramAdapters.Gidney2025.Direct` namespace, but e.g. `EkeraDLPSuccess` is in
  `FormalRV.CFS`, not `FormalRV.Shor.CFS`. **Grep for `^namespace` in the defining file** rather
  than guessing from the path.
* **A fact may exist but be unreusable** — e.g. basis-vector orthogonality exists only as a
  `have key` *inside* `QuantumLib.probability_of_outcome_basis_orth:718`, not as an exported lemma.
  When a grep finds a fact inside a proof body, you cannot cite it.
* **`#guard`/`rfl` time out where `#eval` succeeds** on large `Circ.instantiate` walks. If you see
  `(deterministic) timeout at whnf`, the fact is measurable but not kernel-checkable — label it as
  evidence, do not dress it as a `#guard`.
* **Editing files with a shell heredoc**: anchor on plain-ASCII markers (`## §NN.`). Matching on a
  docstring containing `'` or `★` silently matches nothing and leaves the file broken.
* **Two `Loop3Value`-ish names**: `Covers` lives in `WindowDecomposition`, not `Loop3Value`.

---

## 6. What NOT to do

* Do not touch `FormalRV/Shor/Program/**` (frozen).
* Do not start on `Audit/Gidney2025`'s 87 gadget-defining files — **pending user decision**.
* Do not `git add` files under `GE2021/IdealQFT/` or `CainXu2026/` — another session owns those.
* Do not "tidy" a proof while moving it. Move first, verify green, and only then propose changes.
* Do not weaken a theorem to make a move compile.

---

## 7. Definition of done

* `Direct/` is gone; `Program/` is grouped by subject.
* The main theorem lives in `Audit/Gidney2025/MainTheorem.lean` and defines nothing gadget-level.
* Every gadget has a `Spec` file separate from its proof file.
* No file name misdescribes its contents.
* Full root build: 0 errors, 0 REJECTS, 0 `sorry`, ACCEPTS ≥ 14808, 0 untracked files of yours.
* A short report saying what moved, what was renamed, what was deleted **and on what evidence**.

⚠ This brief is a CLAIM SET, not a verified artifact. Re-measure anything you depend on.
