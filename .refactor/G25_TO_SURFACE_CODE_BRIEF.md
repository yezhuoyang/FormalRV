# Gidney-2025 → PPM → Surface Code + Lattice Surgery — execution brief

Compile the **verified Gidney-2025 program** down through the PPM layer to a surface-code
lattice-surgery spacetime diagram with syscalls, checkable by the `ftq_vm`, and produce an
**end-to-end formal resource verification** that names its own gaps.

⚠ This brief is a CLAIM SET. Every measured fact below is marked ✅measured; re-verify anything else.

---

## 0. HARD CONSTRAINTS — read first

A violation of the first previously crashed the user's machine.

* **NEVER two concurrent builds.** One `lake build` at a time.
* **Always `LEAN_NUM_THREADS=2`.** **Never pipe `lake build` through `head`.**
* **Subagents are READ-ONLY and FORBIDDEN from running any build command.**
* **Prefer `lean-lsp`** (`mcp__lean-lsp__lean_diagnostic_messages`) over `lake build` for iteration —
  seconds vs minutes, and it reports goal states.
* **`decide`/`native_decide` BANNED in theorem proofs.** `#guard` is fine.
  ⚠ EXCEPTION already in the tree: `LatticeSurgery` uses per-instance `native_decide` reflection for
  concrete gadgets. Do not extend that pattern to new theorems.
* Every public theorem carries `#verify_clean`.
* Baseline to preserve: full root build **0 errors, 0 REJECTS, 0 `sorry`, ACCEPTS ≥ 14808**.

---

## 1. What already exists — ✅measured, do NOT rebuild

| layer | location | state |
|---|---|---|
| Verified G25 program semantics | `ProgramAdapters/Gidney2025/Program/` (post-refactor) | **DONE** — pair rail, Born rail, shipped-call value link |
| G25 main theorem | `Audit/Gidney2025/MainTheorem.lean` | **DONE** — 5 conjuncts |
| PPM program layer | `FormalRV/PPM/`, `FormalRV.PPM.Prog.PauliProduct` | exists |
| PPM → placed gadgets | `QEC/Gidney21/GadgetToLaS.lean` — `productPlaced : PauliProduct → Option (List PlacedGadget)` | exists |
| **The lattice-surgery compiler** | `QEC/LatticeSurgery/` + **`ARCHITECTURE.md`** | **BUILT AND PROVED** |
| Syscall admission | `QEC/Syscall/PPMContract.lean` — `PPMRequest`, `serve`, `serve_meets_deadline` | exists |
| Vanilla-Shor template | `Descent/ExactShorPPM.lean`, `Audit/CainXu2026/VanillaShorLP*.lean` | **the pattern to copy** |
| **G25's PPM slot** | `Audit/Gidney2025/L3_PPM.lean` | ⚠ **EMPTY STUB — 0 theorems, a `⬜ GAP` marker** |

★ **READ `QEC/LatticeSurgery/ARCHITECTURE.md` BEFORE WRITING ANYTHING.** It documents the full
pipeline: `List PlacedGadget → schedule → route → frame-track → emit → pad → weld+certify →
one verified LaSCorrectFull diagram`. **That entire chain is already proved.** The user's framing is
right: below PPM the work is local and mostly done.

⇒ **The missing link is exactly one arrow: the G25 `Circ` program → a PPM program.**

---

## 2. Known live defects you MUST carry, not rediscover

⚠ These are recorded findings. Do not re-derive them; do not build on them silently.

1. **The VM has NO Pauli axis** — a sound and an unsound PPM layer compile to the *same* VM program.
   The fix direction is to name FULL support on each instruction.
2. **`verify_surgery_gadget` accepts the IDENTITY merge** — a CSS-axis blindness. Any new gadget
   check must reject identity.
3. **A7b — the compiler emits NO decode.** Syndrome *extraction* count is closed (`d²−1` for all `d`),
   but decoding is not emitted. This is a real end-to-end gap and belongs in the final ledger.
4. **`commutes` TRUNCATES** and **`productAxis` drops the tail** — stabilizer-machinery hazards.
5. **The FTQ-VM syndrome model is LIVE-ONLY** (optimistic 2562× figure).
6. **3-per-block Shor layout is UNLOWERABLE at 315 qubits** — check layout feasibility before
   assuming a placement.

---

## 3. The plan

### Phase 1 — the missing arrow: `Circ` → PPM
Write `ProgramAdapters/Gidney2025/PPM/Lowering.lean` (+ `LoweringSpec.lean`).

* Define `gidney25ToPPM : Circ → Option (List PauliProduct)` for the `dFrag` fragment.
* ⚠ **Spec first.** State what the lowering must preserve BEFORE proving it — the semantic
  obligation is `dSem`-agreement, and the machinery already exists:
  `CircPairFragment.dFrag_pair_channel` gives the channel, `CircBornRail.trace_superOf` gives the
  Born weights. Do not invent a new semantics.
* ⚠ Non-vacuity: the lowering must REFUSE (`none`) on `.H`/`.call`/`.inv` — mirror
  `GadgetTriples.dFrag_rejects_H` / `dFrag_rejects_call`.

### Phase 2 — PPM-layer end-to-end semantic correctness
Fill `Audit/Gidney2025/L3_PPM.lean` (currently a stub).

* The PPM program's measurement sequence realizes the same `dSem` relabelling the `Circ` does.
* Carry the **success probability** through: `CircBornRail.outcomeProb` + `trace_superOf` are the
  tools; `∑|αx|²` over lattice-good outcomes is the object.
* ⚠ Ekerå-2023 Thm 1 stays an ASSUMPTION (`Capstone`'s ledger row A). Do not attempt it.

### Phase 3 — PPM → lattice surgery (mostly assembly)
* Feed the Phase-1 output through `productPlaced` → `LatticeSurgery`'s existing chain.
* Prove **locally**: each PPM instruction compiles to a correct surgery gadget; syndrome extraction
  is inserted at every round; the `d²−1` count holds.
* ⚠ Defect 2 above: your gadget check must reject the identity merge.

### Phase 4 — syscall + VM
* Emit `PPMRequest`s and show `serve` admits them (`serve_meets_deadline`).
* Produce an `ftq_vm` listing. ⚠ **NOTHING currently enumerates `listings/`** — if you add one,
  add an enumerator too or it will silently rot.

### Phase 5 — the end-to-end resource ledger, with its gaps named
One capstone in `Audit/Gidney2025/` combining: verified program semantics → PPM → surgery → syscall
→ cycles/qubits, with an explicit assumption structure.
* ⚠ **Every field must be a real `Prop`.** A `True` field is a vacuity — this exact mistake was made
  and caught in the G25 capstone. State the assumption or omit it and say why it is not statable.
* Name in the ledger: Ekerå-2023 Thm 1, Gidney's Assumption 2, **A7b (no decode emitted)**, and the
  VM's live-only syndrome model.

---

## 4. Verification protocol

1. `lean-lsp` diagnostics per file — 0 errors.
2. One targeted `LEAN_NUM_THREADS=2 lake build <target>` per completed file.
3. Full root build per phase: 0 errors, 0 REJECTS, 0 `sorry`, **ACCEPTS must not drop**.
4. `git status --porcelain FormalRV/ | grep '^??'` — `git add` everything you create.
   ⚠ Untracked-but-imported files have silently broken this repo before.
5. Update `FormalRV.lean` imports for every new module.

---

## 5. Traps

* `set_option autoImplicit false` in every new file — otherwise an unopened identifier becomes a
  silently ∀-quantified variable and the theorem is vacuous while `#verify_clean` passes.
* **Namespaces do not follow folders.** Grep `^namespace` in the defining file; never guess.
* **A fact may exist but be unreusable** — e.g. basis orthogonality lives only as a `have` inside
  `QuantumLib.probability_of_outcome_basis_orth:718`. If a grep finds it inside a proof body, you
  cannot cite it.
* `#guard`/`rfl` time out where `#eval` succeeds on large `Circ.instantiate` walks. Label such
  results as evidence, not kernel-checked facts.
* **Ask "if I deleted the module I claim to have proved, would this still compile?"** If yes, the
  claim is prose. `.audit/liveness.py` automates this — run it on every capstone.

---

## 6. Definition of done

* `Audit/Gidney2025/L3_PPM.lean` is no longer a stub: PPM-layer semantic correctness + success
  probability, chained to the verified `Circ` semantics.
* A G25 PPM program compiles through the existing `LatticeSurgery` chain to one certified diagram.
* Syscalls admit; an `ftq_vm`-checkable listing exists **and is enumerated**.
* One end-to-end resource ledger whose assumption structure has **no `True` fields**.
* Root build green, ACCEPTS ≥ baseline, 0 untracked files of yours.
* A report separating **what is proved** from **what is assumed**, with the four named gaps.
