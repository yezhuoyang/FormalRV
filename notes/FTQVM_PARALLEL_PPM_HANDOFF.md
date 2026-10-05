# Handoff — make LP-encoded parallel-PPM Shor compatible with the FTQ VM

> ⚠ **THIS DOCUMENT IS AN UNAUDITED CLAIM SET, NOT A FACT SHEET.** It was written by the previous
> session. Audit it against the tree *before* planning. Claims marked ✅ were personally verified by
> reading the cited file; claims marked ❓ were not. Anything else, assume unverified.

---

## 0. Your mission

Make the **LP-code-encoded parametric Shor's algorithm and its parallel-PPM proofs** compatible
with — and auditable by — the repo's FTQ virtual machine and system model.

The VM is a fixed fault-tolerant quantum virtual machine with a syscall interface. It consumes a
parametric program at the *physical* level plus a system-parameter setting, and faults on
system-level runtime errors (ownership, capacity, causality, timing).

---

## 1. Standing constraints — these override everything, including this document

- No `sorry`, `axiom`, `native_decide`, or `admit` in anything you write.
- No `by decide` in a theorem that binds a parameter. Concrete closed instances are fine.
- `#verify_clean` on **every** theorem you write, ACCEPTing with axioms exactly
  `[propext, Quot.sound, Classical.choice]`.
- **Do not edit `FormalRV/Descent/`.** You may import and read it.
- `python scripts/checks/check_layering.py` must exit 0.
- `python scripts/checks/check_closure.py` and `python scripts/checks/check_claims.py` must exit 0.
- `python scripts/checks/check_system_ledger.py` must exit 0 (it gates the `System/` tree — see §6).
- `QEC/` may not import `FormalRV.Shor.*` or `FormalRV.Audit.*`; **nothing under `QEC/` may import
  `FormalRV.System`**.
- Leave the tree green.
- Set `LEAN_NUM_THREADS=1`. Prefer `lake env lean <file>` over `lake build`; use `lake build` only
  when you genuinely need an `.olean` for a downstream import.
- Be concise in progress reports. Under ~100 words unless asked.
- Paper-faithful only: a resource gap is a **defect**, not something to caveat. Delete rather than
  annotate.
- Never prove by enumeration. Prefer chain-complex / homology / Tanner-graph arguments over
  concrete `Matrix`/stabilizer manipulation. A 10-line clean proof beats 100 lines of calculation.
- Prefer two independent proofs of the same statement where feasible; connect layers rather than
  duplicating them.

---

## 2. The artifact chain you must plug into ✅

Verified by reading `docs/design/SYSTEM_MODEL_ASSUMPTIONS.md` §1 — **read that document in full first; it is
explicitly "the first thing to read and the thing to attack".**

| stage | location |
|---|---|
| source program (parametric) | `FormalRV/QEC/Kernel/ShorIndexed.lean` — `shorI : QecProgS` |
| lattice-surgery lowering | `FormalRV/QEC/Kernel/Compile.lean` — `compileK` |
| **scheduler** | `FormalRV/System/Compile.lean` — `sched d react F : QecProgS → SysProg` |
| printed artifact | `ftq_vm/listings/shor_compiled.sysprog`, from `scripts/DumpListings.lean` |
| checker, engine A (expander) | `ftq_vm/backend/parametric.py` — expands every event |
| checker, engine B (summarizer) | `ftq_vm/backend/summary.py` — walks the program, RSA scale in ms |

### ⚠✅ FIRST, THE CHAIN IS PARTLY OUTSIDE THE BUILD — VERIFIED

- `FormalRV/System/Compile.lean` and `FormalRV/System/PPMBridge.lean` are **untracked in git**
  (`git ls-files --error-unmatch` fails on both; they are not gitignored — they were never added).
  So `sched`, `toTrace`, `opHold` and every gated theorem in that file are **absent from a clean
  clone**.
- `FormalRV/System.lean` imports only the `FormalRV.System.Compile.*` **submodules**, never
  `FormalRV.System.Compile` itself. The sole importer repo-wide is `scripts/DumpListings.lean`,
  which is not a lake target — so that file is built by no CI job.
- `grep -c CainXu2026 FormalRV.lean` returns **0**. All ~38 modules under
  `FormalRV/Audit/CainXu2026/` — including the previous session's own
  `VanillaShorOnLP15Parallel.lean` — are **outside the default build root**.

Same defect class as commit `b942a102` ("the default build root imported an untracked file").
**Fix this before anything else; until then a green single-file typecheck proves nothing about the
tree.** A green sibling module is not a green build.

### ✅ The layering question is already answered — and it is good news

`shorI` lives in **`QEC/Kernel/`** and `sched` lives in **`System/`**. So `System` imports `QEC`,
never the reverse, and the constraint "nothing under `QEC/` may import `FormalRV.System`" is
satisfied by construction. **A QEC→VM bridge belongs in `FormalRV/System/`.** You do not need a new
tier or an exemption. Confirm against `scripts/checks/check_layering.py`'s rule table before relying on it.

---

## 3. What was just built, and its *true* status

New/changed on branch `refactor/vanilla-shor-program-layer`, all green, all gated, parity exact:

- `FormalRV/QEC/Semantics/PPMLayerCompat.lean` (13 thms) — `ppmCompat`, the real commutation
  relation over the repo's own `commF`. Proves `Descent/LowerRotN.lean`'s π/4 arm emits two
  **anticommuting** measurements (`Z_a` then `X_a` on the same fresh ancilla), so `layeringOK`
  rejects pairing them, while the serial layering is accepted. `allCompat_accepts_what_ppmCompat_rejects`
  is the discriminating pair.
- `FormalRV/QEC/Semantics/LogicalPPMCompile.lean` — `Realization` hardened with `hne`, `hverify`,
  `hnontrivial`. It was previously **inhabited by the identity** (`rows := []`).
- `FormalRV/Audit/CainXu2026/VanillaShorOnLP15Parallel.lean` — **retracts** an earlier
  `mergesFor 25097 2 = 12549` halving claim.

### ⚠ Read this before you quote any of it

- What is proved is that a rotation block's **own two measurements** cannot share a layer. That
  refutes *adjacent* pairing. It does **not** prove those seams are unpairable with anything —
  `lowerFlatN` allocates a fresh ancilla per rotation, so cross-block pairing is not excluded by
  commutation. `HalvingAchievable` is stated with **no instance** for Shor's program.
- `TargetIsLogical` (target ∉ merged stabilizer group) is stated and **undischarged**.
  `GF2Witness.sepWitness` is the intended tool.
- The costed ledger is **N = 3** (`framedOracleGate 1 2 3 2 2`), not N = 15.
- `costed_point_violates_hN2`: at that instance `2N ≤ 2^bits` reads `6 ≤ 4` and is **false**, so
  `Descent/FixedBridgeProof.lean`'s semantic theorems do not apply to the point the ledger prices.
  The one unconditional Shor point is N = 15 at `witness15_hypotheses_hold` — and it is **not costed**.
- `lp15` has distance ≤ 2 (`VanillaShorLP15Corrected.lp15_distance_le_two`). It corrects nothing.
  Every figure is a pipeline demonstration, not a resource estimate.
- There is **no encoding map** from Shor logical qubits to `(LP block, index)`, and **no semantic
  bridge** from `exactShorPPMFrame`'s denotation to an LP-encoded execution. Both are stated as
  open in `VanillaShorLP15Corrected.lean`'s own header.

---

## 3b. ✅ DO NOT REBUILD THESE — A BATCH LANGUAGE ALREADY EXISTS AND IS WITNESS-GATED

Verified by reading the files. The previous session nearly designed a duplicate.

| what | where |
|---|---|
| `BatchStmt = single (t : LTarget) \| layer (ts : List LTarget)` | `QEC/Semantics/BatchCompile.lean:47` |
| `BatchProg := List BatchStmt` | `BatchCompile.lean:53` |
| `lowerLayer` — emits `surgeryBatchBlock` **only if** `encodedWitness … = true`, else `serialBlocks` | `BatchCompile.lean:67` |
| `batched_implies_witnessed` (the contrapositive) | `BatchCompile.lean:104` |
| `QECStmt.mergeBatch (tgts : List LTarget)`, cost `stmtPPMs = ts.length` | `QEC/Kernel/Syntax.lean:195`, `Kernel/Resource.lean:128` |
| `batchDisjoint` + a `parallelism` bound | `QEC/Syscall/PPMContract.lean:230`, used at `:240` |

`lowerLayer`'s docstring states the discipline exactly: *"The compiler never emits a `mergeBatch` it
cannot justify."*

### ⚠ AND HERE IS THE ACTUAL ARCHITECTURAL GAP (G3)

**Two QEC source languages, and `sched` reads the one without batches.**

- `compileBatched` produces a **`QECProg`**, and `BatchProg` is a **flat list with no loop constructor**.
- `sched : QecProgS → SysProg` (`System/Compile.lean:776`) consumes **`QecProgS`**
  (`QEC/Parametric/Syntax.lean:100`) — six constructors, `meas`, `measSel`, `magicT`, `magicCCZ`,
  `frameUpd`, `condFrame` — **no batch constructor**. Its `forRange` is the only thing that makes an
  RSA-scale listing writable at all.

So: **the batch language is loop-free and targets `QECProg`; the listing compiler is loop-bearing and
targets `QecProgS`; the two never meet.** Your options, neither small:

- **(a)** Add `measBatch` to `QecStmtS` — but you then lose `BatchCompile`'s `encodedWitness` gate
  unless you re-derive it on the new path. Do not drop the gate; it is what makes the batch honest.
- **(b)** Give `BatchProg` a loop constructor and write `BatchProg → SysProg` — duplicating
  `schedIn`'s span algebra, which is the subtle part (see C2's five seams).

Pick deliberately and write down why.

---

## 4. ⚠ VM INCOMPLETENESS FOR PARALLEL PPM — the register you were asked for

All ✅ verified by reading `docs/design/SYSTEM_MODEL_ASSUMPTIONS.md`. These are the places the VM **cannot
currently audit a parallel-PPM claim.**

### 4.1 The VM is constitutionally blind to the thing `ppmCompat` proves — BLOCKER

§4, verbatim: *"The VM checks space, time, ownership, causality and capacity, and is deliberately
blind to what a gate does."* So the VM will **never** validate that two co-scheduled merges
commute. Commutation is a Lean-side obligation permanently. Any design that hopes the VM will catch
a bad parallel layer is wrong. **Corollary: the VM cannot distinguish a sound width-2 layer from an
unsound one.** It will faithfully price a physically impossible schedule.

### 4.2 Parallel schedules are sayable but not priceable at scale — MAJOR

A11, gap 1: *"Parallelism is priced only by the expander at scale."* `startAt` is declared, so
overlap **is** expressible in the IR. But the fast engine (`summary.py`) compresses a loop only when
`period ≥ body span`; overlapping trips fall back to materialisation under `BP_CAP`. The doc names
the casualty explicitly: *"a pipelined or parallel-layer schedule — the regime Cain–Xu costs — is
expressible in the IR but not fast. The limit is the fast engine, not the syntax."*
**This is the single most important gap for your goal**: the exact regime you are trying to model is
the one the fast engine degrades on.

### 4.3 No ancilla-block or connectivity model for qLDPC surgery — MAJOR

A11, gap 2: no transport or connectivity model. `transit` is a flat duration; the `channel` operand
is *"parsed, carried and never interpreted."* The doc states outright that **"qLDPC surgery needs
ancilla-block overhead"** and that this is unmodelled. Two relevant papers sit unused in `Library/`
(2407.18393, 2510.08523). Parallel PPM on LP codes *requires* ancilla blocks — this is the resource
the whole scheme spends, and the VM does not represent it.

### 4.4 Routing is a count, not a geometry — and the check cannot fire — MAJOR

A11, gap 3: `routing_channels` makes concurrent transits contended (`RoutingCongestion`), but
⚠ *"It cannot fire on any shipped listing"* — all nine checked-in listings are `request_magic` only.
It is differentially tested (48 agreements in 25,000 `late` cases) so it is not dead code, but
**no reported figure depends on it.** And: *"Whether a corridor can reach a given patch is not
expressible in this IR at all."* Two simultaneous merges needing overlapping routing space is
exactly the failure mode parallel PPM must avoid, and the VM cannot see it.

### 4.5 The one LP machine has no reaction model — MAJOR

A10: `cainxu-lp-d20` ships as the sole non-surface machine — processor code lp₂₀^{3,5} =
`[[1122, 148, ≤20]]`, `τ_s = 14`, a **1 ms** cycle. ⚠ It declares **no readout link, no decoder
service and no reaction**, because its source paper states none. So **`ReactionViolation` cannot
fire on that machine.** The doc reports this as *"a real loss of coverage"*. You will want to run LP
work on this machine, and it is the machine with the least checking.

### 4.6 No alloc/free — MINOR for correctness, MAJOR for the resource story

A11, gap 4: every named site is provisioned for the whole run. A schedule that releases patches
early is over-charged and **has no way to say so**. `peak_qubits` is a property of the schedule, not
a board size. Parallel PPM's entire pitch is better occupancy; the IR cannot express the release.

### 4.7 Two shipped listings disagree by 1.92× — MAJOR, pre-existing

§1: `shor_full.sysprog` (hand-written) and `shor_compiled.sysprog` agree on syscalls
(297,700,515,840) but differ on the **qubit-cycles occupancy integral**: 33,205,656,207,360 vs
17,266,629,918,720, because `cczOps` names one data wire per block where `tBlockOpP` names three.
Current convention: *the hand-written listing is authority for reported figures, the compiled one
for compiler theorems.* Know which artifact any number you quote came from.

### 4.8 The Lean/Python duration model is reconciled by hand — MAJOR

C2, seam 2: the period comes from the compiler's duration model (`holdCycles d = d + 2`, `strideF`);
the VM's ownership check uses `Machine.durations`. They agree numerically at d = 27 and **nothing
checks that they agree**. `_durations` carries the comment *"⚠ THIS MUST MATCH `ShorSchedule.blockCyclesF`
IN LEAN"* precisely because nothing else does. Any new parallel-PPM timing you introduce inherits
this unchecked seam.

### 4.9 ✅ RESOLVED — the syscall set, and what it cannot say

Eight opcodes (`SysOpKind`, `FormalRV/System/SysProg.lean:138`): `gate1q`, `gate2q`,
`measure (basis : Nat)`, `transit`, `requestAncilla`, `requestMagic`, `decodeSyndrome`,
`pauliFrameUpdate`. The IR is `SysProg = skip | op | seq | forRange` (`:175`) over
`SysOp {kind, qubits, startAt, adaptive}` (`:152`).

⚠ **`SysOp` carries no duration.** The program says *which qubits and when*; the machine says *how
long*. Overlap is therefore expressible only through `startAt` plus the machine's duration table —
there is no "these two merges are one window" construct.

### 4.10 ⚠ THE MEASURED PAULI IS DESTROYED AT THREE CONSECUTIVE LAYERS — BLOCKER

This is fatal for PPM specifically and was missed by the first pass:

1. `LogicalOp = { axis : PKind, wires : List IdxExpr }` (`QEC/Parametric/Syntax.lean:88`) — **one
   axis for the whole operator**, so a mixed product like `Z_c X_t` is inexpressible.
2. `schedStmt` (`System/Compile.lean:365-372`) emits `kind := .measure 0` — the literal `0`, twice.
   Even the single uniform axis is discarded. ❓The `measSel` arm reportedly binds the else-branch to
   `_`, so its wires never enter the ownership sweep — **verify this**.
3. `SysOpKind.measure (basis : Nat)` — one `Nat` cannot hold a Pauli product.
4. ❓Python reportedly accepts `basis` as optional rather than required — **verify**.

**A PPM whose Pauli product does not survive to the VM cannot be audited by the VM even in
principle.** Widening this is substantive work across three layers.

### 4.11 ⚠ FOUR MORE FAULTS HAVE NEVER FIRED — MAJOR

Opcode census of all nine `ftq_vm/listings/*.sysprog`: 8–9 `request_magic` each and **zero**
`measure`, `gate2q`, `decode_syndrome`, `transit`, `request_ancilla`. Root cause: `shorI` is built
from `magicCCZ`/`magicT` only. Because `request_magic` is self-decoding and produces no record,
`MergeTooShort`, `DecodeOfNothing`, `RoundsMismatch` and `DecodeOverdue` **have never fired on any
shipped artifact**. Lattice surgery — which is what PPM *is* — has no precedent listing to imitate.

### 4.12 ⚠ NO LP LISTING EXISTS, AND THE SURFACE ONES ARE REJECTED — MECHANICAL

All nine listings carry `# schedule d=27` and a surface hold table. Running any of them on
`cainxu-lp-d20` faults: `ScheduleMismatch — compiled with decode_syndrome holding 27 cycles but the
machine declares 14`. `scripts/DumpListings.lean` has no LP entry. The provenance gate is working
correctly; this is your obligation, not a bug.

---

## 5. The principle to hold yourself to

From A9c, on why `FactoryStarved` was deleted: **"A check that cannot fire is a claim, not a
check."** Any check you add for parallel PPM must be shown to *fire* on a real input — ship the
discriminating pair, not just the positive instance. This is the same defect the previous session
found in `layeringOK`: its compatibility clause had a soundness theorem, a passing instance, and had
never rejected anything, because every instance passed `allCompat = fun _ _ => true`.

---

## 6. Traps

- **A12: `FormalRV/System/` contains 45 superseded models that contradict the frozen document.** The
  audited artifact is the closure of **six** modules (`SysProg`, `Schedule`, `Compile`,
  `ShorSchedule`, `Machine`, `VM` — see `scripts/checks/check_system_ledger.py:53-61`); the tree holds
  **67–68**, and `lake build` builds nearly all of them. ~45–46 re-model a quantity the shipped VM
  computes **and disagree with it** (e.g.
  `Compose/QECDeviceTotals` says 22,071,129 physical against `estimate_costs.py`'s 19,248,768).
  Several are `#verify_clean`-gated, which reads as endorsement. `scripts/checks/system_ledger.tsv`
  classifies every one; `scripts/checks/check_system_ledger.py` fails CI if a module is unaccounted for.
  **Do not quote a `System/` number without checking the ledger classification first.**
- ⚠ **"14 theorems" is wrong.** That figure is `VM.lean` alone. The six audited roots carry
  **~112 `#verify_clean`-gated theorems** (15/12/33/28/11/13). Do not repeat the smaller number.
- The system layer is **frozen**. Defects you find after the freeze are **errata**, not scope
  expansion. Record them; do not silently redesign.
- `Descent/` is read-only.
- Verify before believing anything in this file, including §2's layering conclusion.

---

## 7. Recommended first increment

Revised after verifying §3b. Smallest sequence that produces a real, checkable result:

0. **Fix the build (§2).** `git add` the two untracked `System/` files; decide whether
   `FormalRV.System.Compile` and `FormalRV/Audit/CainXu2026.lean` belong in `FormalRV.lean`. Until
   this is done, nothing you check is checked.
1. **Read `docs/design/SYSTEM_MODEL_ASSUMPTIONS.md` end to end.** Non-negotiable; it is the spec.
2. **Read `BatchCompile.lean`, `Kernel/Syntax.lean:195` and `PPMContract.lean:230` before designing
   anything.** The batch language, the `mergeBatch` kernel statement and the disjointness admission
   check all exist. Your job is to connect them to `sched`, not to re-invent them.
3. **Resolve G3 explicitly** — option (a) or (b) from §3b, in writing, with the reason.
4. **Emit one LP listing.** Add an entry to `scripts/DumpListings.lean` producing a
   `cainxu-lp-d20`-provenanced `.sysprog`. Success criterion: it does **not** fault with
   `ScheduleMismatch`. This is mechanical and it is the first thing that will actually run.
5. **Ship one discriminating pair through the VM**: a two-merge layer that is sound, and one that is
   not. Per §4.1 you should expect the VM to **accept both** — and that negative result, made
   concrete, is a genuine finding about where the audit boundary sits. Do not paper over it; it is
   the honest answer to "can the VM audit parallel PPM?", which is **no, and here is the proof**.

Do **not** start by trying to cost N = 15. The costed point does not even satisfy the semantic
theorems' hypotheses (§3), and the code has distance ≤ 2.

---

## 8. Useful commands

```bash
cd c:/Users/yezhu/Documents/FormalRV
LEAN_NUM_THREADS=1 lake env lean <file>          # typecheck one file, prints #verify_clean verdicts
LEAN_NUM_THREADS=1 lake build <Module.Path>      # only when an .olean is needed downstream
python scripts/checks/check_layering.py                 # must exit 0
python scripts/checks/check_closure.py                  # must exit 0
python scripts/checks/check_claims.py                   # must exit 0
python scripts/checks/check_system_ledger.py            # must exit 0
```

Parity check before staging (every `^theorem ` needs a `^#verify_clean `; beware a wrapped docstring
line that begins with the word "theorem" — it inflates the count):

```bash
f=<file>; echo "$(grep -c '^theorem ' $f) $(grep -c '^#verify_clean ' $f)"
```
