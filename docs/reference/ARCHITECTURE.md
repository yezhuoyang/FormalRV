# FormalRV — Architecture & Dependency Rules

The one-page map a fresh agent (or reviewer) reads **first**. It states the layers, the allowed
dependency directions, and the frozen boundaries. Detail lives in
[REFACTOR_PLAN_SPEC_DRIVEN.md](../history/refactoring/REFACTOR_PLAN_SPEC_DRIVEN.md) (the migration plan) and
[GLOSSARY.md](GLOSSARY.md) (the controlled vocabulary). Headline theorems are indexed in
[API_INDEX.md](API_INDEX.md); paper claims in `claims.yaml`; known debt in `docs/maintenance/TECHNICAL_DEBT.md`.

> **Status (2026-07-24):** this describes the **target** architecture and the rules enforced going
> forward. The repo is mid-migration (strangler); some current edges violate these rules and are
> **grandfathered** in `check_layering.py` (warn-only) — see *Baseline* below. New code must comply.

## 1. Layers (dependencies point DOWN only)

```
Infra          Verifier (the #verify_clean gate), Codegen (QASM/Stim emit), Qualtran bridge
  ↑
Core           Gate / EGate / UCom(BaseUCom) IRs · basis-state & channel semantics · probability
  ↑
Semantics      PauliRotation · QFT  (denotation targets)
  ↑
Obligation     Contract/ — the proof OBLIGATIONS, parameterised over gadget/IR/state/cost.
               `Contract/Obligation.lean` has ZERO theorems and ZERO FormalRV imports;
               only `Contract/Instances/*` names an IR.                    (see §3b)
  ↑
Interface      Framework (L1–L4 contracts) · Resource/Interface  — the CONTRACTS, no proofs
  ↑
Arithmetic     adder / controlled-mod-add / mod-mult / lookup  (Spec · Impl · Correctness · Cost)
  ↑
Algorithm      ShorLanguage (the frozen program AST) · Shor order-finding · QPE
  ↑
Resource       counters / cost composition / certificates   (imports ONLY Core + leaf IRs)
  ↑
PPM            Pauli-product measurement · magic factories                        (L3 logical)
  ↑
QEC            codes · stabilizer schedule · lattice surgery · logical layout     (L4 — DEMAND side)
  ↑
System         hardware mapping · scheduling · syscalls · device / invariants     (SUPPLY side)
  ↑
Papers         Audit/<paper>/  — thin: Adapters/ (weld impl→contract) + Claims/ (interface-only) + capstone
  ↑
Public         curated exported API  →  consumed by Audit/HEADLINES (the build-gated ledger)
```

> **QEC and System are DIFFERENT layers (do not conflate).** QEC is the **demand side** — a syntactic
> object over infinitely many virtual qubits, logical-cycle time only. System is the **supply side** —
> hardware mapping, wall-clock time, and system calls. The dependency runs **System → QEC** (System
> schedules the QEC demand); **QEC never imports System** (R1) and never imports Shor/Audit (R2).

**Track 1 (current):** we do **not** physically re-tree yet. The 16 existing top folders stay; the
layering above is enforced by `check_layering.py`, and per-paper `API.lean` facades + `Adapters/`/`Claims/`
subfolders provide the logical structure while files remain physically distributed. Physical
consolidation is the *last*, lowest-value phase.

## 2. Import rules (`scripts/checks/check_layering.py`)

Enforced today (hard-fail): **R1** QEC ↛ System · **R2** QEC ↛ Shor/Audit · **R3** Resource imports only
Core / leaf-IR / Resource. Being added (warn-only first, then hardened by category):
- **R4** no paper ↛ *different* paper (`Audit/<A>` ↛ `Audit/<B>`; no cross `Shor/CFS` ↔ `Shor/GidneyInPlace`).
  Ships **warn-only with an allowlist** — the current baseline is non-empty and partly load-bearing
  (e.g. `EHEffOracleMarginalCongr` is itself a `HEADLINES` capstone). Grandfather existing edges; fail on new.
- **R5** no upward imports (`Arithmetic` ↛ `Shor`; `Core` imports only `Core` + Mathlib; …).
- **R6** no whole-library `import Mathlib` / no root-umbrella in production internals.
- **R7 (adapter exception — NOT a filename match):** a paper's `Claims/` may not import implementation
  internals; its `Adapters/` **may** import approved implementations + contracts; adapters may not import
  another paper.
- **R8 (program firewall):** `ShorLanguage/` · `Shor/Program/` · `Shor/Specification/` may not import
  backends, proofs, resource, papers, or `Public/`. *The algorithm is meaningful before any implementation
  exists.*
- **R9 (high-fan-in freeze — LOAD-BEARING for time-feasibility):** micro-contract/adapter obligations MUST
  live in **new leaf modules** and MUST NOT edit any allowlist module (§4). One proof landed inside one of
  these triggers a 44–85 % rebuild *per iteration* under the OOM-forced `LEAN_NUM_THREADS=2` cap.

## 3. The program/proof separation (frozen vs proved)

One **family** of frozen symbolic programs (`orderFindingProgram`, `cosetOrderFindingProgram`,
`ekeraHastadProgram`, later `shorFactor`) — each the exact subject of one paper's claim. Semantic
correctness, resource correctness, and lowering all refer to the **same** frozen program via the
`f : Nat → BaseUCom` backend seam. The frozen boundary (owned in `CODEOWNERS`, changed only by an
out-of-band approver):

```
FROZEN:  ShorLanguage/Syntax · ShorLanguage/Operations · Shor/Program/* · Shor/Specification/*
         (syntax, op signatures, AST, semantics `denote`, ShorPre, ShorPost, AlgorithmManifest)
              │  (may be imported by, never imports)
PROVED:  Shor/Semantics · Shor/Backend · Shor/Compilation · Shor/Verification · Shor/Resources
```
Anti-cheat = frozen boundary + out-of-band approver + a *semantic* `#guard` digest (pins `denote`/`ShorPre`/
`ShorPost` on canary inputs, not AST bytes only) + a compiling non-vacuity canary. See plan B1.

**The strongest of these is structural, not procedural.** `Shor/Specification/Algorithm.lean`'s
`RunSpec` carries `admissible` and `achievable` as **required fields**: a specification cannot be
constructed without exhibiting an admissible configuration and an achievable value. This exists
because the opposite failure actually shipped — the frozen vanilla capstone's precondition forced
`2^bits = 2N`, excluding every odd modulus, and passed the AST digest, CODEOWNERS, 41
`#print axioms` lines and the full build, because *every one of those is satisfied by a vacuous
theorem*. A required witness field is not. `ProgramAdapters/VanillaManifest.lean` discharges both
witnesses at `N = 15`, which the degenerate regime provably cannot reach.

## 3b. The obligation/proof separation (`FormalRV/Contract/`)

The second boundary: **what must be proved** is a separate, separately-importable artefact from
**the proof of it**. Enforced structurally, not editorially:

| invariant | check |
|---|---|
| `Contract/Obligation.lean` contains no proof | `grep -c "^theorem\|^example\|:= by" → 0` |
| it depends on no FormalRV module | its only `import` is `Mathlib.Order.Basic` |
| only instances name an IR | `Contract/Instances/{GateIR,CircIR}.lean` |

Every predicate is parameterised over the call-site type, the circuit IR, the state space, the
decoder/spec, and the cost profile — so a second paper's gadget, in a second IR, with a vector
cost, reuses the vocabulary instead of adding a fourth copy of it. `SameAction` relates
implementations **across IRs**, which is what a weld or compiler-correctness theorem produces, and
every semantic obligation transports along it.

Two instances exist and both are in the default build target (so their `#verify_clean` gates run):
the Phase-1B controlled-mod-add pilot (`Arithmetic/ControlledModAdd/Generic.lean`, ten `↔`
theorems proving the pilot's predicates *are* the generic ones) and the `Adder` interface
(`Arithmetic/AdderContract{,Backends}.lean`, unbundled and instantiated at **both** real backends).
Details and the consumer table: [`FormalRV/Contract/README.md`](../../FormalRV/Contract/README.md).

## 4. High-fan-in freeze allowlist (R9) — measured reverse-closure (`affected_build.py --baseline`)

Do **not** land micro-contract/adapter proofs inside these; put obligations in new leaf modules.

| Module | Rebuilt if edited |
|---|---|
| `Core.QuantumGate` | 85.1 % (1362 / 1601) |
| `Core.Gate` | 78.6 % (1259) |
| `Arithmetic.Cuccaro.Cuccaro` | 70.8 % (1133) |
| `Shor.MainAlgorithm.ContinuedFractionBridge` | 59.2 % (947) |
| `Arithmetic.Adder` | 47.3 % (758) |
| `Shor.VerifiedShor.VerifiedShorTheorem` | 44.3 % (710) |
| `Shor.VerifiedShor.ControlledModAddLayer` | 44.0 % (705) |

## 5. Build validation (four levels)
1. **Target build** — local theorem edits.
2. **Affected-layer build** — a completed micro-contract ticket.
3. **Reverse-dependent closure** — interface changes & file moves: `python scripts/build/affected_build.py
   --affected <Changed.Module …>` (includes the `HEADLINES`/`Verifier` sentinels; warns at ≥60 %).
4. **Full / sharded build** — batched checkpoint, nightly, before merging an architectural branch.

`grep`-to-zero is a helper for renames, **not** a validation — module names are also referenced by scripts,
doc generators, build targets, and CI.

## 6. Baseline (2026-07-24, `python scripts/checks/check_layering.py`)
Library = **1601** modules.
- **HARD (R1–R3) — currently RED (5 violations), pre-existing (importer files unmodified):** `R1`
  `QEC/LogicalLayout/DerivedRoutingBridge → System.Magic.MagicScheduleComplete` and
  `QEC/LogicalLayout/Geometry → System.DeviceLane.RoutingResourceModel`; `R3` `Resource/SysCallCount →
  System.Core.{Architecture,CodedLayout}` and `Resource/SysCallCountLaws → System.Core.ScheduleCombinators`.
  **Triage needed** (not done here — it touches code): either fix the edges, or add legitimate exceptions to
  the R1/R3 allowlists if syscall-counting genuinely needs `System.Core`.
- **WARN-ONLY (37):** `R4` = 11 cross-paper (raw; aggregators normalized to their paper); `R5` = 24 upward
  (`Arithmetic/MCPBridge → Shor`, `Core/DensityPtrace → Shor/Verifier`, `Arithmetic/*Adder → Shor/*`);
  `R6` = 2 whole-Mathlib (`Shor/CFS/TruncationBound`, `QFT/TwoRegisterQFT/Basic`). `R8`/`R9` clean (frozen
  layer greenfield).
