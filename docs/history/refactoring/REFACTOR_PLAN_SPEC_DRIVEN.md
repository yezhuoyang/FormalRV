# FormalRV — Spec-Driven Refactoring Plan **v3** (Phase 0 approved; Phase 1 gated)

**Status:** **Phase 0 is GO** (zero-rebuild, reversible). **Phases 1A/1B are gated** on three conditions
(below). **Nothing here is executed.** No implementation, proof, folder-move, or interface change has been
made. This document supersedes v2 and folds in the second architecture review's rulings + three required
document fixes. All load-bearing claims below were re-verified against the code on 2026-07-24.

**PHASE 1 GO-CONDITIONS (all three required before Phase 1A/1B start):**
1. **B1.9 re-specified to the `f`-family seam** (done in this doc — see B1.9).
2. **The `ShorOp` signature is EH-aware** (done in this doc — see B1.1/B1.6).
3. **The in-flight `audit/ge2021-eh-oracle-m1` reorg commit is green** (a shared multi-hour checkpoint;
   the `ContinuedFractionBridge` import swap alone invalidates ~947 modules / 59% — everything waits behind
   it). This is a coordination action I will not trigger unilaterally.

**Changelog v2 → v3 (the review's required fixes + rulings):**
- **B1.9 was at the wrong altitude** — the whole-circuit `GateEquivalent` framing is withdrawn.
  Re-specified to the **`f : Nat → BaseUCom` / `ModMulImpl` seam**, where translation is a few-line
  discharge that rides `Shor_correct_parametric_modmult` (already ridden by two structurally-different
  backends today).
- **A1 corrected**: `GateEquivalent` has **zero occurrences** in the repo (verified) — removed from
  "already exists." The entire B1.9 object stack (`compileReversible`/`orderFindingProgram`/`ShorProg`/
  `ParamProg`/…) is **net-new** (0 referents each, verified).
- **Anti-cheat made real**: a `CODEOWNERS` file (none exists today, verified) + an **out-of-band approver**
  + a **semantic digest** (`#guard` battery over `denote`/`ShorPre`/`ShorPost`, not AST-bytes only) + a
  **compiling** canary (`interval_cases`, not bare `by decide` — the `by decide` form does not elaborate).
- **A hard `check_layering.py` firewall rule** added: micro-contract/adapter obligations MUST be new leaf
  modules and MUST NOT edit the high-fan-in allowlist — this is **load-bearing for time-feasibility**, not
  optional.
- **B2.4 re-scoped to re-homing only**; `R4c` (routing the multiplier through the interface) declared out
  of scope; the plain `Adder` interface proposed as the lower-risk B2 template first.
- **Rulings folded in** (Part I): 4 circuit-ops + a separate `ClassicalRecovery` relation; ship a protected
  generator function first; both CODEOWNERS + out-of-band approver; first family **coset- and EH-aware
  now**; `affected_build.py` built in Phase 0 as a thin `importGraph` wrapper; commit-reorg-first and
  sharded-CI are explicit Phase-0 deliverables.

Governing philosophy unchanged from v2 (stable specs + certified interfaces; strict downward deps;
implementations opaque; strangler, never big-bang; success = a fresh agent reads < 10 files).

**What changed from v1 (changelog):**
1. B1's "add Cost + a measured variant to the existing contract" is **withdrawn**. Replaced by **five
   independently-provable micro-contracts** + an optional aggregate (Part B2).
2. Cost stays a **separate cost-model-parameterized relation** — never a contract field.
3. Measured vs reversible become **parallel interfaces over a common observable spec** — never a
   measured field inside the reversible `BaseUCom` contract.
4. **New Part B1: a frozen program-family layer** (`ShorProg`/`ParamProg` + `AlgorithmManifest`) — the
   answer to the "separate the Shor program from the proof" requirement.
5. Dependency direction corrected: **`Public` depends on `Interface`; `Audit/HEADLINES` depends on
   `Public`** (never the reverse).
6. Validation becomes **four levels** incl. a reverse-dependent-closure build tool; grep-to-zero is no
   longer treated as sufficient for moves/API changes.
7. Guardrail narrowed: **existing headline/public theorem statements** are frozen; **new contract and
   adapter theorems are allowed** (spec-driven development adds statements).
8. Sequencing: **spine + program-family first (Phase 0 concurrent); physical folder moves opportunistic**,
   not folders-first.

**Governing principles** (adopted): organize around stable specs + certified interfaces, not papers or
local proofs · strict downward dependency direction · implementations opaque to downstream · strangler
migration, never big-bang · success test = *a fresh agent reads < 10 files before proving something*.

**Hard constraints:** no changes to existing headline/public theorem statements (new contract/adapter
theorems allowed) · measured/reversible/coherent twins are load-bearing and preserved · the `Program/`
layer is meaningful before any implementation exists · nothing lands until the in-flight
`audit/ge2021-eh-oracle-m1` reorg is committed; proof-touching phases wait until the proof-simplification
agent is clear.

---

## Part A — Current state (evidence-grounded)

### A1. What already exists — do NOT rebuild
| Asset | Where | What it is |
|---|---|---|
| Deep-embedded **circuit ASTs** | `Core/Gate.lean:28` (`Gate`), `Shor/MeasUncompute.lean:42` (`EGate`, measured), `Core/QuantumGate.lean:63` (`UCom`/`BaseUCom`), `BaseCom`, `PPM/Syntax/Program.lean:66` (`PPMStmt`) | First-class, inductive, with denotations (`applyNat`, `uc_eval`, `c_eval`, channel semantics). The SQIR/Qbricks-style deep embedding — **at the circuit level, already present.** |
| **Circuit serializers** | `Codegen/EGateQasm.lean` (`toQasmE`, `emitEGate`), `Codegen/GateQasm.lean` | Circuits already serialize to QASM — reusable for the audit-manifest idea. |
| **Backend abstraction (separation 2)** | `Arithmetic/MCPBridge.lean:807` `Shor_correct_parametric_modmult` | Proves the success bound over **any** `f : Nat → BaseUCom` satisfying `ModMulImpl`. |
| **Contract stacks** | `Shor/VerifiedShor/*` (`ControlledModAddImpl`→`VerifiedModMulFamily`→`shorCorrect`), `Arithmetic/Adder.lean` (`Adder` + `cuccaroAdder`/`gidneyAdder`), `System/*` (`SpaceTimeInvariant`/`PPMScheduleCert`), `Framework/*` (L1–L4 structures, `CostModel`/`ResourceEstimate`) | Real certified interfaces already consumed opaquely. |
| **Named bridge/weld theorems** | repo-wide (`_weld`, `_bridge`, `cainxu…_outer_eq_reversibleStageAt`) | Twins connected by named refinement, not re-derived — the mechanism a strangler needs. |
| **The parametric `f`-seam** (the load-bearing one) | `Arithmetic/MCPBridge.lean:807` `Shor_correct_parametric_modmult`; `ModMult/Internal/Family.lean:23` `f_modmult_circuit_verified_bits` + `ShorFromVerifiedModMulFamily.lean:150` `_MMI`; `VerifiedShor/…correct_general_via_interface` | The headline touches the backend **only** through `uc_eval (QPE_var_lsb m (n+anc) f)`. This one seam already carries **two structurally-different backends** (SQIR/Cuccaro **and** the windowed family) to the same bound. |

> **Net-new (0 referents each, verified — do NOT list as existing):** `GateEquivalent`, `compileReversible`,
> `compileMeasured`, `orderFindingProgram`, `existingVerifiedCircuit`, `ShorProg`, `ParamProg`. The entire
> B1.9 object stack is greenfield; the `Program/` leaf layer has zero existing importers.
| **`#verify_clean` gate + `HEADLINES.lean`** | `Verifier/`, `Audit/HEADLINES.lean` | Axiom-cleanliness gate + build-gated ledger of ~8 capstone *names*. |
| **`docs/reference/GLOSSARY.md` + 15 subsystem READMEs** | root + folders | Vocabulary + orientation — **done this cycle.** |

### A2. The real gaps this plan targets
- **No high-level algorithm AST.** `probability_of_success` (`…/ShorStatesAndHeadlineStatements.lean:81`)
  is a `noncomputable def` — the QPE skeleton is baked into a Lean function, not a `ShorProg` data term.
- **Classical control is functions + probability theorems** (`NumberTheory/ShorFactoringEndToEnd.lean`,
  `OrderToFactor.lean`) — no `sample/gcd/ite/forLoop/retry` syntax.
- **No single canonical program.** ~50 distinct modexp objects + many `shor*` builders; the papers run
  **different algorithms** — vanilla order-finding (`probability_of_success`), coset
  (`probability_of_success_E2coset`), Ekerå–Håstad (`ehWelded…`). A single `shorProgram` cannot underlie
  the corpus.
- **No freeze on the *algorithm*.** `#verify_clean` gates axioms; `HEADLINES` gates names; nothing freezes
  the algorithm *definition*. An agent can adjust a builder and the theorem still "passes."
- **Contract layer uneven** (adder/modexp/QPE ad-hoc; paper folders weld against concrete impls — 156
  internal imports); **`Shor/` god-package** (117 loose files); GE2021 split across 3 folders.

---

## Part B — Two architectures, designed together

The program-family layer (B1) and the micro-contract pilot (B2) are **not competing refactors**. The
program declares **what operations Shor requires**; the pilot demonstrates **one concrete operation
satisfying those requirements through separately provable certificates**. They meet at the operation
signature (B3), which must be reviewed **before** either proceeds.

### B1 — The frozen program-family layer (NEW)

**B1.1 — Freeze a *family* of symbolic programs, not one artificial `shorProgram`.**
Separate audited top-level programs, each the exact subject of its paper's claim:
`orderFindingProgram` (vanilla, fixed-`(N,a)`) · `cosetOrderFindingProgram` · `ekeraHastadProgram` ·
(later) `shorFactor` (complete randomized factoring). Shared pieces may be reusable *constructors*, but
**every paper claim must identify one exact audited top-level program.**

**Ruling q4 — the family design must be coset- AND EH-aware from the start.** The layer is greenfield
(zero migration cost), and Ekerå–Håstad + coset are the algorithms that actually drive the corpus. Freezing
a vanilla-only skeleton would force a **Phase-4 re-freeze of the CODEOWNERS-gated manifest** — the most
expensive change class — for exactly those families. So the syntax + `ShorProg` type must **parameterize**:
(i) **register arity** (EH is two-register: `IQFT ⊗ IQFT`), (ii) **QFT realization**, (iii) the **success
predicate** (order-finding peak vs EH `≥ 1/8` good-pair vs coset), and (iv) the **recovery** map
(continued-fraction order vs EH lattice recovery). EH will **not** translate through a vanilla-shaped
signature — it is a genuinely different algorithm — so the signature must admit it *by parameter*, even
though only vanilla fixed-`(N,a)` is **built** first (B1.8). The claim ledger row:
```
program_id:          vanilla_order_finding_v1
ast_digest:          <hash>
syntax_version:      <...>
semantics_version:   <...>
specification_id:    <...>
correctness_theorem: <FQN>
resource_theorem:    <FQN>
backend:             <FQN>
paper_claim:         <paper §/eq/table>
```
This binds each reported resource number to an *exact algorithm*, not merely "Shor."

**B1.2 — The *parametric* program must be hashable, not just one instance.**
Hashing `orderFindingProgram cfg` for a fixed `cfg` freezes only that instance. Prefer a **closed
symbolic AST whose parameters are explicit syntax**:
```lean
def orderFindingProgram : ParamProg := ...   -- refers syntactically to N, a, phaseBits, …
def instantiate : ParamEnv → ParamProg → ShorProg
```
The symbolic `ParamProg` is serialized and audited **once**. *If* v1 ships the skeleton as a Lean
generator function instead of a closed `ParamProg` (acceptable as a first step), the plan must state how
the **generator source itself** is protected and versioned (owned/approved file + manifest over the
generator's rendered form) — see B1.3.

**B1.3 — The digest alone is theater; the whole boundary + an out-of-band approver is the mechanism.**
An agent could leave the AST bytes **identical** yet redefine `denote`, weaken `Success`/`ShorPost`, or
strengthen the precondition until it is unsatisfiable. And `#guard serialize p = expectedDigest` controls
nothing if the same PR can edit **both** sides. Three fixes make the anti-cheat real (all required):

1. **An out-of-band approver.** There is **no `CODEOWNERS` file today** (verified). Phase 0 adds one that
   assigns the frozen modules (below) to an approver **who cannot be the PR author** — or a freeze-auditor
   agent that is not the proving agent. Without an out-of-band party, the manifest is an audit *trail*, not
   a *control*.
2. **A *semantic* digest, not AST-bytes only.** Add a `#guard` battery pinning the *meaning*, so an
   identical-AST-but-redefined-`denote` cannot pass:
   ```lean
   #guard (denote orderFindingProgram canaryState) = expectedCanaryOutput
   #guard decide (ShorPre  auditedCfg canaryInput)  = true
   #guard decide (ShorPost auditedCfg canaryInput canaryOutput) = true
   ```
3. **A *compiling* non-vacuity canary.** `example : ValidConfig rsa15Example := by decide` does **not**
   elaborate (no `Decidable` instance for the ∀-order-minimality clause, even under full Mathlib). Use the
   discharging form:
   ```lean
   theorem orderFindingPre_satisfiable (cfg) : ValidConfig cfg → ∃ input, ShorPre cfg input
   example : ValidConfig rsa15Example := by
     unfold ValidConfig; refine ⟨?_, ?_, ?_⟩ <;> first | decide | (intro s hs hsr; interval_cases s <;> decide)
   ```

The protected boundary (the frozen set) is therefore **all of**: program syntax · operation signatures ·
program AST · semantics (`denote`) · input precondition (`ShorPre`) · success/postcondition (`ShorPost`) ·
configuration validity · the `AlgorithmManifest`. Encode the manifest in the CODEOWNERS-gated audit module;
expected manifests are never editable in the PR that changes the AST:
```lean
structure AlgorithmManifest where
  programId : String ; version : Nat ; astDigest : Digest
  syntaxVersion : String ; semanticsVersion : String
  specificationId : String ; operationSignature : String
```

**B1.4 — Serialize the *abstract skeleton*, not just compiled circuits.**
The existing `GateQasm`/`EGateQasm` serialize a *compiled* circuit — which is *below* the twin split and
does not freeze the common program. Add a canonical serializer + readable renderer for `ShorProg`/
`ParamProg`, so the same skeleton renders as: readable pseudocode · canonical serialized AST · reversible
compiled circuit · measured compiled circuit. **The human-readable pseudocode is generated from the AST,
never maintained separately.**

**B1.5 — The measured/reversible refinement square (must be explicit).**
```
                 abstract observable semantics
                        denote(program)
                        /              \
           reversible refinement    measured refinement
                      /                  \
        compileReversible(program)   compileMeasured(program)
              Gate / UCom                   EGate
```
The measured and reversible artifacts **need not be circuit-equivalent**; they must agree on the relevant
observables, via `ReversibleImplements spec revCircuit` / `MeasuredImplements spec measCircuit`, **or**,
where the existing development already proves correctness through a proxy, via a named
`MeasuredObservableEquivalent measCircuit revCircuit` weld. The plan does **not** demand a direct
measured-channel proof where a named weld is the intended certified route (this preserves the repo's
load-bearing twins and memory's "resource on the measured object, correctness via proxy" rule) — **but
every proxy route must be explicit and must end at the exact compiled program.**

**B1.6 — The operation inventory + micro-contract seam.**
**Ruling q1 — `ShorOp` holds only the *circuit-stage* ops; `recoverOrder` moves OUT.** `recoverOrder` is a
classical `Nat → Nat` post-processor that never touches `uc_eval`/`Gate`/`EGate` and never compiles to a
gate (and is provably vacuous for EH at corpus params), so putting it in a circuit-op inductive is a
type-level category error. It lives in a **separate `ClassicalRecovery` relation** outside the quantum
program. The four circuit ops (EH-aware per q4 — arity/QFT/success/recovery are program parameters, not op
constructors):
```lean
inductive ShorOp where
  | preparePhase                       -- Hadamards on the phase register(s)
  | controlledModMul (power : NatExpr) -- controlled-U^{2^k}: the arithmetic backend call (the pilot's op)
  | inverseQFT                         -- IQFT (⊗ IQFT for the two-register EH instantiation)
  | measurePhase
-- classical, OUTSIDE ShorOp / uc_eval:
--   def ClassicalRecovery : RecoveryKind → MeasOutcome → Config → Option Nat
```
For **every** operation, distinguish these separately-importable certificates:
`FunctionalCorrect` · `ReturnsZero` · `RestoresBorrowed` · `ResetSafe` · `LayoutSafe` · `CostBound` ·
`Refines`. Which program-level structural theorem consumes which environment:

| Program theorem | Required environment(s) |
|---|---|
| Functional correctness | `FunctionalEnv` |
| Compositional quantum correctness | `FunctionalEnv` + required workspace certs (`ReturnsZero`/`RestoresBorrowed`/`ResetSafe`) |
| Layout validity | `LayoutEnv` |
| Measured resource bound | `CostEnv measuredModel` |
| Gate-lowering correctness | `RefinementEnv` |
| Final paper capstone | the selected combination only |

**B1.7 — The program/proof dependency firewall.**
```
ShorLanguage/Syntax · ShorLanguage/Operations · Shor/Program/* · Shor/Specification/*
        ↓
Shor/Semantics · Shor/Backend · Shor/Compilation
        ↓
Shor/Verification · Shor/Resources
```
`Program/` must **not** import: implementation backends · correctness proofs · resource proofs · paper
modules · `Public/`. The algorithm must be meaningful before any implementation exists. (Enforced by the
extended `check_layering.py`, Part C.)

**B1.8 — Scope the first program narrowly.**
First frozen artifact = **fixed-`(N,a)` quantum order finding** (what most resource papers actually cost).
**Explicitly deferred:** random sampling of `a` · early classical gcd · unbounded retry · expected total
factoring cost · probabilistic-loop semantics. Reserve **separate future constants** now so the three
notions never blur: `orderFindingProgram` (one quantum run) · `shorAttempt` (one attempt) · `shorFactor`
(expected total).

**B1.9 — Strangler adapter at the `f`-seam (RE-SPECIFIED — this is the fix that makes concern #1 a
few-line discharge instead of a per-family skeleton re-derivation).**

The v2 `GateEquivalent(compileReversible …, existingVerifiedCircuit)` framing was at the **wrong altitude**:
there is **no whole-program `BaseUCom`** object — the headline touches the backend only through
`uc_eval (QPE_var_lsb m (n+anc) f)` (`QuantumPrimitives.lean:186`), the QPE skeleton/init/measurement are
frozen Lean functions, and the sole parametric hole is `f`. Taken literally, that adapter would have to
re-emit the `npar_H`/`QFTinv`/QPE wiring from the AST and prove it equal — i.e. reconstruct the frozen
skeleton, the exact "parallel look-alike circuit" B1.9 forbids. (And `GateEquivalent` does not exist —
A1.)

**Specify the seam at the `f`-family / `ModMulImpl` level instead.** `compileReversible` exposes its
`controlledModMul` output as a family `g : Nat → BaseUCom (n+anc)`. The adapter proves `g` satisfies the
existing spec, then rides the theorem that already carries two backends:
```lean
-- 1. the compiled family IS the verified reference family (rfl or one definitional step):
theorem compiled_controlledModMul_eq :
    (compileReversible backend orderFindingProgram).controlledModMulFamily
      = f_modmult_circuit_verified_bits a ainv N bits := rfl   -- def target verified: Family.lean:23
-- 2. therefore it satisfies ModMulImpl + uc_well_typed (reuse f_modmult_circuit_verified_bits_MMI,
--    ShorFromVerifiedModMulFamily.lean:150), and we ride the parametric theorem:
theorem orderFindingProgram_correct (…) :
    probability_of_success a r N m n anc
        (compileReversible backend orderFindingProgram).controlledModMulFamily
      ≥ κ / (Nat.log2 N)^4 :=
  Shor_correct_parametric_modmult … (compiled_controlledModMul_eq ▸ f_modmult_circuit_verified_bits_MMI …)
```
**The true workhorse lemma** (prove once, in the compilation layer): pointwise agreement lifts to the
headline probability, so the adapter never re-derives QPE:
```lean
theorem probOfSuccess_congr_of_uc_eval_pointwise
    (h : ∀ i, i < m → uc_eval (g i) = uc_eval (f i)) :
    probability_of_success a r N m n anc g = probability_of_success a r N m n anc f
```
**Two co-design conditions (verified as real kernel obstructions):**
- **Pin the ancilla in the manifest:** `anc = sqir_modmult_rev_anc bits = 3·bits + 11` (verified in
  `Cuccaro/…/DirtyFlagArithmeticAndPostState.lean:375`). If the compiled `anc` is not pinned to the headline
  instance, the parametric hop will not type-unify — MCPBridge documents this as the hard kernel obstruction
  that blocked a prior fake closure.
- **EH is out of scope for this adapter shape.** It is a different algorithm (two registers, `IQFT ⊗ IQFT`,
  DLP oracle, `≥ 1/8` success, lattice recovery) and will not translate through the vanilla `f`-signature;
  its adapter is a separate Phase-4 instantiation of the (q4) EH-aware signature.

**Acceptance (B1.9):** the headline references the frozen program **through the `f`-seam adapter**;
`compiled_controlledModMul_eq` holds by `rfl` / one defeq step; the manifest pins `anc = 3·bits+11`; **no
parallel skeleton is reconstructed in any proof**; the measured resource theorem references the *measured
interpretation of the same skeleton* (B1.5 weld); the reversible/measured bridge stays explicit.

### B2 — The micro-contract layer (revises v1's B1)

Five **independently-provable** predicates — the unit of labor is one predicate, not the bundle:
```lean
def FunctionalCorrect (spec : ArithmeticSpec) (impl : GadgetImpl)              : Prop := …
def AncillaRestored   (impl : GadgetImpl) (roles : WorkspaceRoles)             : Prop := …   -- see B2.1
def LayoutSafe        (impl : GadgetImpl) (layout : Layout)                    : Prop := …
def CostBound   (model : CostModel) (impl : GadgetImpl) (profile : ResourceProfile) : Prop := model.eval impl ≤ profile
def Refines           (high : HighLevelImpl) (low : LowLevelImpl)              : Prop := …
```
An **optional** aggregate merely *collects existing theorems*, assembled in a tiny `Certified.lean`
integration file (no agent proving one property edits it until its theorem is done):
```lean
structure CertifiedGadget (spec) (impl) (layout) (model) (bound) : Prop where
  functional : FunctionalCorrect spec impl
  clean      : AncillaRestored impl spec.workspaceRoles
  layout     : LayoutSafe impl layout
  cost       : CostBound model impl bound
```
**Downstream consumers request the minimum they need — `CertifiedGadget` is a convenience, not the API:**

| Consumer | Certificates required |
|---|---|
| Logical Shor correctness | Functional (+ usually workspace restoration) |
| Circuit composition | Functional + restoration + layout |
| Resource estimate | Cost (sometimes layout/parallelism) |
| Hardware lowering | Layout + refinement |
| Paper capstone | the relevant combination |

**B2.1 — `AncillaClean` is three notions × semantic level.** A single universal predicate is too weak or
too strong. Distinguish `ReturnsZero` (clean ancilla |0⟩→|0⟩) · `RestoresBorrowed` (dirty ancilla restored)
· `ResetSafe` (measured/reset workspace, safely discardable). And the **semantic level**: basis-state
equality vs arbitrary-superposition (permutation/unitary lift) vs quantum-channel equality/refinement
(measured). Proving a workspace bit is 0 under `Gate.applyNat` is *not* a complete cleanliness theorem
without the lift — so the repo's **basis→unitary bridge is part of the contract architecture**, not a
helper. Shared `WorkspaceRoles` so cleanliness and layout refer to the same roles without fusing:
```lean
structure WorkspaceRoles where
  cleanInputs : Finset Qubit ; borrowedInputs : Finset Qubit
  classicalBits : Finset ClassicalBit ; observableOut : Finset Qubit
```

**B2.2 — Cost is a separate cost-model-parameterized relation** (`ExactCost model impl profile :=
model.eval impl = profile`; `CostBound … ≤ …`). Multiple valid cost theorems per implementation
(logical gate count vs T/Toffoli-after-compilation vs measured-resource vs depth vs expected RUS); a
semantic change must not recompile resource proofs. This matches the repo, where Resource is already a
separate layer (`HasResourceCount`, `CostModel`).

**B2.3 — Measured vs reversible = parallel implementation interfaces over a common observable spec**
(`ReversibleAdderImpl` / `MeasuredAdderImpl` both satisfying one `ArithmeticSpec`), with separate
`ReversibleImplements` / `MeasuredImplements` refinements. **Do not** put a measured program inside the
reversible `BaseUCom` contract.

**B2.4 — The controlled-mod-add pilot (Cuccaro) — RE-HOMING only, not new proofs.**
Chosen because it already reaches `VerifiedShor.correct` and carries the bundled obligations we want to
separate. **The pilot re-homes already-proven theorems into leaf modules and reconstructs the legacy object
in a compatibility file — it proves nothing new.** Layout:
```
Arithmetic/ControlledModAdd/
  Spec.lean · Contracts.lean
  Cuccaro/ { Layout.lean · Functional.lean · Ancilla.lean · Cost.lean · Certified.lean }
  Compatibility/ ControlledModAddImpl.lean   -- reconstructs the legacy object; existing Shor theorems untouched
```
**Scope guards:** `R4c` (routing the *multiplier* through the interface) is a real multi-round refactor and
is **out of scope for the pilot** — the pilot touches only the controlled-mod-add leaf. **Consider doing the
plain `Adder` interface first as the B2 template** (`Adder` already has two real backends `cuccaroAdder`/
`gidneyAdder` with separate proof fields — near-zero proof risk; it de-risks the micro-contract *pattern*
before the harder controlled variant).

**Two acceptance criteria that are NOT free today (must be handled, not assumed):**
- `Cost.lean` "imports no semantic correctness" is **violated as-is** — Cuccaro's current cost path
  projects `WellTyped` out of the *correctness* bundle. Fix first: extract `WellTyped`/sizing into its own
  leaf that both `Cost.lean` and `Functional.lean` import, so cost depends on typing, not on correctness.
- The **per-gadget `AncillaClean` split produces a certificate the whole-circuit headline lift cannot
  consume directly** (gadget-level roles ≠ the QPE-instance workspace). The pilot must include the
  gadget→instance lift lemma (or explicitly defer the headline-level cleanliness consumer) — do not claim
  the split "just plugs in."

**Pilot acceptance criteria** (all required): `VerifiedShor.correct` unchanged **and its axiom report
byte-identical** (the re-homing keeps the headline proof term untouched, so this is free); the four
certificates build **independently**; `Cost.lean` imports no semantic-correctness module (after the
`WellTyped` extraction above); `Functional.lean` imports no resource/system module; `Layout.lean` is
primarily static/decidable; the legacy contract is assembled in one small compatibility file; ≥1 downstream
correctness theorem imports no cost module; ≥1 resource theorem imports no functional-proof internal; a
**second backend** satisfies the same spec without changing it; no new `sorry`/custom axiom/global `simp`;
**no edit to any high-fan-in allowlist module** (C1).

### B3 — Where B1 and B2 meet
The `ShorOp` signatures (B1.6) are the shared contract. `controlledModMul` is exactly the operation the
Cuccaro pilot certifies. The pilot supplies the op-level `FunctionalEnv`/`CleanEnv`/`CostEnv` witnesses; the
generic program theorems (B1.6 table) compose them. **The shared operation signature must be reviewed
before Phase 1A/1B start** — this is the single most load-bearing interface in the plan.

---

## Part C — Import rules, layering & validation

**C1. Extend `check_layering.py`** (today enforces R1 QEC↛System, R2 QEC↛Shor/Audit, R3 Resource↛gadgets):
- **R4** no `Audit/<PaperA>` imports `Audit/<PaperB>` (nor cross-paper `Shor/CFS`↔`GidneyInPlace`).
- **R5** full downward layer table (no upward imports; `Core/` imports only `Core/` + Mathlib).
- **R6** no whole-library `import Mathlib` / no root-umbrella / no `Public` import in production internals.
- **R7 (adapter exception — do NOT filename-match `*Impl`/`*Correctness`):** a paper's `Claims/` may not
  import implementation internals; a paper's `Adapters/` **may** import approved implementations + contracts;
  adapters may not import another paper; a lemma found in two adapters is promoted downward.
- **R8 (program firewall):** `Program/`/`Specification/`/`ShorLanguage/` may not import backends, proofs,
  resource, papers, or `Public/`.
- **R9 (high-fan-in freeze — LOAD-BEARING for time-feasibility, not optional):** micro-contract/adapter
  obligations MUST live in **new leaf modules** and MUST NOT edit any module on the high-fan-in allowlist,
  because a proof landed inside one triggers a 44–85% rebuild *per proof-iteration* under the OOM-forced
  `LEAN_NUM_THREADS=2` cap — the single failure mode that makes the plan time-infeasible. Measured reverse-
  closure (all 1601 modules): **`Core/QuantumGate` 85.1% · `Core/Gate` 78.6% · `Cuccaro/Cuccaro` 70.8% ·
  `Adder` 47.3% · `VerifiedShorTheorem` 44.3% · `ControlledModAddLayer` 44.0% · `ContinuedFractionBridge`
  59%.** Allowlist = exactly those seven.

Roll out **warn-only**, record the current violation baseline first, fix by category, then harden to fail.
**R4 ships warn-only *with an allowlist*, not fail-hard** — its baseline is non-empty and partly
load-bearing (e.g. `EHEffOracleMarginalCongr` is itself a `HEADLINES` capstone that legitimately crosses),
so grandfather the current cross-paper edges and only fail on *new* ones.

**C2. Dependency direction for the public surface (corrected):**
`Interface/internal theorems → Public API → Audit/HEADLINES`. `Public/` must depend on interfaces;
`Audit/HEADLINES.lean` is a **consumer/verifier** of `Public/`, never a dependency of it.

**C3. Four-level build validation** (grep-to-zero is *not* sufficient for moves/API changes — module names
are also referenced by scripts, doc generators, build targets, metaprograms, private-scope imports, CI):
1. **Target build** — ordinary local theorem edits.
2. **Affected-layer build** — a completed micro-contract ticket.
3. **Reverse-dependent closure** — interface changes & file moves.
4. **Full / sharded build** — batched checkpoint, nightly CI, before merging a major architectural branch.

**C4. `scripts/build/affected_build.py Changed.Module …` — build in Phase 0 as a THIN wrapper (~40 lines), not
from scratch (ruling q5).** The `importGraph` dependency (already vendored at `.lake/packages/importGraph`)
ships `graph` and `unused_transitive_imports` execs that emit the forward import `.dot`. The tool: invokes
that exec, **inverts the forward `.dot`**, computes project-local transitive **dependents** of the changed
modules, identifies the maximal affected consumers, emits/executes targeted `lake build`, **always includes
the headline/audit sentinels** (`HEADLINES.lean`, `Verifier/`), and **reports when the affected closure is
effectively the whole project** (real risk: the CFS aggregator alone pulls ~8562 targets; and any
allowlist module is 44–85%). It cannot remove the need for eventual full coverage — when a low-level
interface genuinely affects most of the repo, batch on a refactor branch and run a full/sharded checkpoint
before merge.

**C5. Knowledge-base cross-validation** — `claims.yaml` is the canonical paper metadata (citations,
assumptions, Lean declaration names + `program_id`/`ast_digest`); `HEADLINES.lean` is the canonical Lean
build/audit ledger; a CI script checks that every declaration named in `claims.yaml` exists and is
represented in the ledger; `docs/reference/API_INDEX.md` is generated (or CI-checked) from those two. **Not three
independent truth sources.**

---

## Part D — Target folder structure (Track 1; facades now, physical moves later)

Adopt **Track 1** (keep the 16 top folders; fix the real defects) and enforce the stricter dependency rules
via the checker (C1) **without** a full re-tree. Create **thin logical facades now** —
`Papers/GidneyEkera2021/API.lean`, `Papers/Gidney2025/API.lean`, plus per-paper `Adapters/` and `Claims/`
subfolders (R7) — while the implementation stays physically distributed. **GE2021's three homes remain
physically split**; the facade + adapter boundary is the near-term fix. The 117 loose `Shor/` files and the
folder flattens are **opportunistic**, done when a file is touched — not a blocking phase. Physical
`Papers/<paper>/` consolidation and cosmetic moves are the **last** phase, lowest value.

---

## Part E — Agent knowledge base (4 canonical docs)
`docs/reference/GLOSSARY.md` (done) · `docs/reference/ARCHITECTURE.md` (layers + allowed deps + the firewall diagram) · `docs/reference/API_INDEX.md`
(~30 headline decls; generated/checked from HEADLINES + Public) · `claims.yaml` (the B1.1 rows, cross-validated
per C5) · `docs/maintenance/TECHNICAL_DEBT.md` (from the two audit digests). Keep `CLAUDE.md`/agent instructions short and
point to these.

---

## Part F — Revised sequencing

- **Phase 0 — APPROVED, GO (zero-rebuild, reversible; no proof/code/folder/interface change).** Deliverables:
  1. Commit the staged docs/renames from this cycle.
  2. Write `docs/reference/ARCHITECTURE.md`, `docs/reference/API_INDEX.md`, `docs/maintenance/TECHNICAL_DEBT.md`; design the claim manifest & `claims.yaml`.
  3. Add a **`CODEOWNERS`** file (none exists) assigning the frozen modules to an out-of-band approver (B1.3).
  4. Add the checker rules **warn-only** (R4 with allowlist) + **record the violation baseline** and the
     R9 high-fan-in allowlist.
  5. **Build `affected_build.py`** now, as the thin `importGraph` wrapper (C4).
  6. Record import/build baselines.
  7. **Commit the in-flight `audit/ge2021-eh-oracle-m1` reorg first** — an explicit, shared, multi-hour
     checkpoint (invalidates ~947 modules / 59%); a **coordination action I will not trigger unilaterally**.
  8. **Stand up sharded CI** (the four build levels, C3).
  Items 1–6 I can do solo; items 7–8 need your go-ahead / team coordination.
- **Phase 1A** (program layer): symbolic `ShorProg` syntax + `ShorOp` signatures + the frozen **vanilla
  fixed-`(N,a)` order-finding** skeleton + serializer + `AlgorithmManifest`.
- **Phase 1B** (contract pilot): the controlled-mod-add micro-contract pilot, designed **against the
  Phase-1A operation signature**. *1A and 1B may proceed concurrently once the shared operation signature is
  reviewed.*
- **Phase 2**: the reversible compilation adapter (B1.9) + derive the **existing** correctness theorem
  through the frozen program (axioms unchanged).
- **Phase 3**: the measured interpretation + resource connection **through the existing twin welds** (B1.5).
- **Phase 4**: a second backend (Gidney/`Adder` path) **or** a second program family (coset/EH) — validating
  the abstractions are genuinely reusable; if the spec needs impl-specific exceptions, revise it before
  expanding.
- **Later**: full hybrid factoring syntax (`shorAttempt`/`shorFactor` + probabilistic loop); physical
  paper-folder consolidation; mass aliases/renames; directory flattening. Folder moves stay opportunistic
  throughout.

---

## Part G — Process changes
**Contract-first task tickets** (bounded: read < 10 files; allowed edits = one correctness file + one helper;
forbidden = whole-Mathlib / `Public` import / cross-paper import / new axioms / global simp / changing public
statements; validate = the affected build; accept = target closes, no public-decl change, report new helpers
+ `#print axioms`). **Multi-speed CI** = the four build levels (C3).

## Part H — Guardrails (revised)
- **Statements:** existing headline/public theorem statements unchanged; new contract/adapter theorems
  allowed; old headline is re-proved *through* the new interface.
- **Builds:** no full build per local edit; a full (or sharded) build is **mandatory** for integration
  commits involving interface changes or module moves; affected-closure builds in between; grep-to-zero is a
  helper, not a proof, for moves.
- **Twins:** preserved; measured proxy routes explicit and ending at the exact compiled program.
- **Firewall:** `Program/`/`Specification/` meaningful before any implementation; import restrictions per C1.
- **Sequencing safety:** nothing lands until the reorg is committed; proof-touching phases wait for the
  proof agent to be clear.

## Part I — Rulings (all five resolved) + ranked risks + go/no-go

**Rulings from the second review (folded into the body above):**
| # | Question | Ruling |
|---|---|---|
| q1 | Op inventory / `recoverOrder` | Keep the **4 circuit-stage ops**; move `recoverOrder` OUT to a separate `ClassicalRecovery` relation (never touches `uc_eval`/`Gate`/`EGate`). *(B1.6)* |
| q2 | `ParamProg` vs generator | Ship the **protected generator function first**; manifest over its rendered form. A closed `ParamProg` is greenfield with no consumer — don't let it delay the load-bearing adapter. *(B1.2)* |
| q3 | Manifest protection | **Both** — CODEOWNERS module **and** an out-of-band approver. Blocker for the anti-cheat claim: without an out-of-band party the digest is a trail, not a control. *(B1.3)* |
| q4 | First-family scope | **Coset- and EH-aware NOW** (greenfield, zero migration). Parameterize register-arity, QFT realization, success predicate, recovery. Build vanilla first, but design the signature to admit EH/coset. *(B1.1)* |
| q5 | `affected_build.py` timing | **Build it in Phase 0**, as a thin `importGraph`-exec wrapper (~40 lines). Also make "commit the reorg first" + "stand up sharded CI" explicit Phase-0 deliverables. *(C4, F)* |

**Ranked risks (from the review, carried as live watch-items):**
- **[HIGH]** B1.9 altitude → fixed (f-seam, B1.9).
- **[HIGH]** Vanilla-only `ShorOp` would force a Phase-4 manifest re-freeze for EH/coset → fixed (q4 EH-aware).
- **[HIGH]** Anti-cheat as theater (no CODEOWNERS, AST-bytes-only digest, non-compiling canary) → fixed (B1.3).
- **[MED]** `recoverOrder` miscategorized → fixed (q1).
- **[MED]** Two "free bookkeeping" pilot criteria aren't free (`Cost.lean` pulls `WellTyped` from the
  correctness bundle; per-gadget `AncillaClean` can't be consumed by the whole-circuit lift) → addressed (B2.4).
- **[MED]** R4 baseline non-empty/load-bearing (`EHEffOracleMarginalCongr` is a HEADLINES capstone) → warn-only
  + allowlist, not fail-hard (C1).
- **[ENV]** Single Windows machine, two prior OOM crashes, the 44 GB `lemprobe.exe` leak, `LEAN_NUM_THREADS=2`
  cap — the reason R9 (high-fan-in freeze) is load-bearing.

**GO / NO-GO:**
- **GO on Phase 0 now** — genuinely zero-rebuild and reversible (items F.1–F.6 solo; F.7–F.8 need coordination).
- **NO-GO on Phase 1A/1B** until: (a) B1.9 at the f-seam ✅ (this doc), (b) the `ShorOp` signature is EH-aware
  ✅ (this doc), **and (c) the in-flight reorg commit is green** ⛔ (pending — the one remaining gate).

---

*Next step: with your go-ahead, execute **Phase 0 items F.1–F.6 only** (docs, `CODEOWNERS`, warn-only checker
rules + baseline, `affected_build.py`, claims/manifest design) — no proof, code, folder-move, or interface
changes. I will NOT commit the reorg (F.7) or reshape CI (F.8) without explicit sign-off. Phases 1A/1B remain
blocked until the reorg commit is green and the proof-simplification agent is clear.*
