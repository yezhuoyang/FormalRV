# `FormalRV/Contract/` — the proof-obligation layer

The **abstraction boundary** between *what must be proved* and *the proof of it*
(`docs/history/refactoring/REFACTOR_PLAN_SPEC_DRIVEN.md` §B2; `docs/reference/ARCHITECTURE.md` §3, principle 2).

Everything here is parameterised over the gadget, the IR, the state space, the
call site and the cost profile, because the repo audits several papers and will
audit more. A vocabulary fitted to one gadget in one IR is a description of that
gadget, not an interface.

## The two rules that make this a boundary rather than a folder

1. **`Obligation.lean` contains no `theorem`, no `example`, no tactic proof —
   only `structure` and `def`.** A module may therefore import the obligation it
   must discharge while *provably* importing no proof of it. Every lemma lives
   in `Transfer.lean`. Check it with
   `grep -c "^theorem\|^example\|:= by" Obligation.lean` → `0`.
2. **`Obligation.lean` and `Transfer.lean` import nothing from `FormalRV`** —
   only `Mathlib.Order.Basic`, for `Preorder` on cost profiles. The obligations
   are meaningful before any circuit, gadget, semantics or paper exists. Only
   the `Instances/` modules name an IR.

### Why there is no `#verify_clean` *inside* this layer

`#verify_clean` lives in `FormalRV.Verifier.ProofGate`, and importing it would
break invariant 2 above. The layer's own axiom-cleanliness is gated
**transitively instead**: the 30 `#verify_clean` gates in the instance modules
(10 in `ControlledModAdd/Generic.lean`, 12 in `AdderContract.lean`, 8 in
`AdderContractBackends.lean`) all rest on `Transfer.lean`'s lemmas, so a
disallowed axiom introduced here fails those gates. Gating the boundary from
outside is strictly better than importing the gate into it.

## Layout

| module | contents | imports |
|---|---|---|
| `Obligation.lean` | `Interp` · `WorkspaceRoles` · `FunctionalCorrect` · `ReturnsZero` / `RestoresBorrowed` / `ResetSafe` / `AncillaRestored` · `PreservesInvariant` · `LayoutSafe` · `SpaceBound` · `CostModel` / `CostBound` / `ExactCost` · `SameAction` / `Refines` · `Sequential` / `Additive` · `CertifiedGadget` | Mathlib only |
| `Transfer.lean` | precondition weakening · transport along `SameAction` (cross-IR) · refinement descent · sequential composition · cost algebra | `Obligation` |
| `Instances/GateIR.lean` | the `Gate` IR: `applyNat` interpretation, `Gate.seq` law, T-count / gate-count / depth models (all proved additive), `Gate.WellTyped`, the single-wire observation | `Transfer`, `Arithmetic.Correctness` |
| `Instances/CircSyntax.lean` | the `Circ` **SYNTAX tier**: layout predicates (`typedWithin` / `confinedTo` / `classicalSlotsOK`), the `width` function, the **vector, partial** cost model, and every composition and loop rule for them — no `Interp` anywhere. FormalRV closure: **4 modules** | `Transfer`, `Shor.Program.GateLang` |
| `Instances/CircIR.lean` | the `Circ` **SEMANTICS tier**: the `applyNat` and `denote` interpretations, the `Circ.seq` law, and where the two IR instances meet | `CircSyntax`, `GateIR` |
| `Instances/EGateIR.lean` | the MEASURED IR `EGate` (`base Gate \| mz Nat \| seq`): `applyNat` interpretation, `EGate.seq` law, T-count and Toffoli models, `boundedBy` layout (+ its `Decidable` instances), and the first non-vacuous `ResetSafe` | `Transfer`, `GateIR`, `Shor.MeasUncompute`, `…MeasuredAdderDef` |

### The projection rail (`Transfer` §2b)

`SameAction` equates two `run` *functions*, so it requires both interpretations
to share one state type. The repo's real cross-IR seams do not: `Circ.denote`
carries `(qubits, classical bits)` while `EGate` carries qubits alone, and
`EGate.mz` **discards** the bit it measures, so no faithful classical component
exists to compare against. `SimulatesVia π` — agreement modulo a state
projection — is the honest relation, `SameAction` is recovered at `π = id`
(`sameAction_iff_simulatesVia_id`, machine-checked), and `WorkspaceRoles.pull`
carries the roles. Its scope is enforced by the types: only obligations that
factor through `π` can be stated, so a claim about a measured *outcome* is out
of reach by construction rather than by convention.

## The layering — a strict order, induced by imports

The obligations are separated as *predicates*; that is necessary and not
sufficient.  What decides whether two people can work on this corpus
independently is the **import graph**, and it induces a strict order.  A module
may import only from levels strictly below it, and a certificate module's level
is set by **which obligation it discharges**, not by which gadget it is about.

The tiers are **named for what a module must know**, not numbered, because the
name is the admission rule: a reviewer can place a new module by reading its
statement, without consulting a table.

| tier | contents | may import | must know |
|---|---|---|---|
| **OBLIGATION** | `Obligation.lean` — obligations as data | `Mathlib.Order.Basic` only | nothing; no circuits exist yet |
| **TRANSFER** | `Transfer.lean` — lemmas about the obligations | OBLIGATION | nothing about any IR |
| **SYNTAX** | **the syntactic columns**: layout, space, cost, per IR | TRANSFER + the IR's *syntax* | `wires` / `wireBound` / `hasCall` / `cost?` — **no semantics** |
| **SEMANTICS** | **the interpretations**: `Interp` per IR | ≤ SYNTAX + that IR's semantics | one IR's action |
| **TRANSLATION** | **cross-IR bridges** | ≤ SEMANTICS + two IRs | two IRs' actions |
| **CERTIFICATE** | per-gadget certificates, **one module per obligation** | the tiers its own category needs | the gadget |
| **COMPOSITION** | capstones, witnesses, assembly | anything below | the paper |

The admission rule for the SYNTAX tier is mechanical, and it is the one that
will decide the next IR's split too:

> a declaration belongs to SYNTAX iff its statement mentions neither `Interp`,
> nor a state space, nor any `run` / `applyNat` / `denote`.

**Why SYNTAX exists at all.**  `CostBound`, `LayoutSafe` and `SpaceBound` are
properties of the emitted *term*, not of its action — the same fact §"What
deliberately does NOT transfer" records.  Splitting `SeqOp` out of `Sequential`
(so `Additive` is stated over the constructor rather than over an
interpretation) is what moved cost out of SEMANTICS and into SYNTAX.  Before
that split, every `…Additive` theorem carried an `inState` its proof never used,
and a resource claim could not be made without first fixing a state space.

**Why the tier is the obligation, not the gadget.**  This is the property that
makes work independently assignable.  "Prove this gadget's layout" is a SYNTAX
job needing no semantics at all; "prove its read" is a TRANSLATION/CERTIFICATE
job.  Two people, two modules, no shared file, no coordination.  If a gadget's
certificates live in ONE module, that module sits at the maximum of its
categories' tiers and drags every consumer up with it — the separation bought by
the predicates is handed straight back at the module level.

⚠ **This has already gone wrong once.**  The first round of GE2021 certificate
modules fused all five categories per gadget: the adder's certificate imported
eight modules, so a consumer wanting only its footprint claim transitively
pulled in the `Circ`→`Gate` bridge, `AdderContract` and 19 `decide`-based
witnesses.  `certifiedGadget_iff` was still honest; the import graph was not.
The rule above is the repair, and the reason it is written down rather than
merely intended.

**And now enforced, not merely written down.**  `scripts/checks/check_layering.py`
(CI, every push) assigns every module in `Contract/**` and
`Shor/ProgramAdapters/**` a tier from `TIER_PATTERNS` and fails the build on:

* **R10** — any **upward** edge.  The rule is `rank(tier u) ≥ rank(tier v)`, not
  "strictly below": same-tier edges are legitimate (`Adder/Functional` needs
  `Adder/Anchor`) and cycles are already impossible in Lean, so "no edge points
  up" is the whole enforceable content of the order.
* **R11** — OBLIGATION imports no `FormalRV`, TRANSFER only the obligations,
  **SYNTAX only IR syntax and the proof gate** — never a semantics module.

Tiers are matched on the module name, so `*.Layout` is SYNTAX *in any gadget
folder* and `*.Functional` is CERTIFICATE in any: "the tier is the obligation,
not the gadget" is checked rather than intended.  The script self-tests its 20
rules (each must fire on a violation *and* stay silent on the shape it permits)
before it reads the repo, so a green run means teeth rather than silence.
`check_closure.py` pins the same split *transitively*, so it cannot be undone
three modules away.

⚠ **Turning it on found 5 live violations.**  Two were caused **in this
directory**: `Instances/CircIR.lean` fused the syntactic columns with `interp`,
so a layout certificate could not reach `confinedTo` without importing an
`Interp`.  **Repaired** by splitting `Instances/CircSyntax.lean` out — both
files share the namespace `FormalRV.Contract.CircIR`, so no consumer was
renamed and importing `CircIR` still yields the whole instance.

Measured honestly: the split moved a footprint claim's Contract-side dependency
from a 35-module closure to a **4-module** one, but only **2 modules** left
`Runway/Layout`'s *total* closure (412 → 410) — `GE2021Paper` already drags in
the rest, and that weight is R8's problem, not this rule's.  The win is
structural rather than numeric: the claim is now provably independent of the
semantics, and `CircSyntax` is importable by a consumer not already carrying a
program.

The remaining **3** violations are one root cause, baselined in
`KNOWN_TIER_VIOLATIONS`: `GE2021/Adder/Layout.lean` leans on its gadget
`Anchor`, and through it on `Equiv` and `AdderContract`.  `Runway/Layout` needs
no anchor at all, which is the proof the shape is achievable; the adder's
version is blocked on restating the `cMajBody`/`cUmaBody` ASTs — new text rather
than a re-homing.

## Consumer table — request the minimum, not the bundle

`CertifiedGadget` collects; it never creates (`certifiedGadget_iff` proves it).
A consumer that needs one certificate must be able to require one certificate,
or the separation is given straight back.

| consumer | certificates required |
|---|---|
| logical correctness | `FunctionalCorrect` (+ usually a workspace certificate) |
| circuit composition | `FunctionalCorrect` + `RestoresBorrowed` / `PreservesInvariant` + `LayoutSafe` |
| resource estimate | `CostBound` / `ExactCost` (sometimes `SpaceBound`) |
| hardware lowering | `LayoutSafe` + `SameAction` |
| paper capstone | the relevant combination only |

## What deliberately does NOT transfer

`CostBound`, `LayoutSafe` and `SpaceBound` do **not** descend along a
refinement: they are properties of the emitted *term*, not of its action, and
refining to a cheaper or differently-shaped circuit is the entire point.
`Transfer.cost_does_not_descend_along_refines` exhibits a two-implementation
counterexample, so the asymmetry is machine-checked rather than asserted.

## Instances in the repo

| gadget | module | what it demonstrates |
|---|---|---|
| controlled modular adder (Cuccaro/SQIR) | `Arithmetic/ControlledModAdd/Generic.lean` | the Phase-1B pilot's seven predicates **are** the generic ones — ten `↔` theorems, `#verify_clean` |
| `Adder` (both backends) | `Arithmetic/AdderContract.lean`, `…Backends.lean` | a gadget with a different call site, an infinite frame, and an abstract workspace invariant; `cuccaroAdder` and `gidneyAdder` satisfy the same spec unchanged |

## The two generalisations the second instance forced

Neither was visible from the pilot alone, which is why the second instance was
built before the abstraction was declared finished:

* **Roles are predicates, not lists.** The frame condition — "every wire outside
  `[q, q + span n)` is untouched" — is `RestoresBorrowed` over an *infinite*
  borrowed set. Every gadget in this repo restates a frame condition by hand
  (`Adder.frame`, the `_oob` families, the per-paper `preserves_outside`
  lemmas); they are all this one obligation, and a list-valued role could not
  say it.
* **`PreservesInvariant` is the general workspace obligation.** `Adder.ancClean`
  is an abstract state predicate, not "a wire reads 0". `ReturnsZero` is its
  special case (`returnsZero_iff_preservesInvariant`, by `Iff.rfl`).

## Known gaps

* The four unrelated cost abstractions in the repo (`Framework.CostModel`,
  `Resource.HasResourceCount`, the pilot's own `CostModel`, `GateLang.Cost`) are
  **not yet unified**. This layer subsumes the scalar and the vector case in one
  `CostBound`, and `ControlledModAdd/Generic.lean` proves the pilot's models are
  `GateIR`'s; `Framework.CostModel` and `HasResourceCount` are untouched.
* ~~No measured-IR (`EGate`) instance yet.~~ **CLOSED** by
  `Instances/EGateIR.lean`. `EGateIR.mz_resetSafe` is the first non-vacuous
  `reset` role in the repo, and `reset_is_not_returnsZero` proves the two roles
  are genuinely different obligations rather than one wearing two names.
* **`EGateIR` is deliberately partial, and the reason is import weight, not
  oversight.** `EGate`'s cost and typing functions are scattered over four
  namespaces (there is no `namespace EGate` anywhere in the repo) whose
  transitive closures are 78 / 79 / 290 / 291 modules against this layer's own
  36. Taking all four would make `FormalRV.Contract` a 301-module import and put
  a paper-level correctness proof underneath every module that merely wants to
  STATE an obligation. `EGateIR.lean` takes the cheap half (closure 36 → 82);
  the heavy half — `numCCX`, `gidneyTCount`, `WellTypedAt`, and the frame lemma
  `EGate_applyNat_ge_of_boundedBy` — is supplied in
  `Shor/ProgramAdapters/CircEGateRail.lean`, which already sits on that closure.
  The real fix is to move those definitions next to the IR they describe.
* `EGateIR` has **no `SpaceBound` column**: `SpaceBound` needs a width
  *function*, and there is no `EGate.wires` / `EGate.wireBound` / `EGate.width`
  in the repo (grepped by definition line). The slot is declared empty rather
  than filled with an invented width.
* `SpaceBound` has no instance beyond the adder's declared block extent.
