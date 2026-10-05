# `Arithmetic/ControlledModAdd/` — the micro-contract pilot (Phase 1B)

The subject of `docs/history/refactoring/REFACTOR_PLAN_SPEC_DRIVEN.md` §B2 / §B2.4: **can one gadget's
obligations be split into separately-provable certificates, so different agents
discharge different obligations independently?**

The gadget is the SQIR/Cuccaro controlled modular adder — the one that actually
reaches `VerifiedShor.correct`, and that today carries the bundled 6-conjunct
`ControlledModAddImpl.clean` obligation
(`FormalRV/Shor/VerifiedShor/MultiplierStepLayerIntro.lean:115`).

**Nothing here is a new circuit fact.** Every semantic conjunct is cited from an
existing theorem; only the *typing* conjunct is re-derived, and only from the
same leaf lemmas the original proof used (see `Cuccaro/WellTyped.lean` for why
that re-derivation is required rather than optional).

---

## 1. Module map

| Module | Role | Imports (project-side) |
|---|---|---|
| `Spec.lean` | THE mathematical meaning. Pure `Nat`/`Bool`; no circuit, no gate, no layout. | Mathlib `Finset` only |
| `Contracts.lean` | The separate `Prop`-valued certificates. | `Spec`, `Arithmetic.Correctness` (the gate IR + `applyNat`/`WellTyped`) |
| `Cuccaro/Def.lean` | The instance data: layout, impl, workspace roles. **No proofs.** | `Contracts`, `CuccaroModularAddDefinitions` |
| `Cuccaro/WellTyped.lean` | The **typing leaf** — `Gate.WellTyped` with no correctness dependency. | `CuccaroModularAddDefinitions` only |
| `Cuccaro/Bundle.lean` | The single translation point from the legacy 6-conjunct bundle. | `Def`, `ModularAdder.Cuccaro.Correctness` |
| `Cuccaro/Layout.lean` | **Certificate: `LayoutSafe`** | `Def`, `WellTyped` |
| `Cuccaro/Cost.lean` | **Certificates: `ExactCost` / `CostBound` / `QubitBound`** | `Def`, `CuccaroVariantsResource` |
| `Cuccaro/Functional.lean` | **Certificate: `FunctionalCorrect`** | `Bundle` |
| `Cuccaro/Ancilla.lean` | **Certificates: `ReturnsZero` / `RestoresBorrowed` / `ResetSafe`** | `Bundle` |
| `Cuccaro/Certified.lean` | Integration: collects the above; abstract consumer demos. | all four certificate modules |
| `Compatibility/ControlledModAddImpl.lean` | Rebuilds the LEGACY object from the certificates. | `Certified`, `MultiplierStepLayerIntro` |

Certificate modules never import each other. `Cost.lean` and `Functional.lean`
share only `Contracts.lean` and `Cuccaro/Def.lean`.

---

## 2. How the legacy 6-conjunct bundle decomposes

`ControlledModAddImpl.clean` is one `∀`-statement with ten hypotheses and six
conjuncts. The pilot splits it by **role**, not by conjunct index:

| legacy conjunct | certificate | proved in |
|---|---|---|
| 1 `Gate.WellTyped (3·bits+11)` | `LayoutSafe` | `Cuccaro/Layout.lean` |
| 2 target decodes to `(x+c)%N` / `x` | `FunctionalCorrect` | `Cuccaro/Functional.lean` |
| 3 read register reads `0` | `ReturnsZero` (register role) | `Cuccaro/Ancilla.lean` |
| 4 top carry `= false` | `ReturnsZero` (wire role) | `Cuccaro/Ancilla.lean` |
| 5 flag `= false` | `ReturnsZero` (wire role) | `Cuccaro/Ancilla.lean` |
| 6 control bit preserved | **`RestoresBorrowed`** | `Cuccaro/Ancilla.lean` |

Conjunct 6 is the interesting one. It sat inside a bundle named `clean`, but it
is *not* a cleanliness fact: the control wire is caller-owned, may legitimately
be `true`, and is **restored**, not zeroed. Under B2.1 it is a
`RestoresBorrowed` obligation. A single universal `AncillaClean` predicate
would have been either too weak (allowing `= false`) or too strong (demanding
`= false` of a wire that must not be zeroed).

`ResetSafe` is **vacuously true** here (`resetWires = ∅`) because this gadget is
fully reversible. That is an honest vacuity, not a hidden gap: the role slot is
kept so the measured twin can populate it with no contract change.

---

## 3. Acceptance evidence

* `VerifiedShor.correct` axiom report **unchanged**
  (`[propext, Classical.choice, Quot.sound]` before and after — the pilot adds
  only new leaf modules, so the headline proof term is untouched).
* `legacyImplFromCertificates = VerifiedShor.ControlledModAdd.sqirCuccaroImpl`
  holds **by `rfl`** — the reconstruction is the legacy object, not a look-alike.
* Every certificate is `#verify_clean` (axioms ⊆ `{propext, Classical.choice,
  Quot.sound}`); no `sorry`, no new axiom, no `native_decide`, no global `simp`
  attribute.
* Each module builds independently by explicit target.

### The `Cost.lean` / correctness separation, precisely

`FormalRV/Arithmetic/ModularAdder/Cuccaro/Resource.lean` obtains its qubit
budget as `(sqir_style_controlledModAddConst_gate_clean …).1` — projecting the
first conjunct out of the **semantic** bundle. Its import closure therefore
contains **11** controlled-mod-add correctness modules.

`Cuccaro/Cost.lean`'s import closure contains **0** of them, and does not
contain `Cuccaro/Functional.lean`, `Cuccaro/Ancilla.lean`, `Cuccaro/Bundle.lean`,
`FormalRV.Resource.*` or `FormalRV.System.*`. Conversely `Cuccaro/Functional.lean`
and `Cuccaro/Ancilla.lean` contain no resource module.

**Honest ceiling** (see §4, finding F1): "imports no correctness module" holds
for the *gadget's own* correctness stack, not repo-wide-transitively.

---

## 4. Findings

**F1 — one import edge poisons every Cuccaro-derived closure.**
`FormalRV/Arithmetic/Cuccaro/CuccaroSQIRStyle.lean:43` imports the whole
`FormalRV.Shor.MainAlgorithm` for a single lemma relating `sqir_modmult_rev_anc`
to `FormalRV.SQIRPort.modmult_rev_anc`. Consequence: **every** module below it —
including `Cuccaro/Cost.lean` and `Cuccaro/WellTyped.lean` — transitively imports
the entire Shor success-probability development (38 `FormalRV.Shor.*` modules,
including `QPEMMICorrectFromOrbit`). Narrowing that one import would drop
`Cost.lean`'s closure from **120 → 82** modules and to **0** Shor modules. This
is a pre-existing repo defect (also a warn-only R5 violation), not one the pilot
introduces, but it is the reason the "Cost imports no correctness" criterion
cannot be stated repo-wide-transitively today.

**F2 — the typing certificate needs six fewer hypotheses than the bundle.**
`Gate.WellTyped` of the controlled modular adder does not need `1 ≤ bits`,
`0 < N`, `N ≤ 2^bits`, `2N ≤ 2^bits`, `c < N`, or `x < N`. Those six side
conditions were carried purely because typing and semantics were bundled.
`Cuccaro/Layout.lean` states `LayoutSafe s cuccaroImpl` for **every** spec,
valid or not.

**F3 — `Refines` is declared but only reflexively witnessed.** See §5.

**F4 — the compatibility file imports upward (`Arithmetic → Shor`).** The legacy
object lives in `Shor/VerifiedShor/`, so a compatibility file under
`Arithmetic/` necessarily crosses the layer boundary. `scripts/checks/check_layering.py`
reports it as a new warn-only R5 entry. The fix, if wanted, is to re-home
`Compatibility/` under `Shor/VerifiedShor/`; the certificate layer itself does
not cross.

---

## 5. What is NOT discharged

* **`Refines` — no non-trivial witness.** Only `Refines.refl` is instantiated.
  The transfer theorems (`Refines.functionalCorrect`, `.returnsZero`,
  `.restoresBorrowed`, `.resetSafe`, `.qubitBound`) are proved and are the real
  content, but the repo contains no second, strictly-lower-level implementation
  of *this* gadget at *this* layout to refine into. Producing one is new work,
  not re-homing, and was out of scope.
* **A second backend.** `FormalRV.BQAlgo.controlledModAddConstGate` (the Gidney
  modular adder, `ModularAdder/Gidney/`) is fully proven and is the natural
  second witness, but it does **not** fit `Spec`/`Impl` unchanged:
  (i) its gate takes an extra `flagIdx` parameter; (ii) it requires `0 < c`
  (there is no `c = 0 ↦ Gate.I` dispatch), which `Spec.Valid` does not demand;
  (iii) its layout (`adder_input_F`, `gidney_target_val`, `read_idx`/`carry_idx`,
  width `adder_n_qubits (bits+1) + 1`) uses per-index register roles that the
  current `Layout.readDecode` single-decoder field cannot express directly.
  Reporting this as a gap is the point: the spec is *nearly* backend-neutral and
  the three concrete obstructions above are the exact list to fix before
  claiming it is.
* **The gadget → QPE-instance cleanliness lift.** §B2.4 warns that per-gadget
  `AncillaClean` produces a certificate the whole-circuit headline lift cannot
  consume directly. That remains true: `cuccaroRoles` are gadget-local wire
  positions, and no lemma here lifts them to the QPE-instance workspace. The
  pilot **defers** that consumer explicitly rather than claiming the split "just
  plugs in". The existing headline is unaffected because it still runs through
  the legacy bundle.
* **Basis-state → arbitrary-superposition lift.** All certificates are stated at
  the `Gate.applyNat` (Boolean basis-state) level, exactly like the legacy
  bundle. B2.1's point that a complete cleanliness theorem needs the unitary lift
  stands; the lift is not added here (it would be new mathematics, and the
  repo's existing `uc_eval_toUCom_acts_on_basis` bridge is the intended route).
