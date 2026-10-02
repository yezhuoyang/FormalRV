# FormalRV/Shor/GidneyInPlace — Gidney–Ekerå 2021 in-place windowed coset multiplier (the "8 hours RSA" arithmetic core)

The verified Shor success proof for Gidney–Ekerå 2021 (arXiv:1905.09749) built on Gidney's
*actual* two-register in-place construction (`1905.07682` `times_equal_exp_mod`): `b += a·k`,
`a −= b·kInv`, logical relabel — with clearing proved through the **approximate encoded-permutation /
oblivious-runway deviation** framework (off-bad correctness + Born-mass bound), never exact
finite-basis clearing. The design rationale, the retired naive `accYSwap` variant, and the
`q(j)`-staircase counterexample that killed it are in [GIDNEY_INPLACE_DESIGN.md](GIDNEY_INPLACE_DESIGN.md).

The umbrella [`../GidneyInPlace.lean`](../GidneyInPlace.lean) is the public interface and full build
gate; read its header first — it maps every component and names the headline.

## Canonical entry points

- **Headline (hybrid):** `E2RunwayShorCapstone.gidney_inplace_coset_shor_succeeds_hybrid`
  — [Capstone/E2RunwayShorCapstone.lean](Capstone/E2RunwayShorCapstone.lean). The concrete physical
  runway/coset machine `physRunwayOracle` succeeds at order-finding at least as well as the plain
  Shor reference oracle, up to the deviation `2·m·√(8·numWin/2^cm)`. Header claims axioms ⊆
  {propext, Classical.choice, Quot.sound}.
- **★ Fully unconditional:** `Capstone.E2RunwayShorFinal.gidney_inplace_coset_shor_succeeds_fully_unconditional`
  — [Capstone/E2RunwayShorFinal.lean](Capstone/E2RunwayShorFinal.lean). Same bound against the
  **explicit** Shor floor `κ/(log₂N)⁴`, with NO abstract-oracle hypothesis and NO `cm ≤ 2w−3`
  constraint — only standard parameters (`w ≥ 2`, budget bounds) plus a modular-inverse witness.
  Both ideal oracles are discharged to verified gates (`runwayGate`, `idealResidueFamily`).

`physRunwayOracle` is the concrete gate lift, `E2PhysicalRealization.physRunwayOracle`
([Capstone/Proof/E2PhysicalRealization.lean](Capstone/Proof/E2PhysicalRealization.lean)); the faithful
in-place gate is `gidneyInPlaceWithSwap`
([InPlace/Proof/Branch/InPlaceComposedGate.lean](InPlace/Proof/Branch/InPlaceComposedGate.lean)) over
`gidneyTwoRegInPlaceCosetMul`
([InPlace/Def/GidneyTwoRegInPlace.lean](InPlace/Def/GidneyTwoRegInPlace.lean)).

**Status doc (defer here, do not restate):** [INPLACE_DISCHARGE_PLAN.md](INPLACE_DISCHARGE_PLAN.md)
owns the per-piece closed/open table (G1–G7, the deviation legs, and the frozen frontier
`inplaceReducedLookupCosetMul_shift`). [COSET_MULTIPLIER_DESIGN.md](COSET_MULTIPLIER_DESIGN.md) covers
the out-of-place coset layer.

## Map (each component is split **Def / Spec / Proof**)

- **Capstone/** — the headline + unconditional theorems and physical-realization glue.
- **InPlace/** — the faithful in-place gate; three-leg proof under `Proof/{Legs,Branch,Mass,Input}`.
- **Ideal/** — ideal runway multiplier, coset-eigenstate intertwining, E₂ actual-side objects.
- **OutOfPlaceCoset/** — the out-of-place coset multiplier (table sum, fold, deviation).
- **ReducedLookup/** — the reduced-lookup coset gate (value / shift / step action).
- **Deviation/** — generic ℓ² (pmDist) telescoping Engine + the E₂ deviation proof.
- **Embedding/** — two-register canonical-residue embedding + marginal isometry.
- **Adder/** — two-register product-add wrapper + modular-arithmetic spec.
- **Gate/**, **QPE/**, **Primitives/** — reversible-gate↔permutation↔Cuccaro bridge; QPE stage
  decomposition; coset-arithmetic primitives / states / approx-op interface.

## Naming

Load-bearing vocabulary (Real / Faithful / Ideal / Weld / Phys, `eh*`) is in the repo-root
[GLOSSARY.md](../../../docs/reference/GLOSSARY.md). Folder conventions: files are organized on a **Def / Spec / Proof**
axis; the `E2*` prefix marks the E₂ runway/coset machine and `physRunwayOracle` its concrete physical
realization.

## Related

- [../CFS/](../CFS) and [../EkeraHastad/](../EkeraHastad) — sibling Ekerå–Håstad / residue-arithmetic layers.
- [../../Audit/GidneyEkera2021/](../../Audit/GidneyEkera2021) — the paper-specific GE2021 resource audit.
