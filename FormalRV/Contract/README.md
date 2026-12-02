# Contract: proof obligations of gadgets and compilers

[FormalRV](../../README.md) · [Verifier](../Verifier/README.md) · [Architecture and layering rules](../../docs/reference/ARCHITECTURE.md)

A contract states, as data, what an implementation must establish: functional correctness at a call site, the
workspace obligations (ancilla returned to zero, borrowed wires restored, measured wires safe to discard),
layout, space, cost, refinement and compiler soundness. A caller uses a proved contract instead of repeating
the callee's proof. `Obligation.lean` and `Transfer.lean` name no IR and are generic in the circuit, state,
configuration and cost types; [`Instances/`](Instances) instantiates them for the reversible `Gate` IR and for
`Circ`, the circuit language of `FormalRV.QParam.GateLang`. The consumers are `Shor/ProgramAdapters`,
`Descent`, `Compile/Source`, `QParamSpecPPM/Source` and Gidney2025's semantic proofs.

## Example

Functional correctness, from `Obligation.lean`: at every configuration the precondition admits, the exit
state decodes to the specified value.

```lean
def FunctionalCorrect (φ : Interp Cfg C S) (Pre : Cfg → Prop)
    (decode : Cfg → S → V) (eval : Cfg → V) (impl : Cfg → C) : Prop :=
  ∀ c, Pre c → decode c (φ.out impl c) = eval c
```

A cost bound (`CostBound`) is a separate obligation on the emitted term. Neither implies the other, and cost
does not descend along a refinement (`cost_does_not_descend_along_refines`).

## Layout

| Path | Holds |
|---|---|
| `Obligation.lean` | The vocabulary, with no theorem: `Interp`, `FunctionalCorrect`, `WorkspaceRoles`, `ReturnsZero`, `RestoresBorrowed`, `ResetSafe`, `LayoutSafe`, `SpaceBound`, `CostModel`, `CostBound`, `ExactCost`, `SameAction`, `Refines`, `CertifiedGadget`; compiler certificates `CompilesTo`, `CompilerRules`, `Anchored`, `ApproxCompiles` |
| `Transfer.lean` | The laws: precondition weakening, transport along `SameAction`, sequential composition (`functionalCorrect_seq`), the cost algebra (`CostBound.seq`), `CompilerRules.sound`, `CompilesTo.comp` |
| `Instances/GateIR.lean` | The `Gate` instance: `interp` over `Gate.applyNat`, T-count, gate-count and depth cost models, each additive |
| `Instances/CircSyntax.lean` | The syntactic half of the `Circ` instance: well-formedness, the layout predicates `confinedTo` and `WritesAbove`, the vector cost model `costModel` and `no_costBound_of_undefined` |
| `Instances/CircIR.lean` | The semantic half: `interp` and `denoteInterp`, loop invariants, frame theorems, and `functionalCorrect_transport` between a `Circ` program and a `Gate` circuit that acts the same |

`CircSyntax.lean` and `CircIR.lean` share the namespace `FormalRV.Contract.CircIR`, so importing `CircIR`
gives the whole instance; a layout or cost certificate imports only `CircSyntax`.

## The layering

The layered tree is `FormalRV/Contract/**` and `FormalRV/Shor/ProgramAdapters/**`. Each module has a tier,
named for what it must know:

| Tier | Knows | Modules |
|---|---|---|
| `OBLIGATION` | nothing | `Contract.Obligation`, any `*.Spec` |
| `TRANSFER` | the obligations | `Contract.Transfer` |
| `SYNTAX` | one IR's syntax | `Contract.Instances.CircSyntax`, `*.Layout`, `*.Cost` |
| `SEMANTICS` | one IR's action | `Contract.Instances.GateIR`, `Contract.Instances.CircIR` |
| `TRANSLATION` | two IRs | cross-IR bridges (`*.CircGateBridge`, `*.Equiv`, ...) |
| `CERTIFICATE` | one gadget | one gadget discharging one obligation (the default) |
| `COMPOSITION` | the paper | witnesses and capstones (`*.Witness`) |

Rule R10: no import goes up a tier. Rule R11, on direct imports: an `OBLIGATION` module imports nothing from
`FormalRV`, a `TRANSFER` module only the obligations, a `SYNTAX` module only IR syntax and the proof gate. A
certificate's tier is set by the obligation it discharges, not by the gadget it is about, so a layout proof
needs no semantics. `scripts/checks/check_layering.py` assigns the tiers by module-name pattern and checks
both rules in CI; its known exceptions are listed in the script with their repair.

## Check

```sh
lake build FormalRV.Contract.Instances.CircIR
python3 scripts/checks/check_layering.py
```
