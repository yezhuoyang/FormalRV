# Framework: paper claims, the code record and closed-form estimates

[FormalRV](../../README.md) · [QEC](../QEC/README.md) · [Arithmetic](../Arithmetic/README.md) · [Resource](../Resource/README.md)

Four small modules from the library's first resource layer. `PaperClaims.lean` records the resource numbers
the reviewed papers state, as cited `Nat` constants that proofs compare against. `L4_QECCode.lean` is the
`[[n,k,d]]` code record with its check matrices, on which `QEC/CSSCode.lean` builds. `ResourceEstimate.lean`
and `CostModel.lean` compute a closed-form time and qubit estimate from supplied hardware, workload and
architecture numbers. No paper audit imports this folder: the audits' figures come from the compiler, the
layer runtimes of [Resource](../Resource/README.md) and the [resource VM](../../ftq_vm/README.md). The
namespace `FormalRV.Framework` is also used by [Core](../Core/README.md) for its gate IRs (`Gate`,
`uc_eval`), which live there.

## Example

`ResourceEstimate.lean` composes

```text
time   = n_toff · tau_toff_cycles · cycle_time
qubits = n_logical · phys_per_logical + ancilla_qubits + factory_qubits
```

Only this composition and its monotonicity are proved (`estimate_time`, `time_mono_toff`). Cycles per
Toffoli, physical qubits per logical and the ancilla and factory footprints are assumptions the caller
supplies; the result is a conditional calculation, not a schedule the VM admits. Likewise `f_code` in
`L4_QECCode.lean` returns its physical error rate unchanged: a placeholder, not a logical-noise theorem.

## Layout

| File | Holds |
|---|---|
| `PaperClaims.lean` | Constants named `<bibkey>_<what>_<units>` with citations (`qianxu_bb18_n_qubits`, ...) and a few checks against them (`gidney_n_bit_adder_meets_qianxu_E3`); imported by `Arithmetic/RippleCarryAdder`, `Arithmetic/UnaryLookup` and `QEC/LatticeSurgery/SurfaceShorResourceCount.lean` |
| `L4_QECCode.lean` | `QECCode` (parameters and X and Z check matrices) and the stub `f_code`; imported by `QEC/CSSCode.lean`, `QEC/QECCodeInstances.lean`, `QEC/LatticeSurgery/LDPCSurgery.lean` |
| `ResourceEstimate.lean` | `Hardware`, `Workload`, `Architecture`, `estimate`, the monotonicity lemmas, `Hardware.ofQualtran` and a toy instance (`toyHW`, `toyWork`, `toyArch`) |
| `CostModel.lean` | `CostModel`, a bundle of rules that produces the architecture numbers from a code, the purpose-tagged `AncillaBudget`, `estimateWith`, and the instances `surfaceModel` and `qldpcModel`; imported by `QEC/LatticeSurgery/SurfaceShorResourceCount.lean` |

This `CostModel` prices an architecture. It is unrelated to the `CostModel` of
[`Contract/Obligation.lean`](../Contract/README.md), which prices a circuit term.

## Entry points

- `estimate`, with `estimate_time` and `estimate_qubits`.
- `estimateWith`, with `surface_surgery_zero` and `qldpc_surgery_area_independent` contrasting the two models.
- The constants of `PaperClaims.lean`.

## Check

```sh
lake build FormalRV.Framework.CostModel FormalRV.Framework.PaperClaims
```
