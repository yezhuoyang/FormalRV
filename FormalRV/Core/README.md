# Core: circuit syntax and its matrix and density semantics

[FormalRV](../../README.md) · [QFT](../QFT/README.md) · [QPE](../QPE/README.md) · [Arithmetic](../Arithmetic/README.md) · [Code map](../../docs/codemap/README.md)

Core is the semantic foundation the rest of the library reuses. It holds a Lean port of SQIR's circuit
language (`UCom` for unitary circuits, `Com` with measurement), its unitary semantics `uc_eval` and density
semantics `c_eval`, the reversible gate IR `Gate` in which the arithmetic gadgets are written, and `NExpr`,
the one index-expression language of all four program languages, with its verified normaliser. The
`.prog` circuits lower to `BaseCom` (`Circ.toBaseCom`, [Shor/Program](../Shor/Program/GateLangLower.lean)),
and the specification logics of `.prog` and `.qppm` state their triples against `c_eval`;
[Arithmetic](../Arithmetic/README.md), [QFT](../QFT/README.md), [QPE](../QPE/README.md) and
[Shor](../Shor/README.md) prove their circuits against `uc_eval`. Declarations live in namespace
`FormalRV.Core`, those of `Symbolic/` in `FormalRV.Core.Symbolic`.

## Example

The 15-gate Clifford+T Toffoli `BaseUCom.CCX` flips its target exactly when both controls are set
([PadAction/CCXToffoliComplete.lean](PadAction/CCXToffoliComplete.lean)):

```
theorem f_to_vec_CCX_proved (dim a b c : Nat)
    (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Nat → Bool) :
    uc_eval (BaseUCom.CCX a b c : BaseUCom dim) * f_to_vec dim f
      = f_to_vec dim (update f c (xor (f c) (f a && f b)))
```

On a density matrix a unitary acts as $`\rho\mapsto U\rho U^\dagger`$, and `meas n c₁ c₂` as
$`\rho\mapsto\mathcal{E}_{c_1}(P_1\rho P_1^\dagger)+\mathcal{E}_{c_2}(P_0\rho P_0^\dagger)`$, where $`P_b`$
projects qubit $`n`$ onto $`|b\rangle`$ (`c_eval`, [DensitySem.lean](DensitySem.lean)).

## Layout

| Path | Holds |
|---|---|
| [QuantumGate.lean](QuantumGate.lean) | `BaseUnitary` (`R θ ϕ λ`, `CNOT`), `UCom`, `Com`, `BaseUCom`, `BaseCom`, derived gates (`H`, `T`, `CZ`, `SWAP`, `CCX`, ...) |
| [UnitarySem.lean](UnitarySem.lean), [UnitarySem/](UnitarySem/) | `uc_eval` into `Square dim` matrices: gate matrices, `pad_u`, `pad_ctrl`, circuit equivalences, wire permutations (`permOp`) |
| [PadAction.lean](PadAction.lean), [PadAction/](PadAction/) | action of padded gates on basis states `f_to_vec`, up to the full CCX action |
| [UnitaryOps.lean](UnitaryOps.lean) | `invert`, `niter`, `npar`, and the control compiler `BaseUCom.control` |
| [ControlCompile.lean](ControlCompile.lean) | wire footprint `UCom.support` and the program-level `Com.control?` |
| [UComUnitary.lean](UComUnitary.lean) | `uc_eval_unitary_of_wellTyped`: every well-typed circuit evaluates to a unitary |
| [GateDecompositions.lean](GateDecompositions.lean) | `CCX_eq_toffoliMatrix` and gate-power identities |
| [DensitySem.lean](DensitySem.lean), [NDSem.lean](NDSem.lean) | density semantics `c_eval` with equivalence `c_equiv`; non-deterministic semantics `nd_eval` |
| [QuantumLib.lean](QuantumLib.lean) | state vectors: `funbool_to_nat`, `f_to_vec`, `kron_vec`, `probability_of_outcome` |
| [Gate.lean](Gate.lean), [GateToUComDef.lean](GateToUComDef.lean) | reversible IR `Gate` (`I`, `X`, `CX`, `CCX`, `seq`) with `tcount`, `gcount`, `depth`; its translation `Gate.toUCom` |
| [CliffordTRotations.lean](CliffordTRotations.lean), [ApproxQFT.lean](ApproxQFT.lean) | `IsCliffordT`, exact Clifford+T rotations, error budget of the banded QFT (`aqft_ladder_error_budget`) |
| [Boolean.lean](Boolean.lean), [FoldMax.lean](FoldMax.lean) | `majority` with `majority_eq_cuccaro_form`; bounds on `foldl max` |
| [Symbolic/](Symbolic/) | `NExpr` and its evaluator, the `Poly` normal form (`norm`, `norm_eval`, `canon_eval`, `le_of_norm_le`), the tactics `nexpr_eq`, `nexpr_le`, `nexpr_prep`, the `nexpr_eval` simp set, and regression pins (`Pins.lean`, `TacticPins.lean`) |

`Symbolic/Poly.lean` is also the core of the `nexpr_canon` executable
([Tools/NExprCanon.lean](../Tools/NExprCanon.lean)) that the OCaml compiler calls as its expression
normaliser, so the compiler and Lean share one verified normal form.

## Entry points

- `uc_eval` ([UnitarySem/UnitarySemantics.lean](UnitarySem/UnitarySemantics.lean)) and `c_eval` ([DensitySem.lean](DensitySem.lean)): the two semantics every circuit proof is stated in.
- `Gate`, `Gate.toUCom` ([Gate.lean](Gate.lean), [GateToUComDef.lean](GateToUComDef.lean)): the arithmetic IR and its bridge to `BaseUCom`.
- `f_to_vec_CCX_proved` ([PadAction/CCXToffoliComplete.lean](PadAction/CCXToffoliComplete.lean)), `CCX_eq_toffoliMatrix` ([GateDecompositions.lean](GateDecompositions.lean)).
- `uc_eval_unitary_of_wellTyped` ([UComUnitary.lean](UComUnitary.lean)).
- `NExpr`, `norm_eval`, `eq_of_norm_eq` ([Symbolic/NExpr.lean](Symbolic/NExpr.lean), [Symbolic/Poly.lean](Symbolic/Poly.lean)).

## Check

```
lake build FormalRV.Core.DensitySem FormalRV.Core.UComUnitary FormalRV.Core.Symbolic.Pins
lake build nexpr_canon
python3 scripts/codemap/codemap.py area FormalRV/Core
```
