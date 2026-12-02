# Arithmetic: verified adders, lookups and modular arithmetic

[FormalRV](../../README.md) · [Core](../Core/README.md) · [Shor](../Shor/README.md) · [QParam grammar](../QParamSpec/QParam/GRAMMAR.md) · [Program stage folders](../../docs/design/PROGRAM_STAGE_FOLDERS.md)

This folder holds the arithmetic gadgets the paper programs are built from: adders, modular adders,
multipliers, exponentiation, lookups and windowed arithmetic. A gadget is written as a Lean `Gate` term
([Core/Gate.lean](../Core/Gate.lean)) with a correctness theorem on basis states and a resource count,
and as program text in a `.prog` stage folder (`Cuccaro/cuccaro.prog/`, ...) holding one `<gadget>.prog`
and `<gadget>.spec.prog` per gadget in the QParam syntax; the subfolders marked "stage only" below have
no Lean files. The proofs in [Corpus/](Corpus/) bind the parsed specifications to Lean and prove their
resource columns and the value rows of the main gadgets, quoting the `Gate` theorems instead of
re-deriving the arithmetic. Paper programs `use` these stages (`Gidney2025.prog` the phase-gradient
readout, `IonQ.prog` the measured adder, `Pinnacle.prog` the power-product lookup), and
[Shor](../Shor/README.md) instantiates its order-finding theorem with the verified multipliers.

## Example

The Cuccaro majority gadget and its specification, from [Cuccaro/cuccaro.prog/](Cuccaro/cuccaro.prog/sources):

```
gadget ccMAJ[q: a + b + cw + 1](a, b, cw):
  CX(cw, b)
  CX(cw, a)
  CCX(a, b, cw)
```

```
spec ccMAJ:
  ∀ u < 2 . ∀ v < 2 . ∀ w < 2 .
    requires   a ≠ b  ∧  a ≠ cw  ∧  b ≠ cw
               ∧  a < dim  ∧  b < dim  ∧  cw < dim
    assumes    {{ |u⟩_q[a] ⊗ |v⟩_q[b] ⊗ |w⟩_q[cw] }}
    ensures    {{ |u ⊕ w⟩_q[a] ⊗ |v ⊕ w⟩_q[b] ⊗ |maj3(u, v, w)⟩_q[cw] }}
    outcomes   none
    resource   { toffoli: 1, t: 7, clifford: 2, rot: 0, meas: 0,
                 depth: 3, toffdepth: 1, width: 1, ops: 3 }
```

The same gate is `cuccaro_MAJ` in [Cuccaro/CuccaroAdderDef.lean](Cuccaro/CuccaroAdderDef.lean);
`majority_eq_cuccaro_form` ([Core/Boolean.lean](../Core/Boolean.lean)) is the identity
$`\mathrm{maj}(u,v,w) = w \oplus ((u \oplus w) \wedge (v \oplus w))`$ behind the `ensures`. The resource row
is checked against the parse by `ccMAJ_specCostOK` ([Corpus/CorpusArithResource.lean](Corpus/CorpusArithResource.lean)),
and the adder row built from this gadget by `ccAdder_meets_its_spec`
([Corpus/CorpusArithCuccaro.lean](Corpus/CorpusArithCuccaro.lean)), which quotes `cuccaro_adder_correct_full`.

## Layout

| Path | Holds | Stage |
|---|---|---|
| [Adder.lean](Adder.lean), [Adder/](Adder/README.md) | the layout-parametric `Adder` interface; `cuccaroAdder`, `gidneyAdder`, contiguous and relocated transports, `TwoBaseBoundedAdder` | `transport.prog` |
| [Cuccaro/](Cuccaro/README.md) | Cuccaro MAJ/UMA adder (`cuccaro_adder_correct_full`), add and subtract a constant, compare, conditional add, the SQIR dirty-flag modular add | `cuccaro.prog` |
| [RippleCarryAdder.lean](RippleCarryAdder.lean), [RippleCarryAdder/](RippleCarryAdder/README.md) | Gidney's temporary-AND ripple-carry adder `gidney_adder` (`gidney_adder_correct`) and its cost | `gidney.prog` |
| [MeasuredAdder.lean](MeasuredAdder.lean), [MeasuredAdder/](MeasuredAdder/README.md) | the Gidney adder with measurement-based AND uncompute, $`n`$ Toffoli per add (`gidneyAdderMeasured_correct`) | `measured_adder.prog` |
| [ObliviousRunwayAdder/](ObliviousRunwayAdder/README.md) | runway addition over Cuccaro segments (stage only) | `runway.prog` |
| [ModularAdder.lean](ModularAdder.lean), [ModularAdder/](ModularAdder/README.md) | $`(x + c) \bmod N`$ on the Cuccaro and on the Gidney adder (`modAddConst_correct`), and the subtract-fixup variant | `gidney_modadd.prog` |
| [ControlledModAdd/](ControlledModAdd/README.md), [ModAddReg/](ModAddReg/) | controlled addition of a constant modulo $`N`$, each one gadget wrapping `maCtrlModAddConst` of `gidney_modadd.prog` (stages only) | `ctrlmodadd.prog`, `modaddreg.prog` |
| [ModMult.lean](ModMult.lean), [ModMult/](ModMult/README.md) | the SQIR-faithful in-place multiplier `modmult_MCP_gate` (`modmult_correct`), its internals and Shor oracle | `modmult.prog` |
| [ModExp.lean](ModExp.lean), [ModExp/](ModExp/README.md) | the squared-power multiplier family and `Shor_correct_with_verified_modexp` | `modexp.prog` |
| [UnaryLookup/](UnaryLookup/README.md) | unary-iteration table lookup | `unarylookup.prog` |
| [BabbushQROM/](BabbushQROM/) | Babbush's QROM read and lookup-add as `Gate` data, correctness and cost | `babbushqrom.prog` |
| [PowerProductLookup/](PowerProductLookup/README.md) | the compact measured power-product lookup (`RecordRank`, `Fanout`), used by the Pinnacle audit | `powerproduct.prog` |
| [Windowed/](Windowed/README.md) | windowed multiplication by lookup-add (`windowedMulCircuit_correct_gidney`), Gray-code and mod-$`N`$ in-place variants, Gidney–Ekerå's cost formulas (`toffoliCountAt`) | `windowed.prog` |
| [Phaseup/](Phaseup/README.md), [MeasuredSqrtUnlookup/](MeasuredSqrtUnlookup/) | table-indexed phase lookup and measured unlookup (stages only) | `phaseup.prog`, `measuredsqrt.prog` |
| [PhaseGradient/](PhaseGradient/) | the phase-gradient state and the semiclassical Fourier readout window, a library that `Gidney2025.prog` `use`s (stage only) | `phase_gradient.prog` |
| [Corpus/](Corpus/) | the Lean bindings of the stages and the proofs of their rows; `measured_adder.prog` and `phase_gradient.prog` are read through the programs that `use` them | |
| [Correctness.lean](Correctness.lean), [GateShift.lean](GateShift.lean), [GateToUCom.lean](GateToUCom.lean), [MCPBridge.lean](MCPBridge.lean), [BitReverseVal.lean](BitReverseVal.lean) | shared bridges: `Gate.applyNat` and the per-gate basis actions; the relabelling `shiftGate`; the optimiser's passes preserving `uc_eval` of `Gate.toUCom`; the promotion to `MultiplyCircuitProperty`; the bit-order convention | |

## Entry points

- `cuccaro_adder_correct_full` ([Cuccaro/CuccaroAdderCorrectness.lean](Cuccaro/CuccaroAdderCorrectness.lean)), `gidney_adder_correct` ([RippleCarryAdder/RippleCarryAdderCorrectness.lean](RippleCarryAdder/RippleCarryAdderCorrectness.lean)), `gidneyAdderMeasured_correct` ([MeasuredAdder/MeasuredAdderCorrectness.lean](MeasuredAdder/MeasuredAdderCorrectness.lean)).
- `modAddConst_correct` ([ModularAdder/Gidney/Correctness.lean](ModularAdder/Gidney/Correctness.lean)), `modmult_correct` ([ModMult/ModMultCorrectness.lean](ModMult/ModMultCorrectness.lean)), `Shor_correct_with_verified_modexp` ([ModExp/ModExpCorrectness.lean](ModExp/ModExpCorrectness.lean)).
- `toUCom_satisfies_MultiplyCircuitProperty_of_applyNat` ([MCPBridge.lean](MCPBridge.lean)): a `Gate` multiplier's basis-state facts give the oracle property Shor's theorem needs.
- `toffoliCountAt` ([Windowed/WindowedCostModel.lean](Windowed/WindowedCostModel.lean)).

## Check

```
lake build FormalRV.Arithmetic.ModExp FormalRV.Arithmetic.Windowed.WindowedCircuitCorrect
lake build FormalRV.Arithmetic.Corpus.CorpusArithCuccaro FormalRV.Arithmetic.Corpus.CorpusArithResource
python3 scripts/build/build_hoare.py --target FormalRV.Arithmetic.Corpus.CorpusArithCuccaro
```

Lake does not track the `.prog` files a Corpus module reads, so after editing a stage use the last
command (with that Corpus module as target) to re-read it; a plain `lake build` keeps the old parse.
