# Qualtran: Lean records of Qualtran parameter types

[FormalRV](../../README.md) · [Framework](../Framework/README.md)

This folder holds one module, [Bridge.lean](Bridge.lean), that mirrors two Qualtran Python types as Lean
structures so that a cost model can name Qualtran's parameters without going through Python. It is a
transcription of data, not a verification of Qualtran and not a hardware model: a proof that a record holds
a value checks the transcription, not whether the value describes a device. Its only consumer is
[Framework/ResourceEstimate.lean](../Framework/ResourceEstimate.lean) (`Hardware.ofQualtran`), the early
cost-model chain under `FormalRV/Framework`, which predates the `.qec` and `.sysprog` resource pipeline.

## Example

`cycle_time_us_tenths` counts tenths of a microsecond, so the Beverland superconducting model's
`cycle_time_us_tenths = 4` is 0.4 µs: four gate times of 50 ns and two measurements of 100 ns.

```
def beverland_superconducting_realistic : QualtranPhysicalParameters :=
  { physical_error_thousandths := 1
    cycle_time_us_tenths := 4 }
```

## Entry points

All in namespace `FormalRV.Qualtran`, file [Bridge.lean](Bridge.lean):

| Declaration | Holds |
|---|---|
| `QualtranPhysicalParameters` | Qualtran's surface-code `PhysicalParameters`: physical error rate in thousandths, cycle time in tenths of a µs |
| `default_params`, `beverland_superconducting_realistic`, `gidney_fowler_realistic` | the three named parameter sets (error rate 10⁻³; cycle 1.0, 0.4 and 1.0 µs) |
| `QualtranBloqSignature` | a bloq name with the T-count Qualtran attributes to it |

## Check

```
lake build FormalRV.Qualtran.Bridge
```
