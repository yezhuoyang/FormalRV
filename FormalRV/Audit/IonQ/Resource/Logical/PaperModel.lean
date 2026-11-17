import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import FormalRV.Verifier.ProofGate

/-!
# IonQ 2026: the layer, runtime and footprint accounting of the paper

Exact arithmetic on the totals that Häner, Tripier, Young et al. state (arXiv:2609.05625v1): the
component rows of `tab:component-accounting` (`components`, `layers_per_window`, `layers_total`),
the conversion of layers to time at the mean duration of a `CCZ` injection (`layerSeconds`,
`runtime_total`, `runtime_rows`), the device footprint of `tab:ecc-architecture-components`
(`footprint_total`, `magic_factory_qubits`) and the figures of the introduction that the paper
compares itself with (`naive_toffoli_time`). Every input is a number the paper prints; the theorems
say that its sums, products and rounded entries follow from them, and `subtotal_hours_entry` records
the one printed entry that does not. Nothing here measures a circuit: the layer counts are the
paper's compiled figures, taken as stated. `FormalRV.Targets.IonQ` builds this module.
-/

namespace FormalRV.Audit.IonQ.Resource.Logical

/-! ## Layers (`tab:component-accounting`) -/

/-- One row of `tab:component-accounting`: layers of one instance, as a fraction with denominator
`den`, and instances in a window. -/
structure Component where
  name : String
  layersNum : Nat
  den : Nat
  instances : Nat

/-- Layers of a row in one window, rounded up to a whole layer. -/
def Component.perWindow (c : Component) : Nat :=
  (c.layersNum * c.instances + c.den - 1) / c.den

/-- The ten rows of a window, in the table's order. The logical CliNR row is `7.73` layers at each
of `5,783` turnarounds. -/
def components : List Component :=
  [ ⟨"unary lookup (including penalty)", 261082, 1, 3⟩,
    ⟨"approximate modular subtract", 912, 1, 4⟩,
    ⟨"in-place multiplication", 820994, 1, 2⟩,
    ⟨"approximate modular add", 674, 1, 3⟩,
    ⟨"square-subtract", 123530, 1, 1⟩,
    ⟨"approximate modular negation", 179, 1, 1⟩,
    ⟨"unary phase-fix (worst case)", 48841, 1, 1⟩,
    ⟨"routing between components", 20, 1, 1⟩,
    ⟨"CliNR at turnarounds", 773, 100, 5783⟩,
    ⟨"iQFT (per-window average)", 408, 1, 1⟩ ]

/-- Windowed point additions of one run. -/
def windows : Nat := 28

/-- Layers of the initial lookup of size `2^18` and of the initial inverse QFT. -/
def initialLookupLayers : Nat := 1090541
def initialQftLayers : Nat := 408

/-- Layers of one window: the sum of the table's "Layers/window" column. -/
def layersPerWindow : Nat := (components.map Component.perWindow).sum

/-- Layers of one run, the paper's `D_meas`. -/
def layersTotal : Nat := windows * layersPerWindow + initialLookupLayers + initialQftLayers

/-- The "Layers/window" column, row by row. -/
theorem layers_per_window_rows :
    components.map Component.perWindow
      = [783246, 3648, 1641988, 2022, 123530, 179, 48841, 20, 44703, 408] := by decide

/-- A window has `2,648,585` layers and the 28 windows `74,160,380`. -/
theorem layers_per_window : layersPerWindow = 2648585 ∧ windows * layersPerWindow = 74160380 := by
  decide

/-- One run has `75,251,329` measurement layers. -/
theorem layers_total : layersTotal = 75251329 := by decide

/-- The lookup rows are a base depth plus the mean penalty the caption states. -/
theorem lookup_rows :
    236599 + 24483 = 261082 ∧ 36857 + 11984 = 48841 ∧ 940028 + 150513 = 1090541 := by decide

/-- Bits of the two scalar registers that the run reads: the `2^18` lookup and 28 windows of 16
bits are `466` of the `2 · 257` bits, so `48` bits (three windows) are left to postprocessing. -/
theorem scalar_bits : 18 + 28 * 16 = 466 ∧ 2 * 257 - 466 = 48 ∧ 48 = 3 * 16 := by decide

/-! ## Runtime (`subsec:runtime`) -/

/-- Mean number of Q102 syndrome-extraction cycles of the three parallel Viterbi measurements of a
`CCZ` injection, `τ_CCZ = 5.46218` (Eq. `parallel-ccz-viterbi-duration`). -/
def tauCcz : ℚ := 546218 / 100000

/-- Physical operation cycles of one Q102 syndrome-extraction cycle. -/
def secPocQ102 : ℚ := 27

/-- Seconds of one physical operation cycle, `200 µs`. -/
def pocSeconds : ℚ := 200 / 1000000

/-- Seconds charged to every measurement layer: the mean duration of a `CCZ` injection. -/
def layerSeconds : ℚ := tauCcz * secPocQ102 * pocSeconds

/-- A layer is `147.47886` operation cycles, `29.495772 ms`: the paper's `147.48` and `0.0294958 s`. -/
theorem layer_time :
    tauCcz * secPocQ102 = 14747886 / 100000 ∧ layerSeconds = 29495772 / 1000000000 := by
  unfold layerSeconds tauCcz secPocQ102 pocSeconds; constructor <;> norm_num

/-- The paper's per-layer figure `0.0294958 s` is `layerSeconds` rounded up in its seventh digit. -/
theorem layer_seconds_rounded :
    layerSeconds ≤ 294958 / 10000000 ∧ (294958 : ℚ) / 10000000 - layerSeconds < 1 / 10 ^ 7 := by
  unfold layerSeconds tauCcz secPocQ102 pocSeconds; constructor <;> norm_num

/-- The run takes between `2,219,596` and `2,219,599` seconds at the two per-layer figures, which is
`616.55 h` and `25.69` days. -/
theorem runtime_total :
    (2219596 : ℚ) < layersTotal * layerSeconds ∧
    (layersTotal : ℚ) * (294958 / 10000000) < 2219599 ∧
    (616554 : ℚ) / 1000 < layersTotal * layerSeconds / 3600 ∧
    (layersTotal : ℚ) * (294958 / 10000000) / 3600 < 616556 / 1000 ∧
    (25689 : ℚ) / 1000 < layersTotal * layerSeconds / 86400 ∧
    (layersTotal : ℚ) * (294958 / 10000000) / 86400 < 25690 / 1000 := by
  rw [layers_total]
  unfold layerSeconds tauCcz secPocQ102 pocSeconds
  norm_num

/-- Hours of `l` layers at the paper's `0.0294958 s`. -/
def hours (l : Nat) : ℚ := l * (294958 / 10000000) / 3600

/-- `x` printed to three decimals is `y`. -/
def RoundsTo (x y : ℚ) : Prop := y - 1 / 2000 ≤ x ∧ x < y + 1 / 2000

/-- The "Runtime (h)" entry of each component row, of the initial lookup and inverse QFT, and of
the total is the row's layers at `0.0294958 s`, printed to three decimals. -/
theorem runtime_rows :
    RoundsTo (hours 21930888) (179686 / 1000) ∧ RoundsTo (hours 102144) (837 / 1000) ∧
    RoundsTo (hours 45975664) (376691 / 1000) ∧ RoundsTo (hours 56616) (464 / 1000) ∧
    RoundsTo (hours 3458840) (28339 / 1000) ∧ RoundsTo (hours 5012) (41 / 1000) ∧
    RoundsTo (hours 1367548) (11205 / 1000) ∧ RoundsTo (hours 560) (5 / 1000) ∧
    RoundsTo (hours 1251684) (10255 / 1000) ∧ RoundsTo (hours 11424) (94 / 1000) ∧
    RoundsTo (hours 1090541) (8935 / 1000) ∧ RoundsTo (hours 408) (3 / 1000) ∧
    RoundsTo (hours 75251329) (616555 / 1000) := by
  unfold RoundsTo hours; norm_num

/-- The printed subtotal of the 28 windows, `607.616 h`, is not the three-decimal value of its
`74,160,380` layers, which is `607.617 h`; the ten printed rows also sum to `607.617 h`. The total
`616.555 h` agrees with `607.617`, not with `607.616`. -/
theorem subtotal_hours_entry :
    RoundsTo (hours 74160380) (607617 / 1000) ∧ ¬ RoundsTo (hours 74160380) (607616 / 1000) ∧
    (179686 + 837 + 376691 + 464 + 28339 + 41 + 11205 + 5 + 10255 + 94 : ℚ) / 1000 = 607617 / 1000 ∧
    (607617 + 8935 + 3 : ℚ) / 1000 = 616555 / 1000 := by
  unfold RoundsTo hours; norm_num

/-! ## Footprint (`tab:ecc-architecture-components`, `subsec:footprint`) -/

/-- Physical qubits of a Q102 block: data, syndrome ancillas and a local reservoir of three ions. -/
def q102BlockQubits : Nat := 2 * 102 + 3

/-- Physical qubits of one Eastin factory: a Q66 block, two C6 blocks, their local reservoirs
(three ions and two per C6 block), three cat-state factories of two weight-16 registers and one
verification bank, and a six-qubit Bell source per C6 block. -/
def magicFactoryQubits : Nat := 2 * 66 + 2 * (2 * 6) + (3 + 2 * 2) + 3 * (3 * 16) + 2 * 6

/-- Physical qubits of a cat-state bundle pair: two bundles of a weight-30 register and a weight-30
verification bank. -/
def bundlePairQubits : Nat := 2 * (2 * 30)

/-- Physical qubits of a Bell-state bundle: four Bell pairs. -/
def bellBundleQubits : Nat := 2 * 4

/-- The device: 69 memory blocks, 24 bundle pairs, 12 Bell bundles, four logical CliNR blocks,
four factories and a global reservoir of 34 ions. -/
def footprint : Nat :=
  69 * q102BlockQubits + 24 * bundlePairQubits + 12 * bellBundleQubits + 4 * q102BlockQubits
    + 4 * magicFactoryQubits + 34

/-- The per-component sizes of the table. -/
theorem component_qubits :
    q102BlockQubits = 207 ∧ magicFactoryQubits = 319 ∧ bundlePairQubits = 120 ∧
    bellBundleQubits = 8 := by decide

/-- The allocations of the table and their sum, `19,397` physical qubits; `19,363` before the
global reservoir. -/
theorem footprint_total :
    69 * q102BlockQubits = 14283 ∧ 24 * bundlePairQubits = 2880 ∧ 12 * bellBundleQubits = 96 ∧
    4 * q102BlockQubits = 828 ∧ 4 * magicFactoryQubits = 1276 ∧ footprint = 19397 ∧
    footprint - 34 = 19363 := by decide

/-- Logical qubits the 69 memory blocks hold, against the `1457` of the logical circuit: `61`
logical qubits are spare. -/
theorem memory_capacity : 69 * 22 = 1518 ∧ 1518 - 1457 = 61 := by decide

/-! ## The comparison of the introduction -/

/-- The naive Toffoli of the introduction: seven `T` injections of 40 ms and seven CNOT gates of
90 ms are 910 ms, and 39 million of them are 410.8 days; the 29.5 ms layer is faster by a factor
between 30.8 and 30.9, the paper's "31". -/
theorem naive_toffoli_time :
    7 * 40 + 7 * 90 = 910 ∧
    (4107 : ℚ) / 10 < 39000000 * (910 / 1000) / 86400 ∧
    (39000000 : ℚ) * (910 / 1000) / 86400 < 4108 / 10 ∧
    (308 : ℚ) / 10 < (910 / 1000) / layerSeconds ∧ (910 / 1000 : ℚ) / layerSeconds < 309 / 10 := by
  unfold layerSeconds tauCcz secPocQ102 pocSeconds; norm_num

/-- The memory alternatives of the introduction: 1500 logical qubits at distance 9 in the surface
code (`2 d²` qubits each), and in 250 blocks of the code Q70 of 220 qubits. -/
theorem memory_alternatives : 1500 * (2 * 9 ^ 2) = 243000 ∧ 1500 / 6 = 250 ∧ 250 * 220 = 55000 := by
  decide

/-- The Toffoli count of the logical circuit by the convention of earlier work: 28 point additions
of `1.196 × 10⁶` Toffolis and three lookups of `2^16`, `38,993,024`; and `273` million `T` states at
seven per Toffoli of the rounded `39` million. -/
theorem toffoli_count_convention :
    28 * (1196000 + 3 * 2 ^ 16) = 38993024 ∧ 39000000 * 7 = 273000000 := by decide

#verify_clean layers_per_window_rows
#verify_clean layers_per_window
#verify_clean layers_total
#verify_clean lookup_rows
#verify_clean scalar_bits
#verify_clean layer_time
#verify_clean layer_seconds_rounded
#verify_clean runtime_total
#verify_clean runtime_rows
#verify_clean subtotal_hours_entry
#verify_clean component_qubits
#verify_clean footprint_total
#verify_clean memory_capacity
#verify_clean naive_toffoli_time
#verify_clean memory_alternatives
#verify_clean toffoli_count_convention

end FormalRV.Audit.IonQ.Resource.Logical
