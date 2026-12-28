import FormalRV.Examples.Grover.Depth.SerialRungs
import FormalRV.Examples.Grover.Depth.SupportsLedgers
import FormalRV.Examples.Grover.Depth.DepthAssembly

/-!
# Grover Toffoli depth and layer width: `grover_R_depth`

This module proves `grover_R_depth_holds : grover_R_depth`: for every `n ≥ 2` and every `k`, `s`,
`anc`, `rec`, the elaborated Grover program has `toffoliDepth = 4 * k * (n - 2)` and
`maxLayerWidth ≤ 1`. It discharges the hypothesis of `groverRdepthFixed_of_ripple` (`grover_hrip`,
giving `groverRdepthFixed_holds`) along the cost ledger's block decomposition: rungs in
`FormalRV.Shor.Program.Layering.Serial` describe `opSupports` and `Ripple` under loops, reversal
(`opSupports_reverse`, `Ripple_reverse`) and repetition, and supports ledgers cover `andChain`,
`mcz`, the Clifford bands, `groverOracle`, `groverDiffusion` and the `k`-loop, whose Toffoli
supports form a palindrome in which consecutive entries share a wire. The Toffoli-free `n = 2` and
`k = 0` slices go through `grover_ripple_at_n_two` and `grover_ripple_at_k_zero`, and
`grover_R_depth_on_the_accepted_walk` adds that the supports walk succeeds and that
`Layering.circDepth?` accepts the program.

`groverRdepth` assumes only `2 ≤ n`, so the result also covers the degenerate layouts `groverW`
excludes, such as `anc = rec = 0`. The target is not restated: the module proves the one hypothesis
`hrip` and passes it to the shipped bridge. The rungs extend the serialisation layer of
`FormalRV/QParam/DepthOne.lean` without a new scheduler, depth function or supports walk. The one
new general rule, `opSupports_reverse`, uses the same `cRev` guard as `cost_reverse` and holds only
at `ctrls = []`: a leaf under controls emits one supports entry per emitted block, so the form for
all `ctrls` is false, and since `cRev` refuses `.ctrl`, `ctrls` never grows.

## Scope

- `grover_hrip` alone is also satisfied by a refused walk, because `supportsOf` ends in `.getD []`
  and `Ripple` holds of `[]`. The composite is not vacuous, since `grover_R_depth_sups` and
  `grover_supports_value` show that the walk succeeds, but `grover_hrip` must not be quoted alone as
  evidence that the schedule was analysed.
- At `n = 2` the compile-time `ite` of `mcz` erases the chain, and at `k = 0` the loop has no trips;
  no Toffoli survives and `Ripple` constrains no schedule. Everything `hrip` asserts lives at
  `n ≥ 3` and `k ≥ 1`, and `grover_anc_lt_bound` is false at `k = 0`, so its `1 ≤ k` is needed.
- `toffoliDepth` and `maxLayerWidth` read only the `true`-tagged (Toffoli) support entries. The
  readout cell `Circ.mzInto i r`, that is `measure i r ⨾ cif r (X i)`, adds two `false`-tagged
  entries (`mzInto_cell_supports`) that propagate ready-times but occupy no layer; unlike DJ's
  all-gate `circDepth`, these numbers ignore Cliffords (§24.10).
- The record wire of readout bit `i` is `(rec + n) + i`: a program's `c[k]` is physical wire
  `<program qubits> + k`, and Grover's program width is `rec + n`. `groverProg_kLoop_eq` (§21.1)
  pins this against the parsed program by `rfl`.

## Layout

`SerialRungs` (§H to §M4) adds the `Layering.Serial` rungs; `SupportsLedgers` (§13.2′, §23, §13S.4,
§22, §21.1) gives the supports ledgers of the blocks in `FormalRV.Examples.Grover.Spec`;
`DepthAssembly` (§24.1 to §24.10) assembles them into `grover_R_depth_holds` and holds the
`#verify_clean` gate.
-/
