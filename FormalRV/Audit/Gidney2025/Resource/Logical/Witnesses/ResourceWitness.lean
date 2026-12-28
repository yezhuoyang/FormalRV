import FormalRV.Audit.Gidney2025.Resource.Logical.Summary.ResourceProof

/-!
# Gidney 2025 numeric controls for `gOnePrime`

This module holds the numeric anti-vacuity controls of the `gOnePrime` column (§31):
`gOnePrime_witness_cost` (the price of the witness point),
`gOnePrime_declared_band_is_meas_minus_persistent_fixups` and `gOnePrime_column_reads_Tanf_not_Tbar`
(which table the column depends on). They are kept apart from the resource modules because
evaluating them there exceeds the per-process memory cap (`moreLeanArgs = ["-M", "8000"]` in
`lakefile.toml`); `gApproxModexp`'s controls are in `ResourceWitnessApprox` and
`ResourceWitnessApproxSum`. No column depends on this module: every `*_column_is_satisfiable` and
`*_R_count_parsed_holds` lives in the resource modules.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

set_option maxHeartbeats 8000000 in
/-- The five keys of the ledger at §31's witness point, evaluated by `decide`. The `t` key is
`64211 = 7 · 9173`, a numerical instance of the identity `onePrimeCost_t_eq`. -/
theorem gOnePrime_witness_cost :
    (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).toff = 9173
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).t = 64211
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).meas = 13670
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).rot = 0
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 133578 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [onePrimeCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq]
      decide

set_option maxHeartbeats 8000000 in
/-- `gOnePrime`'s declared record band is its `meas:` key minus the persistent fixup slots.

The width of the band in `gadget gOnePrime[…, c: cb + <six bands>]` is an expression in
`W1 w1 D cl w3 W3a W3b ell w4 W4 f`, which `ProbeG25OnePrimeAdmissible.py` evaluates at the witness
to 13622. The ledger's `.meas` key is 13670. The difference is `48 = (W3a − 2)·W3b`, the number of
`gLoop3`'s persistent fixup slots, which the artifact puts in the separate `recBase` band. In this
theorem `13622` is a literal. `specCostOK` reads `b.resource` and does not see the `c:` line. -/
theorem gOnePrime_declared_band_is_meas_minus_persistent_fixups :
    (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).meas
      = 13622 + (8 - 2) * 8 := by
  simp only [onePrimeCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq]
  decide

set_option maxHeartbeats 8000000 in
/-- The column depends on `Tanf` and not on `Tbar`.

Zeroing `Tanf` drops `clifford` by **6956** (the `cxTable` terms of the `lookupPP` cascades).
Zeroing `Tbar` changes nothing: every phaseup is one record-parity grid, `czParity(n)` cells
whatever the table; the grids price `9288` here. -/
theorem gOnePrime_column_reads_Tanf_not_Tbar :
    (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 133578
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 126622
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 133578
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun _ => 0) (fun _ => 0)).cliff = 126622 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [onePrimeCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq]
      decide

end FormalRV.Audit.Gidney2025.ResourceProof
