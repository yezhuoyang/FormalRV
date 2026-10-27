import FormalRV.Audit.Gidney2025.Resource.Logical.Summary.ResourceProof

/-!
# Gidney 2025 numeric controls for `gOnePrime`

This module holds the numeric anti-vacuity controls of the `gOnePrime` column (§31):
`gOnePrime_witness_cost` (what the witness actually prices),
`gOnePrime_declared_band_is_meas_minus_persistent_fixups` and `gOnePrime_column_reads_Tanf_not_Tbar` (which
table channel is load-bearing). They are kept apart from the resource modules because evaluating them there
exceeds the per-process memory cap (`moreLeanArgs = ["-M", "8000"]` in `lakefile.toml`); `gApproxModexp`'s
controls are in `ResourceWitnessApprox` and `ResourceWitnessApproxSum`. No column depends on this module:
every `*_column_is_satisfiable` and `*_R_count_parsed_holds` lives in the resource modules.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

set_option maxHeartbeats 8000000 in
/-- **THE WITNESS PRICES SOMETHING, AND HERE IS WHAT.**  Measured off this ledger at the
    admissible point, then written down — never the other way round.

`t = 7 · toff` is not decoration here: `64211 = 7 · 9173` is the arithmetic identity
`onePrimeCost_t_eq` proves symbolically, checked once numerically so that a ledger whose `t` key
had drifted on ONE of the six callees would fail here even though the symbolic proof still went
through on the other five. -/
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
/-- **THE `c:` BAND THIS UNIT DECLARES IS ITS OWN `meas:` KEY, MINUS THE PERSISTENT
    FIXUP SLOTS — AND THE TWO WERE COMPUTED BY DIFFERENT PROGRAMS.**

`Gidney2025.prog`'s `gadget gOnePrime[…, c: cb + <six bands>]` is a twelve-line expression in
`W1 w1 D cl w3 W3a W3b ell w4 W4 f`.  `ProbeG25OnePrimeAdmissible.py` evaluates it by hand at the
witness and gets **13622**.  `onePrimeCost … .meas`, built here out of six `Finset.sum` ledgers,
gives **13670**.  The difference is **48 = (W3a − 2)·W3b**, which is EXACTLY the count of
`gLoop3`'s PERSISTENT fixup slots — the ones the artifact's own comment says live in the separate
`recBase` band and are therefore not in `cb`'s.

THIS IS THE CHECK THAT TIES THE RECORD DECLARATION TO THE PRICED COLUMN.  A record band wider or
narrower than the measurements it holds is a collision or a leak, and `specCostOK` cannot see it —
it reads `b.resource` and never `b.qWidth`/the `c:` line.  Two independent evaluators agreeing to
within a term whose value is named in the artifact is the strongest statement available here. -/
theorem gOnePrime_declared_band_is_meas_minus_persistent_fixups :
    (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).meas
      = 13622 + (8 - 2) * 8 := by
  simp only [onePrimeCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq]
  decide

set_option maxHeartbeats 8000000 in
/-- **`Tanf` IS LOAD-BEARING; `Tbar` IS NOT (2026-10-09).**

Zeroing `Tanf` drops `clifford` by **6956** (the `cxTable` terms of the `lookupPP` cascades).
Zeroing `Tbar` changes nothing: every phaseup is one record-parity grid, `czParity(n)` cells
whatever the table. (The per-bit vent bands they replaced priced `59673` here; the grids price
`9288`, so the witness fell from `183963` to `133578`.)  `gadget-slot-base-is-added-twice`'s
sibling failure — a column that is TRUE and BLIND because its context carries one table and
`Ctx.lookupArr` returns `fun _ => 0` for the missing one — is what the `Tanf` pair excludes. -/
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


#print axioms gOnePrime_witness_cost
#print axioms gOnePrime_declared_band_is_meas_minus_persistent_fixups
#print axioms gOnePrime_column_reads_Tanf_not_Tbar

end FormalRV.Audit.Gidney2025.ResourceProof
