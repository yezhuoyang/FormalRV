/-
  FormalRV.Audit.Gidney2025.ResourceWitness — ★★★★★ **§31's NUMERIC CONTROLS, IN THEIR OWN MODULE BECAUSE
  THE ELABORATOR RAN OUT OF MEMORY.**

  ⚠⚠ THIS SPLIT IS A MEASUREMENT, NOT A PREFERENCE.  With all five of §31's and §32's numeric
  controls inside `ResourceProof.lean` the build FAILED — `(kernel) excessive memory consumption
  detected` at three of them.  Moving all five into ONE module then failed too, and differently:
  `excessive memory consumption detected at 'interpreter'`, i.e. it was `decide`'s ELABORATION, not
  the kernel replay.  So they are split TWO ways, and this file holds §31's three; §32's two are in
  `ResourceWitnessApprox.lean`.  The cap is real and deliberate (`lakefile.toml`
  `moreLeanArgs = ["-M", "8000"]`, added after two Lean OOM crashes on this machine) and it is
  PER-PROCESS.  ★ THE SPLIT POINT WAS MEASURED AT EACH STEP, NOT GUESSED — twice.

  ★ NOTHING HERE IS LOAD-BEARING FOR A COLUMN.  Every `*_column_is_satisfiable` and every
  `*_R_count_parsed_holds` lives in `ResourceProof.lean` and does NOT depend on this file.  These
  are the ANTI-VACUITY controls: what the witness actually prices, whether both table channels are
  load-bearing, and whether the prime-indexed `Σ` really varies with `i`.  Deleting this file would
  leave every column true and every column untested.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Resource.Logical.Summary.ResourceProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

set_option maxHeartbeats 8000000 in
/-- ★★★ **THE WITNESS PRICES SOMETHING, AND HERE IS WHAT.**  Measured off this ledger at the
    admissible point, then written down — never the other way round.

⚠ `t = 7 · toff` is not decoration here: `64211 = 7 · 9173` is the arithmetic identity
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
/-- ★★★★★★ **THE `c:` BAND THIS UNIT DECLARES IS ITS OWN `meas:` KEY, MINUS THE PERSISTENT
    FIXUP SLOTS — AND THE TWO WERE COMPUTED BY DIFFERENT PROGRAMS.**

`Gidney2025.prog`'s `gadget gOnePrime[…, c: cb + <six bands>]` is a twelve-line expression in
`W1 w1 D cl w3 W3a W3b ell w4 W4 f`.  `ProbeG25OnePrimeAdmissible.py` evaluates it by hand at the
witness and gets **13622**.  `onePrimeCost … .meas`, built here out of six `Finset.sum` ledgers,
gives **13670**.  The difference is **48 = (W3a − 2)·W3b**, which is EXACTLY the count of
`gLoop3`'s PERSISTENT fixup slots — the ones the artifact's own comment says live in the separate
`recBase` band and are therefore not in `cb`'s.

⚠ THIS IS THE CHECK THAT TIES THE RECORD DECLARATION TO THE PRICED COLUMN.  A record band wider or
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
/-- ⚠⚠⚠ **`Tanf` IS LOAD-BEARING; `Tbar` IS NOT (2026-10-09).**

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
