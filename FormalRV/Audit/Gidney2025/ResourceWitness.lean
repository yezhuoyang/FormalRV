/-
  FormalRV.Audit.Gidney2025.ResourceWitness — ★★★★★ **THE NUMERIC CONTROLS FOR §31 AND §32, IN
  THEIR OWN MODULE BECAUSE THE KERNEL RAN OUT OF MEMORY.**

  ⚠⚠ THIS SPLIT IS A MEASUREMENT, NOT A PREFERENCE.  With these five theorems inside
  `ResourceProof.lean` the build FAILED with `(kernel) excessive memory consumption detected` at
  three of them — `gOnePrime_column_is_not_table_blind`, `gApproxModexp_witness_cost` and
  `gApproxModexp_sum_is_not_a_product`.  The cap is real and deliberate (`lakefile.toml`
  `moreLeanArgs = ["-M", "8000"]`, added after two Lean OOM crashes on this machine), it is
  PER-PROCESS, and a 15 000-line module that also kernel-evaluates six `Finset.sum` ledgers at
  `W3a = W3b = 8` over two primes does not fit under it.  Splitting gives these five their own
  8 GB.

  ★ NOTHING HERE IS LOAD-BEARING FOR A COLUMN.  Every `*_column_is_satisfiable` and every
  `*_R_count_parsed_holds` lives in `ResourceProof.lean` and does NOT depend on this file.  These
  are the ANTI-VACUITY controls: what the witness actually prices, whether both table channels are
  load-bearing, and whether the prime-indexed `Σ` really varies with `i`.  Deleting this file would
  leave every column true and every column untested.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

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
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 182813 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
      decide

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **THE `c:` BAND THIS UNIT DECLARES IS ITS OWN `meas:` KEY, MINUS THE PERSISTENT
    FIXUP SLOTS — AND THE TWO WERE COMPUTED BY DIFFERENT PROGRAMS.**

`70_Gidney2025.prog`'s `gadget gOnePrime[…, c: cb + <six bands>]` is a twelve-line expression in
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
  simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
  decide

set_option maxHeartbeats 8000000 in
/-- ⚠⚠⚠ **BOTH TABLE CHANNELS ARE LOAD-BEARING, SEPARATELY, AND THE TWO DEFICITS ARE DIFFERENT
    NUMBERS THAT ADD.**

Zeroing `Tanf` alone drops `clifford` by **5800**; zeroing `Tbar` alone drops it by **59673**;
zeroing both drops it by **65473 = 5800 + 59673**.  So the two channels enter ADDITIVELY, as they
must, and a column that read one table through the other's channel would not survive this check.

★ `59673 ≫ 5800` because the `Tbar` channel is the vent ledger, which this witness runs at
`(W3a − 2)·2·W3b = 96` `gUnloop3Step` bodies plus `(W3a − 2)·W3b = 48` `gLoop3` inner cubes, while
`Tanf` is read only by the `lookupPP` cascades.  `gadget-slot-base-is-added-twice`'s sibling
failure — a column that is TRUE and BLIND because its context carries one table and
`Ctx.lookupArr` returns `fun _ => 0` for the missing one — is exactly what these four numbers
exclude. -/
theorem gOnePrime_column_is_not_table_blind :
    (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 182813
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 177013
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 123140
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun _ => 0) (fun _ => 0)).cliff = 117340 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
      decide

set_option maxHeartbeats 8000000 in
/-- ★★★ **THE WITNESS PRICES SOMETHING, AND HERE IS WHAT.**  Measured off this ledger at the
    admissible `P = 2` point, then written down.

★ `18363 = 2·9173 + 17` — twice §31's per-prime Toffoli count plus `tailToffN 1 2 17`, and
`128541 = 7·18363`.  A `t` key that had drifted on the TAIL alone (which §31 cannot see) would
fail here. -/
theorem gApproxModexp_witness_cost :
    (approxCost 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).toff = 18363
  ∧ (approxCost 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).t = 128541
  ∧ (approxCost 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).meas = 27391
  ∧ (approxCost 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).rot = 0
  ∧ (approxCost 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 366326 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [approxCost, primesCost, onePrimeAt, scatterBandCost, tailCost,
        FormalRV.QParamSpec.Grover.cost_add_eq]
      decide

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **THE `Σ` REALLY VARIES WITH `i` — AND THIS IS THE CONTROL `P = 1` COULD NOT BE.**

`cliffOnePrime(i)` reads `pAt(i)` in four places and three `i·primeStride + off…` cube offsets.
At the witness the two primes cost **182813** and **183105** Cliffords: DIFFERENT numbers.  A
ledger that had collapsed `Σ i < P . cliffOnePrime(i)` to `P · cliffOnePrime(0)` — the single most
likely way to get a prime-indexed sum wrong, and the shape `toffApprox` and `measApprox` genuinely
DO have — would give `365626` here and fail.

⚠ The `toffoli` and `meas` keys are NOT protected by this: `toffOnePrime` and `measOnePrime` do not
read `i` at all, so for those two keys the collapse is CORRECT and this control says nothing.
That asymmetry is the artifact's, not ours, and it is why the control is stated on `clifford`. -/
theorem gApproxModexp_sum_is_not_a_product :
    (onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 0).cliff = 182813
  ∧ (onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 1).cliff = 183105
  ∧ (onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 0).cliff
      ≠ (onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
           (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 1).cliff := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [onePrimeAt, onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
      decide

#print axioms gOnePrime_witness_cost
#print axioms gOnePrime_declared_band_is_meas_minus_persistent_fixups
#print axioms gOnePrime_column_is_not_table_blind
#print axioms gApproxModexp_witness_cost
#print axioms gApproxModexp_sum_is_not_a_product

end FormalRV.Audit.Gidney2025.ResourceProof
