import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.Loop2Row
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.State.Loop2LoopValue

/-!
# Join of `gLoop2`'s state and value columns

This module joins the two columns of `gLoop2`. `Loop2Row` is the state column: `gLoop2`'s lowered
call is a mixture ledger whose bit action is `foldMap (l2F …) (D-cl)`. `Loop2LoopValue` is the value
column: the `pyLoop2` its `ensures` cites is the `D-cl`-trip fold of `loop2StepNat` at index
`D-1-t`. This module shows that the state column's bit action, applied to the data band, is the
value column's fold (`l2Fold_target`), and that the carry and helper bands stay clean
(`l2Fold_target_carry`, `l2Fold_target_helper`), by one induction over the trip count
(`l2Base_fold_is_loop2StepNat_fold`, `foldMap_l2F_is_shift`) whose step is
`Loop2StepRow.l2sBoth_state_at`.

## Why the width-generic step

A loop cannot cite its step's row: `gLoop2Step`'s binder is `∀ x < 2^(n+2)`, its own register's
width, and `gLoop2` feeds it values from a register `2^k` times larger. `l2sBoth_state_at` sidesteps
that by being about the map at an arbitrary band width `W`, not about the row, so no re-indexing is
needed. Every trip's side conditions come from the loop bound, and both are tight at the last trip:
`l2sBoth_state_at`'s `m + 3 ≤ W` becomes `D - u ≤ W`, and `thr_lt_of_modulus_lt`'s `cl ≤ n` becomes
`cl ≤ D - 1 - u`, which at `u = D-cl-1` reads `cl ≤ cl` (`width_condition_is_the_first_trip`,
`threshold_condition_is_tight`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop2FoldState

open FormalRV.QParamSpec.QParamSpec (BasisFn writeBits)
open FormalRV.QParamSpec.BasisMxLCFold (foldMap)
open FormalRV.Examples.MeasAdder.Spec (shiftMap shiftMap_id shiftMap_at shiftMap_comp)
open FormalRV.QParamSpec.BasisRail (strideWires)
open FormalRV.QParamSpec.BasisMxLCFold (foldMap_succ)
open FormalRV.Audit.Gidney2025.ConstAdderMaps (adder_input_apply input_shiftAt)
open FormalRV.Arithmetic (adder_input_F)
open FormalRV.Audit.Gidney2025.ConstAdders (l2D l2P l2sMap1 l2sMap2)
open FormalRV.Audit.Gidney2025.ConstAdderMaps (cB1 cB2)
open FormalRV.Audit.Gidney2025.Loop2Arith (loop2StepNat l2thrNat thr_lt_of_modulus_lt)
open FormalRV.Audit.Gidney2025.Loop2StepRow (l2sBoth_state_at)
open FormalRV.Audit.Gidney2025.Loop2Row (l2F)

/-- The base-zero bit-action of trip `u`: the step's two constant-adder maps, at this trip's `m`.

The index is written `(D-3-u) + 2`, not `D-1-u`, and that is not cosmetic.  Under `Nat` monus the
two differ whenever `u + 3 > D`, so only the first spelling makes `l2F_is_shift` hold for every `u`
rather than just inside the loop bound.  They coincide where the loop actually runs, and
`l2Base_index` below is that step. -/
noncomputable def l2Base (D cl modulus : Nat) : Nat → BasisFn → BasisFn :=
  fun u g => cB2 (D - 3 - u) (l2P ((D - 3 - u) + 2) cl modulus)
              (cB1 (D - 3 - u) (l2D ((D - 3 - u) + 2) cl modulus) g)

/-- inside the loop bound the two spellings agree. -/
theorem l2Base_index (D u : Nat) (h : u + 3 ≤ D) : (D - 3 - u) + 2 = D - 1 - u := by omega

/-- trip `u`'s `.prog` map is its base-zero map, shifted onto the register. -/
theorem l2F_is_shift (dlogBase D cl modulus u : Nat) :
    l2F dlogBase D cl modulus u = shiftMap dlogBase (l2Base D cl modulus u) := by
  show (fun f => l2sMap2 dlogBase (D - 3 - u) cl modulus
      (l2sMap1 dlogBase (D - 3 - u) cl modulus f)) = _
  rw [FormalRV.Audit.Gidney2025.Loop2StepRow.l2sMap_eq_shift dlogBase (D - 3 - u) cl modulus]
  show shiftMap dlogBase (fun f => cB2 (D - 3 - u) (l2P ((D - 3 - u) + 2) cl modulus)
      (cB1 (D - 3 - u) (l2D ((D - 3 - u) + 2) cl modulus) f)) = _
  rfl

/-- **The state column's bit-action is the value column's fold.**

Applied to the data band `adder_input_F W 0 x0`, the first `n` trips of `gLoop2`'s base-zero action
produce `adder_input_F W 0` of the first `n` trips of the `loop2StepNat` fold — the very function
`gPyLoop2_value` shows `pyLoop2` to be.

`n ≤ D - cl` again, and here it is doing two jobs: keeping `D-3-u` from truncating (so the trip's
`m+2` really is `D-1-u`) and keeping `cl ≤ D-1-u` alive for the threshold bound. -/
theorem l2Base_fold_is_loop2StepNat_fold (D cl modulus W x0 : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hW : D ≤ W) (hmd : modulus < 2 ^ cl) :
    ∀ n, n ≤ D - cl →
      (List.range n).foldl (fun g u => l2Base D cl modulus u g) (adder_input_F W 0 x0)
        = adder_input_F W 0
            ((List.range n).foldl (fun x t => loop2StepNat cl modulus x (D - 1 - t)) x0) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hn3 : n + 3 ≤ D := by omega
      have hidx : (D - 3 - n) + 2 = D - 1 - n := by omega
      have hthr : l2thrNat cl modulus ((D - 3 - n) + 2) < 2 ^ ((D - 3 - n) + 2) := by
        rw [hidx]
        exact thr_lt_of_modulus_lt cl modulus (D - 1 - n) (by omega) hmd
      show cB2 (D - 3 - n) (l2P ((D - 3 - n) + 2) cl modulus)
          (cB1 (D - 3 - n) (l2D ((D - 3 - n) + 2) cl modulus) _) = _
      rw [l2sBoth_state_at (D - 3 - n) cl modulus _ W (by omega) hthr, hidx]


/-! ## §2 The whole fold is one shift

Trip by trip the maps are shifts; `shiftMap_comp` collapses the composite into a single shift of the
composed base-zero action.  So the loop's bit-action lives entirely at base zero, and §1 applies to
it directly. -/

/-- the `foldMap` the ledger carries is the shift of the base-zero fold. -/
theorem foldMap_l2F_is_shift (dlogBase D cl modulus : Nat) :
    ∀ n, foldMap (l2F dlogBase D cl modulus) n
      = shiftMap dlogBase
          (fun f => (List.range n).foldl (fun g u => l2Base D cl modulus u g) f) := by
  intro n
  induction n with
  | zero =>
      show (fun f => f) = _
      rw [show (fun f : BasisFn => (List.range 0).foldl
            (fun g u => l2Base D cl modulus u g) f) = (fun f => f) from rfl, shiftMap_id]
  | succ n ih =>
      have hstep : (fun f : BasisFn => (List.range (n + 1)).foldl
            (fun g u => l2Base D cl modulus u g) f)
          = (fun f => l2Base D cl modulus n
              ((List.range n).foldl (fun g u => l2Base D cl modulus u g) f)) := by
        funext g
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep, shiftMap_comp dlogBase
        (fun f => (List.range n).foldl (fun g u => l2Base D cl modulus u g) f)
        (l2Base D cl modulus n)]
      funext f
      rw [foldMap_succ, ih, l2F_is_shift]

/-! ## §3 The join -/

/-- **`gLoop2`'s ledger action, on the data band, is `pyLoop2`.**

The state column says the loop's channel writes `bandMix` of `foldMap (l2F …) (D-cl)` applied to the
input.  This says that map, read at every target wire of the block's own strided band, is the
`loop2StepNat` fold — the function `gPyLoop2_value` identifies with the `ensures`' `pyLoop2`.

Nothing re-indexes.  Circuit trip `u` runs at `n = D-1-u`; value trip `t` runs at `D-1-t`.  The
two columns were built from opposite ends and their indices already agree.

`D ≤ W` is `l2sBoth_state_at`'s width condition at the widest trip (`u = 0`), and it is what lets
the block's own band width serve every trip at once. -/
theorem l2Fold_target (dlogBase D cl modulus W x0 j : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hW : D ≤ W) (hmd : modulus < 2 ^ cl) (hj : j < W) :
    foldMap (l2F dlogBase D cl modulus) (D - cl)
        (writeBits (strideWires (dlogBase + 1) 3 W) x0 (fun _ => false))
        (dlogBase + 1 + 3 * j)
      = Nat.testBit ((List.range (D - cl)).foldl
          (fun x t => loop2StepNat cl modulus x (D - 1 - t)) x0) j := by
  have hcomp := congrFun (foldMap_l2F_is_shift dlogBase D cl modulus (D - cl))
    (writeBits (strideWires (dlogBase + 1) 3 W) x0 (fun _ => false))
  rw [show dlogBase + 1 + 3 * j = (1 + 3 * j) + dlogBase from by omega]
  rw [hcomp, shiftMap_at, input_shiftAt,
    l2Base_fold_is_loop2StepNat_fold D cl modulus W x0 hcl hclD hW hmd (D - cl) (le_refl _),
    adder_input_apply, show (1 + 3 * j) % 3 = 1 from by omega,
    show (1 + 3 * j) / 3 = j from by omega]
  simp [hj]



/-! ## §3b The other two bands — cleanliness comes for free

`gLoop2`'s `ensures` is a three-factor tensor: the carry band `q[dlogBase, …, :3)` and the helper
band `q[dlogBase+2, …, :3)` must both come back to `|0⟩`, alongside the data band's `pyLoop2`.

And that costs nothing extra.  §1 is an equality of whole basis functions, not a claim about the
data wires only — and `adder_input_F W 0` is false on both residues (`%3 = 0` reads `testBit 0`,
`%3 = 2` is the carry slot and is false outright).  So the same lemma that computes the data band
also discharges the two cleanliness factors.  No ancilla argument is needed at the loop level
because `l2sBoth_state_at` already made one at the trip level. -/

/-- the carry band comes back to `|0⟩`.  No bound on `j` — `adder_input_F _ 0` reads
`Nat.testBit 0`, which is false at every index. -/
theorem l2Fold_target_carry (dlogBase D cl modulus W x0 j : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hW : D ≤ W) (hmd : modulus < 2 ^ cl) :
    foldMap (l2F dlogBase D cl modulus) (D - cl)
        (writeBits (strideWires (dlogBase + 1) 3 W) x0 (fun _ => false))
        (dlogBase + 3 * j) = false := by
  have hcomp := congrFun (foldMap_l2F_is_shift dlogBase D cl modulus (D - cl))
    (writeBits (strideWires (dlogBase + 1) 3 W) x0 (fun _ => false))
  rw [show dlogBase + 3 * j = (3 * j) + dlogBase from by omega]
  rw [hcomp, shiftMap_at, input_shiftAt,
    l2Base_fold_is_loop2StepNat_fold D cl modulus W x0 hcl hclD hW hmd (D - cl) (le_refl _),
    adder_input_apply, show (3 * j) % 3 = 0 from by omega]
  simp

/-- the helper band comes back to `|0⟩`.  This one is the carry slot of the strided triple,
false in `adder_input_F` unconditionally. -/
theorem l2Fold_target_helper (dlogBase D cl modulus W x0 j : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hW : D ≤ W) (hmd : modulus < 2 ^ cl) :
    foldMap (l2F dlogBase D cl modulus) (D - cl)
        (writeBits (strideWires (dlogBase + 1) 3 W) x0 (fun _ => false))
        (dlogBase + 2 + 3 * j) = false := by
  have hcomp := congrFun (foldMap_l2F_is_shift dlogBase D cl modulus (D - cl))
    (writeBits (strideWires (dlogBase + 1) 3 W) x0 (fun _ => false))
  rw [show dlogBase + 2 + 3 * j = (2 + 3 * j) + dlogBase from by omega]
  rw [hcomp, shiftMap_at, input_shiftAt,
    l2Base_fold_is_loop2StepNat_fold D cl modulus W x0 hcl hclD hW hmd (D - cl) (le_refl _),
    adder_input_apply, show (2 + 3 * j) % 3 = 2 from by omega]
  rfl

/-! ## §4 Controls -/

/-- Control — **`D ≤ W` is the widest trip's condition, and it is tight.**  `l2sBoth_state_at`
asks `m + 3 ≤ W`; trip `u` has `m = D-3-u`, so the demand is `D - u ≤ W`, maximal at the first trip.
One band width therefore serves every trip — but not a narrower one. -/
theorem width_condition_is_the_first_trip (D W : Nat) (h3 : 3 ≤ D) :
    ((D - 3 - 0) + 3 = D) ∧ (D ≤ W → ∀ u, (D - 3 - u) + 3 ≤ W) := by
  refine ⟨by omega, fun hW u => by omega⟩

/-- Control — **the threshold bound survives to the last trip, and only just.**
`thr_lt_of_modulus_lt` needs `cl ≤ n`; at trip `u` that is `cl ≤ D-1-u`, and at the artifact's last
trip `u = D-cl-1` it reads `cl ≤ cl`.  One more trip and it is false. -/
theorem threshold_condition_is_tight (D cl : Nat) (hcl : 2 ≤ cl) (_hclD : cl ≤ D) (hlt : cl < D) :
    cl ≤ D - 1 - (D - cl - 1) ∧ ¬ (cl ≤ D - 1 - (D - cl)) := by
  refine ⟨by omega, by omega⟩

/-- Anti-vacuity — **the join's hypotheses are satisfiable.**  `D=6, cl=2, modulus=3, W=6`
meets `2 ≤ cl`, `cl ≤ D`, `D ≤ W` and `modulus < 2^cl` at once, so `l2Fold_target` is not a theorem
about an empty parameter set. -/
theorem join_hypotheses_are_satisfiable :
    (2:Nat) ≤ 2 ∧ (2:Nat) ≤ 6 ∧ (6:Nat) ≤ 6 ∧ (3:Nat) < 2 ^ 2 := by
  refine ⟨by omega, by omega, by omega, by omega⟩

end FormalRV.Audit.Gidney2025.Loop2FoldState
