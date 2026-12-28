import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.Unloop2Row
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.State.Unloop2LoopValue
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.Loop2Inverse

/-!
# gUnloop2's state and value columns and the inverse collapse

This module is the mirror of `Loop2FoldState`: the state column's bit-action, read at the block's
own band, is the `unloop2StepNat` fold that `Unloop2LoopValue.gPyUnloop2_value` identifies with the
program's `pyUnloop2` (`u2Base_fold_is_unloop2StepNat_fold`, `foldMap_u2F_is_shift`). `u2Base` is
the base-zero bit-action of a trip: the step's two constant-adder maps in the inverse order. The
module then takes one step the forward proof does not need: `gUnloop2`'s `assumes` is the forward
fold and its `ensures` is `x0`, so the row needs the composite to collapse, which is exactly
`Loop2Inverse.pyUnloop2_inverts_pyLoop2`. `u2Fold_target_inverts` returns `x0` on the forward fold's
output and `u2Fold_target_carry` returns the carry residue to `|0⟩`.

## Side conditions

Both side conditions are trivial here, unlike the forward proof's. `u2sBoth_state_at`'s threshold is
`l2thrNat cl modulus (cl+u) < 2^(cl+u)`, and `cl ≤ cl+u` holds outright; its width condition
`(cl+u-2)+3 ≤ W` is tightest at the last trip, not the first, and reads `D ≤ W`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Unloop2FoldState

open FormalRV.QParamSpec.QParamSpec (BasisFn writeBits)
open FormalRV.QParamSpec.BasisRail (strideWires)
open FormalRV.QParamSpec.BasisMxLCFold (foldMap foldMap_succ)
open FormalRV.Examples.MeasAdder.Spec (shiftMap shiftMap_id shiftMap_at shiftMap_comp)
open FormalRV.Arithmetic (adder_input_F)
open FormalRV.Audit.Gidney2025.ConstAdders (l2P)
open FormalRV.Audit.Gidney2025.ConstAdderMaps (cB1 cB2 adder_input_apply input_shiftAt)
open FormalRV.Audit.Gidney2025.Loop2Arith (unloop2StepNat l2thrNat thr_lt_of_modulus_lt)
open FormalRV.Audit.Gidney2025.Unloop2StepRow (u2C u2sMap1 u2sMap2 u2sBoth_state_at)
open FormalRV.Audit.Gidney2025.Unloop2Row (u2M u2M_eq u2F)

/-- The base-zero bit-action of trip `u`: the step's two constant-adder maps, in the inverse order
(`cB2` — the conditional borrow — first). -/
noncomputable def u2Base (cl modulus : Nat) : Nat → BasisFn → BasisFn :=
  fun u g => cB1 (u2M cl u) (l2P (u2M cl u + 2) cl modulus)
              (cB2 (u2M cl u) (u2C (u2M cl u) cl modulus) g)

theorem u2F_is_shift (dlogBase cl modulus u : Nat) :
    u2F dlogBase cl modulus u = shiftMap dlogBase (u2Base cl modulus u) := by
  show (fun f => u2sMap2 dlogBase (u2M cl u) cl modulus
      (u2sMap1 dlogBase (u2M cl u) cl modulus f)) = _
  rw [FormalRV.Audit.Gidney2025.Unloop2StepRow.u2sMap_eq_shift dlogBase (u2M cl u) cl modulus]
  rfl

/-! ## §1 The base-zero fold is the value column's fold -/

/-- **The state column's bit-action is the `unloop2StepNat` fold.** -/
theorem u2Base_fold_is_unloop2StepNat_fold (D cl modulus W x0 : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hW : D ≤ W) (hmd : modulus < 2 ^ cl) :
    ∀ n, n ≤ D - cl →
      (List.range n).foldl (fun g u => u2Base cl modulus u g) (adder_input_F W 0 x0)
        = adder_input_F W 0
            ((List.range n).foldl (fun y t => unloop2StepNat cl modulus y (cl + t)) x0) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hidx : u2M cl n + 2 = cl + n := by simp only [u2M_eq]; omega
      have hthr : l2thrNat cl modulus (u2M cl n + 2) < 2 ^ (u2M cl n + 2) := by
        rw [hidx]
        exact thr_lt_of_modulus_lt cl modulus (cl + n) (by omega) hmd
      show cB1 (u2M cl n) (l2P (u2M cl n + 2) cl modulus)
          (cB2 (u2M cl n) (u2C (u2M cl n) cl modulus) _) = _
      rw [u2sBoth_state_at (u2M cl n) cl modulus _ W (by simp only [u2M_eq]; omega) hthr, hidx]

/-! ## §2 The whole fold is one shift -/

theorem foldMap_u2F_is_shift (dlogBase cl modulus : Nat) :
    ∀ n, foldMap (u2F dlogBase cl modulus) n
      = shiftMap dlogBase
          (fun f => (List.range n).foldl (fun g u => u2Base cl modulus u g) f) := by
  intro n
  induction n with
  | zero =>
      show (fun f => f) = _
      rw [show (fun f : BasisFn => (List.range 0).foldl
            (fun g u => u2Base cl modulus u g) f) = (fun f => f) from rfl, shiftMap_id]
  | succ n ih =>
      have hstep : (fun f : BasisFn => (List.range (n + 1)).foldl
            (fun g u => u2Base cl modulus u g) f)
          = (fun f => u2Base cl modulus n
              ((List.range n).foldl (fun g u => u2Base cl modulus u g) f)) := by
        funext g
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep, shiftMap_comp dlogBase
        (fun f => (List.range n).foldl (fun g u => u2Base cl modulus u g) f)
        (u2Base cl modulus n)]
      funext f
      rw [foldMap_succ, ih, u2F_is_shift]

/-! ## §3 The join, and the inverse that collapses it -/

/-- the ledger's bit-action at every data wire. -/
theorem u2Fold_target (dlogBase D cl modulus W x0 j : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hW : D ≤ W) (hmd : modulus < 2 ^ cl) (hj : j < W) :
    foldMap (u2F dlogBase cl modulus) (D - cl)
        (writeBits (strideWires (dlogBase + 1) 3 W) x0 (fun _ => false))
        (dlogBase + 1 + 3 * j)
      = Nat.testBit ((List.range (D - cl)).foldl
          (fun y t => unloop2StepNat cl modulus y (cl + t)) x0) j := by
  have hcomp := congrFun (foldMap_u2F_is_shift dlogBase cl modulus (D - cl))
    (writeBits (strideWires (dlogBase + 1) 3 W) x0 (fun _ => false))
  rw [show dlogBase + 1 + 3 * j = (1 + 3 * j) + dlogBase from by omega]
  rw [hcomp, shiftMap_at, input_shiftAt,
    u2Base_fold_is_unloop2StepNat_fold D cl modulus W x0 hcl hclD hW hmd (D - cl) (le_refl _),
    adder_input_apply, show (1 + 3 * j) % 3 = 1 from by omega,
    show (1 + 3 * j) / 3 = j from by omega]
  simp [hj]

/-- **And on the forward fold's output it returns `x0`.**

This is the shape `gUnloop2`'s row needs: its `assumes` writes `pyLoop2(x0)` onto the band, and its
`ensures` demands `x0` back.  The inverse is what closes the gap. -/
theorem u2Fold_target_inverts (dlogBase D cl modulus W x0 j : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hW : D ≤ W) (hmd : modulus < 2 ^ cl) (hj : j < W) :
    foldMap (u2F dlogBase cl modulus) (D - cl)
        (writeBits (strideWires (dlogBase + 1) 3 W)
          ((List.range (D - cl)).foldl
            (fun y t => FormalRV.Audit.Gidney2025.Loop2Arith.loop2StepNat cl modulus y (D - 1 - t))
            x0)
          (fun _ => false))
        (dlogBase + 1 + 3 * j)
      = Nat.testBit x0 j := by
  rw [u2Fold_target dlogBase D cl modulus W _ j hcl hclD hW hmd hj,
    FormalRV.Audit.Gidney2025.Loop2Inverse.pyUnloop2_inverts_pyLoop2 D cl modulus x0 hclD]

/-- the carry residue comes back to `|0⟩` — free, for the same reason as the forward proof. -/
theorem u2Fold_target_carry (dlogBase D cl modulus W x0 j : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hW : D ≤ W) (hmd : modulus < 2 ^ cl) :
    foldMap (u2F dlogBase cl modulus) (D - cl)
        (writeBits (strideWires (dlogBase + 1) 3 W) x0 (fun _ => false))
        (dlogBase + 3 * j) = false := by
  have hcomp := congrFun (foldMap_u2F_is_shift dlogBase cl modulus (D - cl))
    (writeBits (strideWires (dlogBase + 1) 3 W) x0 (fun _ => false))
  rw [show dlogBase + 3 * j = (3 * j) + dlogBase from by omega]
  rw [hcomp, shiftMap_at, input_shiftAt,
    u2Base_fold_is_unloop2StepNat_fold D cl modulus W x0 hcl hclD hW hmd (D - cl) (le_refl _),
    adder_input_apply, show (3 * j) % 3 = 0 from by omega]
  simp

end FormalRV.Audit.Gidney2025.Unloop2FoldState
