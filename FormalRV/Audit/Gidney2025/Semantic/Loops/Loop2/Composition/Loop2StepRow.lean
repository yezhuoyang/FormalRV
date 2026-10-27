import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.ConstAdderMaps
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.State.Loop2Value
import FormalRV.QParamSpec.Basis.StridedBand

/-!
# `gLoop2Step` data maps: the long-division step

This module holds what is specific to `gLoop2Step`, the long-division step. The generic pieces (the two
data maps `cB1`/`cB2` at an arbitrary constant, their output states, their locality, the bit split and
the input encoding at an offset) live in `ConstAdderMaps`, and `gUnloop2Step` runs the same two maps in
the other order with other constants. This module shows that the two `.prog` maps are `cB1`/`cB2` at this
block's constants (`l2sMap_eq_shift`), that composed they compute `loop2Step` (`l2sBoth_state`, with the
width-generic `l2sBoth_state_at`), and gives the data map at the offset (`l2Map_target`); it parses the
row `gL2SReq` (`gL2SReq_is_a_full_triple`). The coherent row of `spec gLoop2Step` is proved from the two
leaf rows in `HoareLoop2StepSource` (`parsed_contract`); the loop modules reuse the data-map lemmas here.

## The gadget

    gadget gLoop2Step[q: dlogBase + 3*(n+2), c: cb + 2*n - 1](n, cl, modulus, dlogBase, cb):
      addConstNoCarry(n+1, 2^(n+1) - modulus*2^(n-cl), cb) @ shift(dlogBase)
      conditionalAddPNC(n, 3*n+1, modulus*2^(n-cl), cb+n) @ shift(dlogBase)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.Loop2StepRow

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec (BasisFn writeBits SExpr Band Ctx Writer)
open FormalRV.QParamSpec.QParamSpec.Meaning (basisOf specTriple)
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail (pureOf strideWires writeBits_stride_at writeBits_stride_off
  valN_var valN_add valN_mul valN_lit valN_toN writer_proj_support)
open FormalRV.Examples.MeasAdder.Spec (shiftMap shiftMap_at shiftMap_comp)
open FormalRV.Arithmetic (shiftGate)
open FormalRV.Arithmetic (prepareConstRead prepareMaskedConstRead adder_input_F Gate.applyNat)
open FormalRV.Audit.Gidney2025.ConstAdders (l2D l2P l2sMap1 l2sMap2 l2sCom1 l2sCom2)
open FormalRV.Audit.Gidney2025.ConstAdderMaps
open FormalRV.Audit.Gidney2025.Loop2Arith
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Framework.BaseCom (c_eval)

/-! ## §1 THE TWO `.prog` MAPS **ARE** `cB1`/`cB2` AT THIS BLOCK'S CONSTANTS

`ConstAdders.l2sMap1`/`l2sMap2` are the maps `MxLC_gLoop2Step` is stated with; `cB1_shift` /
`cB2_shift` say each is the `shiftMap` of its base-zero self. -/

theorem l2sMap1_eq_shift (dlogBase m cl modulus : Nat) :
    l2sMap1 dlogBase m cl modulus = shiftMap dlogBase (cB1 m (l2D (m + 2) cl modulus)) := by
  show (fun g => Gate.applyNat (shiftGate dlogBase (cP1 m (l2D (m + 2) cl modulus)))
      (shiftMap dlogBase (cV1 m)
        (Gate.applyNat (shiftGate dlogBase (cP1 m (l2D (m + 2) cl modulus))) g))) = _
  exact cB1_shift dlogBase m (l2D (m + 2) cl modulus)

theorem l2sMap2_eq_shift (dlogBase m cl modulus : Nat) :
    l2sMap2 dlogBase m cl modulus = shiftMap dlogBase (cB2 m (l2P (m + 2) cl modulus)) := by
  show (fun g => Gate.applyNat (shiftGate dlogBase (cP2 m (l2P (m + 2) cl modulus)))
      (shiftMap dlogBase (cV2 m)
        (Gate.applyNat (shiftGate dlogBase (cP2 m (l2P (m + 2) cl modulus))) g))) = _
  exact cB2_shift dlogBase m (l2P (m + 2) cl modulus)

/-- **THE WHOLE GADGET'S MAP IS THE SHIFT OF ONE BASE-ZERO MAP.** -/
theorem l2sMap_eq_shift (dlogBase m cl modulus : Nat) :
    (fun f => l2sMap2 dlogBase m cl modulus (l2sMap1 dlogBase m cl modulus f))
      = shiftMap dlogBase
          (fun f => cB2 m (l2P (m + 2) cl modulus) (cB1 m (l2D (m + 2) cl modulus) f)) := by
  rw [shiftMap_comp dlogBase (cB1 m (l2D (m + 2) cl modulus)) (cB2 m (l2P (m + 2) cl modulus)),
    l2sMap1_eq_shift, l2sMap2_eq_shift]

/-! ## §2 THE TWO STATEMENTS, COMPOSED, ARE `loop2Step`

`Loop2Arith` did the arithmetic and was NUMERICALLY VALIDATED FIRST (173,712 states, 498
settings, 0 mismatches, four mutation controls rejecting).  §2 says the two `Nat` functions it
names are the ones this circuit actually computes. -/

theorem l2P_is_thr (n cl modulus : Nat) : l2P n cl modulus = l2thrNat cl modulus n := rfl

theorem wideAdd_is_l2sub (m cl modulus x : Nat)
    (hthr : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) :
    wideAdd m (l2D (m + 2) cl modulus) x = l2subNat cl modulus x (m + 2) :=
  l2sub_is_addConst cl modulus x (m + 2) hthr

theorem wideCond_is_l2fix (m cl modulus Y : Nat) :
    wideCond m (l2P (m + 2) cl modulus) Y = l2fixNat cl modulus Y (m + 2) :=
  l2fix_is_condAdd cl modulus Y (m + 2)

/-- **THE WHOLE GADGET'S DATA MAP, AT BASE ZERO, IS `loop2Step`.** -/
theorem l2sBoth_state (m cl modulus x : Nat)
    (hthr : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) :
    cB2 m (l2P (m + 2) cl modulus) (cB1 m (l2D (m + 2) cl modulus) (adder_input_F (m + 4) 0 x))
      = adder_input_F (m + 4) 0 (loop2StepNat cl modulus x (m + 2)) := by
  rw [cB1_wide, cB2_wide, wideCond_is_l2fix, wideAdd_is_l2sub m cl modulus x hthr]
  rfl

/-- **THE STEP'S DATA MAP AT *ANY* REGISTER WIDTH** — the width-generic twin of
`l2sBoth_state`, and the form `gLoop2` needs.

WHY THE FIXED-WIDTH VERSION CANNOT SERVE THE LOOP.  `gLoop2` runs `gLoop2Step` at
DECREASING widths `n = D-1-u` inside a register of FIXED width `D`, so every trip but the first
acts on a register WIDER than its own `n`.  `gLoop2Step`'s own row is stated at exactly `m+4`
and its binder `∀ x < 2^(n+2)` is its OWN register's width — the loop feeds it larger values, so
the row cannot be cited trip by trip.  This lemma is the way round: `cB1_wideAt`/`cB2_wideAt`
give the two halves at any `W ≥ m+3`, so the composite map is `loop2StepNat` at every width.
NOTHING about the CIRCUIT changes — only the width the map is read at. -/
theorem l2sBoth_state_at (m cl modulus x W : Nat) (hW : m + 3 ≤ W)
    (hthr : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) :
    cB2 m (l2P (m + 2) cl modulus) (cB1 m (l2D (m + 2) cl modulus) (adder_input_F W 0 x))
      = adder_input_F W 0 (loop2StepNat cl modulus x (m + 2)) := by
  rw [cB1_wideAt m (l2D (m + 2) cl modulus) x W hW,
      cB2_wideAt m (l2P (m + 2) cl modulus) (wideAdd m (l2D (m + 2) cl modulus) x) W hW,
      wideCond_is_l2fix, wideAdd_is_l2sub m cl modulus x hthr]
  rfl

/-- **THE FIXED-WIDTH ROW IS THE `W := m+4` INSTANCE.**  So the generalisation is strict and
nothing downstream of `l2sBoth_state` needs re-proving. -/
theorem l2sBoth_state_at_extends (m cl modulus x : Nat)
    (hthr : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) :
    cB2 m (l2P (m + 2) cl modulus) (cB1 m (l2D (m + 2) cl modulus) (adder_input_F (m + 4) 0 x))
      = adder_input_F (m + 4) 0 (loop2StepNat cl modulus x (m + 2)) :=
  l2sBoth_state_at m cl modulus x (m + 4) (by omega) hthr

/-! ## §3 THE DATA MAP AT THE OFFSET — §2 transported by `shiftMap` -/

/-- **THE GADGET'S DATA MAP, AT EVERY TARGET WIRE OF THE STRIDED BAND.** -/
theorem l2Map_target (dlogBase m cl modulus xv j : Nat)
    (hthr : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) (hj : j < m + 4) :
    l2sMap2 dlogBase m cl modulus (l2sMap1 dlogBase m cl modulus
        (writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false)))
        (dlogBase + 1 + 3 * j)
      = Nat.testBit (loop2StepNat cl modulus xv (m + 2)) j := by
  have hcomp := congrFun (l2sMap_eq_shift dlogBase m cl modulus)
    (writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false))
  rw [show dlogBase + 1 + 3 * j = (1 + 3 * j) + dlogBase from by omega]
  rw [hcomp, shiftMap_at, input_shift, l2sBoth_state m cl modulus xv hthr,
    adder_input_apply, show (1 + 3 * j) % 3 = 1 from by omega,
    show (1 + 3 * j) / 3 = j from by omega]
  simp [hj]

/-! ## §4 THE ROW

`specTriple_of_basis_mixture` is the driver a MEASURING row needs: what a mixture owes is a
SUPPORT fact, not an equality.  Note what the support only asks for — agreement BELOW `cb`,
which is exactly where the data band lives. -/

qparmspec_def gL2SReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop2Step"

/-- ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gL2SReq_is_a_full_triple :
    (gL2SReq.assumes.isSome && gL2SReq.ensures.isSome) = true := rfl

/-! RETIRED (2026-09-16): the basis-lane row proof `gLoop2Step_correct` (a `specTriple` on the
old `∀ x < 2^(n+2) .` writer shape) is gone with the spec: `spec gLoop2Step` is a coherent,
spectator-scoped row now, proved from the two leaf rows in `HoareLoop2StepCoherent`
(`parsed_contract`).  The data-map lemmas above (`l2sBoth_state_at`, `l2Map_target`) are what
the loop module still reuses. -/

end FormalRV.Audit.Gidney2025.Loop2StepRow
