/-
  FormalRV.Audit.Gidney2025.Semantic.Loop2StepRow — `gLoop2Step`, the long-division step.

      gadget gLoop2Step[q: dlogBase + 3*(n+2), c: cb + 2*n - 1](n, cl, modulus, dlogBase, cb):
        @ shift(dlogBase): addConstNoCarry(n+1, 2^(n+1) - modulus*2^(n-cl), cb)
        @ shift(dlogBase): conditionalAddPNC(n, 3*n+1, modulus*2^(n-cl), cb+n)

      ensures  {{ |loop2Step(cl, modulus, x, n)⟩_q[dlogBase+1, dlogBase+3*(n+2)+1 : 3) }}

  ★ EVERYTHING GENERIC LIVES IN `ConstAdderMaps` — the two data maps `cB1`/`cB2` at an ARBITRARY
  constant, their full output states, their locality, the bit split, and the input encoding at an
  offset.  `gUnloop2Step` runs the SAME two maps in the other order with other constants, so this
  file holds only what is specific to `gLoop2Step`:

    §1  the two `.prog` maps ARE `cB1`/`cB2` at this block's constants
    §2  …composed, they compute `loop2Step` (`Loop2Arith`, numerically validated first)
    §3  the data map at the offset
    §4  the row

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.ConstAdderMaps
import FormalRV.Audit.Gidney2025.Semantic.Loop2Value
import FormalRV.QParamSpec.Basis.StridedBand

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
open FormalRV.BQAlgo (prepareConstRead prepareMaskedConstRead adder_input_F Gate.applyNat)
open FormalRV.Audit.Gidney2025.ConstAdders (l2D l2P l2sMap1 l2sMap2 l2sCom1 l2sCom2)
open FormalRV.Audit.Gidney2025.ConstAdderMaps
open FormalRV.Audit.Gidney2025.Loop2Arith
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Framework.BaseCom (c_eval)

/-! ## §1 THE TWO `.prog` MAPS **ARE** `cB1`/`cB2` AT THIS BLOCK'S CONSTANTS

★ `ConstAdders.l2sMap1`/`l2sMap2` are the maps `MxLC_gLoop2Step` is stated with; `cB1_shift` /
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

/-- ★★★★★★ **THE WHOLE GADGET'S MAP IS THE SHIFT OF ONE BASE-ZERO MAP.** -/
theorem l2sMap_eq_shift (dlogBase m cl modulus : Nat) :
    (fun f => l2sMap2 dlogBase m cl modulus (l2sMap1 dlogBase m cl modulus f))
      = shiftMap dlogBase
          (fun f => cB2 m (l2P (m + 2) cl modulus) (cB1 m (l2D (m + 2) cl modulus) f)) := by
  rw [shiftMap_comp dlogBase (cB1 m (l2D (m + 2) cl modulus)) (cB2 m (l2P (m + 2) cl modulus)),
    l2sMap1_eq_shift, l2sMap2_eq_shift]

/-! ## §2 ★★★★★★★ THE TWO STATEMENTS, COMPOSED, ARE `loop2Step`

⚠ `Loop2Arith` did the arithmetic and was NUMERICALLY VALIDATED FIRST (173,712 states, 498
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

/-- ★★★★★★★ **THE WHOLE GADGET'S DATA MAP, AT BASE ZERO, IS `loop2Step`.** -/
theorem l2sBoth_state (m cl modulus x : Nat)
    (hthr : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) :
    cB2 m (l2P (m + 2) cl modulus) (cB1 m (l2D (m + 2) cl modulus) (adder_input_F (m + 4) 0 x))
      = adder_input_F (m + 4) 0 (loop2StepNat cl modulus x (m + 2)) := by
  rw [cB1_wide, cB2_wide, wideCond_is_l2fix, wideAdd_is_l2sub m cl modulus x hthr]
  rfl

/-- ★★★★★★★ **THE STEP'S DATA MAP AT *ANY* REGISTER WIDTH** — the width-generic twin of
`l2sBoth_state`, and the form `gLoop2` needs.

⚠ WHY THE FIXED-WIDTH VERSION CANNOT SERVE THE LOOP.  `gLoop2` runs `gLoop2Step` at
DECREASING widths `n = D-1-u` inside a register of FIXED width `D`, so every trip but the first
acts on a register WIDER than its own `n`.  `gLoop2Step`'s own row is stated at exactly `m+4`
and its binder `∀ x < 2^(n+2)` is its OWN register's width — the loop feeds it larger values, so
the row cannot be cited trip by trip.  This lemma is the way round: `cB1_wideAt`/`cB2_wideAt`
give the two halves at any `W ≥ m+3`, so the composite map is `loop2StepNat` at every width.
★ NOTHING about the CIRCUIT changes — only the width the map is read at. -/
theorem l2sBoth_state_at (m cl modulus x W : Nat) (hW : m + 3 ≤ W)
    (hthr : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) :
    cB2 m (l2P (m + 2) cl modulus) (cB1 m (l2D (m + 2) cl modulus) (adder_input_F W 0 x))
      = adder_input_F W 0 (loop2StepNat cl modulus x (m + 2)) := by
  rw [cB1_wideAt m (l2D (m + 2) cl modulus) x W hW,
      cB2_wideAt m (l2P (m + 2) cl modulus) (wideAdd m (l2D (m + 2) cl modulus) x) W hW,
      wideCond_is_l2fix, wideAdd_is_l2sub m cl modulus x hthr]
  rfl

/-- ★ **THE FIXED-WIDTH ROW IS THE `W := m+4` INSTANCE.**  So the generalisation is strict and
nothing downstream of `l2sBoth_state` needs re-proving. -/
theorem l2sBoth_state_at_extends (m cl modulus x : Nat)
    (hthr : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) :
    cB2 m (l2P (m + 2) cl modulus) (cB1 m (l2D (m + 2) cl modulus) (adder_input_F (m + 4) 0 x))
      = adder_input_F (m + 4) 0 (loop2StepNat cl modulus x (m + 2)) :=
  l2sBoth_state_at m cl modulus x (m + 4) (by omega) hthr

/-! ## §3 THE DATA MAP AT THE OFFSET — §2 transported by `shiftMap` -/

/-- ★★★★★★★ **THE GADGET'S DATA MAP, AT EVERY TARGET WIRE OF THE STRIDED BAND.** -/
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

/-! ## §4 ★★★★★★★ THE ROW

`specTriple_of_basis_mixture` is the driver a MEASURING row needs: what a mixture owes is a
SUPPORT fact, not an equality.  ★ Note what the support only asks for — agreement BELOW `cb`,
which is exactly where the data band lives. -/

qparmspec_def gL2SReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop2Step"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gL2SReq_is_a_full_triple :
    (gL2SReq.assumes.isSome && gL2SReq.ensures.isSome) = true := rfl

def l2SLo : SExpr := (SExpr.var "dlogBase").add (.lit 1)
def l2SHi : SExpr :=
  ((SExpr.var "dlogBase").add ((SExpr.lit 3).mul ((SExpr.var "n").add (.lit 2)))).add (.lit 1)
def l2SBand : Band := .strided .q l2SLo l2SHi (.lit 3)
def l2SVal : SExpr :=
  SExpr.app "loop2Step" [.var "cl", .var "modulus", .var "x", .var "n"]

/-- The source explicitly initializes both work rails before specifying the data rail. -/
def l2SPre : Writer :=
  let top := (SExpr.var "dlogBase").add ((SExpr.lit 3).mul ((SExpr.var "n").add (.lit 2)))
  .tensor
    (.tensor (.ketConst false (.strided .q (.var "dlogBase") top (.lit 3)))
      (.ketConst false (.strided .q ((SExpr.var "dlogBase").add (.lit 2))
        (top.add (.lit 2)) (.lit 3))))
    (.ketE (.var "x") l2SBand)

theorem l2s_binders :
    gL2SReq.binders = [("x", some ((SExpr.lit 2).pow ((SExpr.var "n").add (.lit 2))))] := rfl

theorem l2s_assumes : gL2SReq.assumes = some { ket := .w l2SPre } := rfl

theorem l2s_ensures : gL2SReq.ensures = some { ket := .w (.ketE l2SVal l2SBand) } := rfl

set_option maxHeartbeats 8000000 in
/-- ★★★★★★★ **`70_Gidney2025`'s `gLoop2Step` MEETS ITS SPEC.**  The long-division step's register
ends holding `loop2Step(cl, modulus, x, n)`, at every `x`.

⚠ THE HYPOTHESES ARE THE BLOCK'S OWN `requires`, AND BOTH ARITHMETIC CONJUNCTS ARE SPENT:
`cl ≤ n` on the `SExpr.sub` inside `l2thr` (`Loop2Value`), and `modulus * 2^(n-cl) < 2^n` on the
add-versus-subtract reconciliation (`Loop2Arith` §2).  ★ `2 ≤ n` is carried by the shape `n = m+2`.

★★ NUMERICALLY VALIDATED BEFORE IT WAS PROVED: 173,712 states over 498 admissible settings, zero
mismatches, four mutation controls rejecting (`Loop2Arith`'s header). -/
theorem gLoop2Step_correct (F : Nat) (c : Ctx) (dim m cl modulus dlogBase cb : Nat)
    (hclC : c.lookupVar "cl" = ((cl : Nat) : ℂ))
    (hmdC : c.lookupVar "modulus" = ((modulus : Nat) : ℂ))
    (hdbC : c.lookupVar "dlogBase" = ((dlogBase : Nat) : ℂ))
    (hnC : c.lookupVar "n" = ((m + 2 : Nat) : ℂ))
    -- the `requires`, VERBATIM
    (hcln : cl ≤ m + 2)
    (hthr : modulus * 2 ^ ((m + 2) - cl) < 2 ^ (m + 2))
    -- ★ `hqcb` IS `dlogBase + 3*(n+2) ≤ cb`, ADDED to the block's `requires` on 2026-08-29
    --   (see `ConstAdderMaps.overlap_refutes_the_ensures` for the counterexample that
    --   justified the repair).  It was already needed here before it was written there.
    (hqcb : dlogBase + (3 * m + 12) ≤ cb) (hcbd : cb + (2 * m + 3) ≤ dim) :
    specTriple gL2SReq gDefs (F + 4) c dim
      (Com.useq (l2sCom1 dim dlogBase m cl modulus cb)
        (l2sCom2 dim dlogBase m cl modulus cb)) := by
  refine FormalRV.Examples.MeasAdder.specTriple_of_basis_mixture
    gL2SReq gDefs (F + 4) c dim _ _ _ rfl rfl rfl ?_
  rw [l2s_binders]
  intro xv _
  set cc : Ctx := c.withVar "x" ((xv : Nat) : ℂ) with hcc
  have hcl : cc.lookupVar "cl" = ((cl : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hclC
  have hmd : cc.lookupVar "modulus" = ((modulus : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hmdC
  have hdb : cc.lookupVar "dlogBase" = ((dlogBase : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hdbC
  have hn : cc.lookupVar "n" = ((m + 2 : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnC
  have hx : cc.lookupVar "x" = ((xv : Nat) : ℂ) := by rw [hcc]; rfl
  have vcl : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "cl") = ((cl : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hcl
  have vmd : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "modulus") = ((modulus : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hmd
  have vdb : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "dlogBase") = ((dlogBase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hdb
  have vn : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "n") = ((m + 2 : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hn
  have vx : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "x") = ((xv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hx
  have hLo : ∀ f, SExpr.evalF gDefs f cc l2SLo = ((dlogBase + 1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ dlogBase 1 (vdb _) (valN_lit _ _ _ _)
  have hHi : ∀ f, SExpr.evalF gDefs f cc l2SHi
      = ((dlogBase + 3 * (m + 4) + 1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (dlogBase + 3 * (m + 4)) 1
      (valN_add _ _ _ _ _ dlogBase (3 * (m + 4))
        (vdb _)
        (valN_mul _ _ _ _ _ 3 (m + 4) (valN_lit _ _ _ _)
          (valN_add _ _ _ _ _ (m + 2) 2 (vn _) (valN_lit _ _ _ _))))
      (valN_lit _ _ _ _)
  have hSt : ∀ f, SExpr.evalF gDefs f cc (SExpr.lit 3) = ((3 : Nat) : ℂ) :=
    fun f => valN_lit _ _ _ _
  have hband : Band.wires gDefs (F + 4) cc l2SBand
      = strideWires (dlogBase + 1) 3 (m + 4) := by
    rw [l2SBand, FormalRV.QParamSpec.BasisRail.wires_strided_q gDefs (F + 4) cc _ _ _
      (dlogBase + 1) (dlogBase + 3 * (m + 4) + 1) 3 (hLo _) (hHi _) (hSt _) (by omega),
      show (dlogBase + 3 * (m + 4) + 1 - (dlogBase + 1) + 3 - 1) / 3 = m + 4 from by omega]
  have hbasis : basisOf gDefs (F + 4) cc l2SPre (fun _ => false)
      = writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false) := by
    change basisOf gDefs (F + 4) cc (.ketE (.var "x") l2SBand)
      (basisOf gDefs (F + 4) cc (.ketConst false _)
        (basisOf gDefs (F + 4) cc (.ketConst false _) (fun _ => false))) = _
    rw [FormalRV.QParamSpec.BasisRail.basisOf_ketConst_of_agrees gDefs _ cc false _ _
      (fun _ _ => rfl)]
    rw [FormalRV.QParamSpec.BasisRail.basisOf_ketConst_of_agrees gDefs _ cc false _ _
      (fun _ _ => rfl)]
    simp only [basisOf, hband, valN_toN (vx _)]
  have hrec : ∀ i, i < 2 * m + 3 →
      writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false) (cb + i) = false := by
    intro i _
    rw [writeBits_stride_off (dlogBase + 1) 3 xv (m + 4) _ (cb + i)
      (fun k hk he => by omega)]
  have hval : SExpr.evalF gDefs (F + 4) cc l2SVal
      = ((loop2StepNat cl modulus xv (m + 2) : Nat) : ℂ) :=
    gLoop2Step_value F cc _ _ _ _ cl modulus xv (m + 2) (vcl _) (vmd _) (vx _) (vn _) hcln
  have hthr2 : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2) := hthr
  refine Exists.intro (FormalRV.Examples.MeasAdder.Spec.bandMix dim cb (2 * m + 3)
      ((fun f => l2sMap2 dlogBase m cl modulus (l2sMap1 dlogBase m cl modulus f))
        (writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false))))
    (And.intro (FormalRV.Examples.MeasAdder.bandMix_conjT dim cb (2 * m + 3) _)
      (And.intro ?_ ?_))
  · refine FormalRV.Examples.MeasAdder.bandMix_support dim cb _ (2 * m + 3) _ ?_
    intro h hh
    refine writer_proj_support gDefs (F + 4) cc dim _ rfl h ?_
    intro q hq
    obtain ⟨j, hj, hq1, hq2⟩ :=
      FormalRV.QParamSpec.BasisStridedBand.writerCells_strided_mem gDefs (F + 4) cc _ _ _ _
        (dlogBase + 1) (dlogBase + 3 * (m + 4) + 1) 3 (m + 4)
        (loop2StepNat cl modulus xv (m + 2))
        (hLo _) (hHi _) (hSt _) (by omega) (by omega) hval q hq
    refine ⟨by omega, ?_⟩
    rw [hq1, hq2, hh (dlogBase + 1 + 3 * j) (by omega)]
    exact l2Map_target dlogBase m cl modulus xv j hthr2 hj
  · show c_eval (Com.useq (l2sCom1 dim dlogBase m cl modulus cb)
        (l2sCom2 dim dlogBase m cl modulus cb))
        (pureOf dim (basisOf gDefs (F + 4) cc
          l2SPre (fun _ => false))) = _
    rw [hbasis]
    exact FormalRV.Audit.Gidney2025.ConstAdders.MxLC_gLoop2Step dim m cl modulus dlogBase cb
      hqcb hcbd _ hrec

end FormalRV.Audit.Gidney2025.Loop2StepRow
