/-
  FormalRV.Audit.Gidney2025.Semantic.Unloop2StepRow — `gUnloop2Step`, the long-division step's
  INVERSE.

      gadget gUnloop2Step[q: dlogBase + 3*(n+2), c: cb + 2*n - 1](n, cl, modulus, dlogBase, cb):
        @ shift(dlogBase): conditionalAddPNC(n, 3*n+1, 2^n - modulus*2^(n-cl), cb)
        @ shift(dlogBase): addConstNoCarry(n+1, modulus*2^(n-cl), cb + (n-1))

      ensures  {{ |unloop2Step(cl, modulus, x, n)⟩_q[dlogBase+1, dlogBase+3*(n+2)+1 : 3) }}

  ★★ **THE SAME TWO UNITS AS `gLoop2Step`, IN THE OTHER ORDER, WITH OTHER CONSTANTS.**  Nothing
  about the adders is re-proved: `ConstAdderMaps` states `cB1`/`cB2` at an ARBITRARY constant, and
  this file only

    §1  assembles the mixture ledger (the record band splits `m+1` then `m+2`, not `m+2` then `m+1`)
    §2  names the two maps as shifts of `cB2`/`cB1`
    §3  composes them into `unloop2Step` (`Loop2Arith` §6, numerically validated first)
    §4  reads the composite at the strided band, and §5 is the row.

  ⚠⚠ **BOTH BLOCKS SHIPPED WITHOUT SEPARATING THE RECORD BAND FROM THE DATA BAND, AND THAT WAS
  REPAIRED (2026-08-29).**  `requires` said only `cb + 2*n - 1 ≤ dim`, so `cb = dlogBase + 1` —
  target bit 0 of the very register the `ensures` describes — was admitted.  Under that overlap
  the measured adders write their release outcomes ONTO data wires, and a released slot is a 50/50
  MIXTURE that no computational-basis projector fixes: the `ensures` is FALSE, not merely
  unprovable.  `ConstAdderMaps.overlap_refutes_the_ensures` is the compiled counterexample, and
  `dlogBase + 3*(n+2) ≤ cb` (this file's `hqcb`) is now in both blocks' `requires`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.ConstAdderMaps
import FormalRV.Audit.Gidney2025.Semantic.Loop2Value
import FormalRV.QParamSpec.Corpus.StridedBand

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.Unloop2StepRow

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec (BasisFn writeBits SExpr Band Ctx Writer)
open FormalRV.QParamSpec.QParamSpec.Meaning (basisOf specTriple)
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.CorpusRail (pureOf gateCom strideWires writeBits_stride_at
  writeBits_stride_off valN_var valN_add valN_mul valN_lit valN_toN writer_proj_support)
open FormalRV.QParamSpec.MeasAdder (shiftMap shiftMap_at shiftMap_comp Frames Frames_mono
  Frames_comp Frames_shiftMap Frames_vFwd Frames_vCas Frames_vRevSeg Frames_vMFirst
  vCas vFwd vMFirst vRevSeg)
open FormalRV.QParamSpec.CorpusMeasAdder (MxLC MxLC_seq')
open FormalRV.Arithmetic (shiftGate shiftGate_wellTyped)
open FormalRV.BQAlgo (prepareConstRead prepareMaskedConstRead adder_input_F Gate.applyNat
  prepareConstRead_wt_at prepareMaskedConstRead_wt_at)
open FormalRV.Audit.Gidney2025.ConstAdders (l2P addNoCarryComAt Frames_of_wellTyped
  MxLC_addConstNoCarryAt MxLC_condAddPNCAt)
open FormalRV.Audit.Gidney2025.ConstAdderMaps
open FormalRV.Audit.Gidney2025.Loop2Arith
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Framework.BaseCom (c_eval)

/-! ## §1 THE LEDGER

⚠ THE RECORD BAND SPLITS THE OTHER WAY.  `conditionalAddPNC(n, …)` owns `n-1 = m+1` slots at `cb`
and `addConstNoCarry(n+1, …)` owns `n = m+2` at `cb + (n-1)` — the mirror of `gLoop2Step`, whose
first callee is the wider one.  The total `2n-1 = 2m+3` is the same. -/

/-- statement one's constant: `2^n − modulus·2^(n−cl)`. -/
def u2C (m cl modulus : Nat) : Nat := 2 ^ (m + 2) - l2P (m + 2) cl modulus

noncomputable def u2sCom1 (dim dlogBase m cl modulus cb : Nat) : BaseCom dim :=
  Com.useq (gateCom dim (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1))))
    (Com.useq (addNoCarryComAt dim dlogBase (m + 2) cb)
      (gateCom dim (shiftGate dlogBase
        (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1)))))

noncomputable def u2sCom2 (dim dlogBase m cl modulus cb : Nat) : BaseCom dim :=
  Com.useq (gateCom dim (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2P (m + 2) cl modulus))))
    (Com.useq (addNoCarryComAt dim dlogBase (m + 1 + 2) (cb + (m + 1)))
      (gateCom dim (shiftGate dlogBase
        (prepareConstRead (m + 1 + 2) (l2P (m + 2) cl modulus)))))

noncomputable def u2sMap1 (dlogBase m cl modulus : Nat) : BasisFn → BasisFn :=
  fun f => Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1)))
    (shiftMap dlogBase (fun g => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m g))))
      (Gate.applyNat (shiftGate dlogBase
        (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1))) f))

noncomputable def u2sMap2 (dlogBase m cl modulus : Nat) : BasisFn → BasisFn :=
  fun f => Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2P (m + 2) cl modulus)))
    (shiftMap dlogBase
      (fun g => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) g))))
      (Gate.applyNat (shiftGate dlogBase
        (prepareConstRead (m + 1 + 2) (l2P (m + 2) cl modulus))) f))


/-! ## §1b THE TWO FRAMING FACTS, AT AN ARBITRARY BOUND

⚠ SAME EXTRACTION AS `ConstAdders`' §18b, AND FOR THE SAME REASON.  `MxLC_gUnloop2Step` proved its
framing facts inline at `cb` — the trip's OWN record base.  `Frames` is ANTITONE in its bound, so a
fact at a trip's base does NOT transport to the loop's (smaller) base, and the loop rule needs one
bound shared by every trip.  Giving the bound its own name `B` fixes it once.

★ They hold at the loop's base because of the `.prog` repair (`dlogBase + 3*(D+2) ≤ cb`): every
trip's `m` is at most `D-3`, so the separation is available at all of them. -/

theorem Frames_u2sMap1 (dlogBase m cl modulus B : Nat)
    (hqcb : dlogBase + (3 * m + 12) ≤ B) :
    Frames B (u2sMap1 dlogBase m cl modulus) := by
  have hmaskWT : FormalRV.BQAlgo.Gate.WellTyped (3 * m + 8)
      (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1)) :=
    prepareMaskedConstRead_wt_at (3 * m + 8) (m + 2) _ (3 * (m + 2) + 1)
      (by omega) (by omega) (by omega)
      (fun j _ => by unfold FormalRV.BQAlgo.read_idx; omega)
  have hpM : Frames B (Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1)))) :=
    Frames_mono (Frames_of_wellTyped (dlogBase + (3 * m + 8)) _
      (shiftGate_wellTyped dlogBase (3 * m + 8) _ hmaskWT)) (by omega)
  have hcM : Frames B (shiftMap dlogBase
      (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h))))) := by
    refine Frames_mono (Frames_shiftMap dlogBase (3 * m + 6) _ ?_) (by omega)
    exact Frames_comp (3 * m + 6) (fun h => vCas (m + 2) (vFwd m h))
      (fun h => vMFirst (vRevSeg m m h))
      (Frames_comp (3 * m + 6) (vFwd m) (vCas (m + 2))
        (Frames_vFwd (3 * m + 6) m (by omega)) (Frames_vCas (3 * m + 6) (m + 2) (by omega)))
      (Frames_comp (3 * m + 6) (vRevSeg m m) vMFirst
        (Frames_vRevSeg (3 * m + 6) m (by omega) m) (Frames_vMFirst (3 * m + 6) (by omega)))
  have hFrA1 : Frames B (fun f => shiftMap dlogBase
      (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h))))
      (Gate.applyNat (shiftGate dlogBase
        (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1))) f)) :=
    Frames_comp B (Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1))))
      (shiftMap dlogBase (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h))))) hpM hcM
  exact Frames_comp B (fun f => shiftMap dlogBase
    (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h))))
    (Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1))) f))
    (Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1)))) hFrA1 hpM

/-- …and the plain-constant half, at the same arbitrary bound. -/
theorem Frames_u2sMap2 (dlogBase m cl modulus B : Nat)
    (hqcb : dlogBase + (3 * m + 12) ≤ B) :
    Frames B (u2sMap2 dlogBase m cl modulus) := by
  have hpC : Frames B (Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2P (m + 2) cl modulus)))) :=
    Frames_mono (Frames_of_wellTyped (dlogBase + 3 * (m + 1 + 2)) _
      (shiftGate_wellTyped dlogBase (3 * (m + 1 + 2)) _
        (prepareConstRead_wt_at (3 * (m + 1 + 2)) (m + 1 + 2) _ (by omega) (by omega))))
      (by omega)
  have hcC : Frames B (shiftMap dlogBase
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h))))) := by
    refine Frames_mono (Frames_shiftMap dlogBase (3 * (m + 1) + 6) _ ?_) (by omega)
    exact Frames_comp (3 * (m + 1) + 6) (fun h => vCas (m + 1 + 2) (vFwd (m + 1) h))
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) h))
      (Frames_comp (3 * (m + 1) + 6) (vFwd (m + 1)) (vCas (m + 1 + 2))
        (Frames_vFwd (3 * (m + 1) + 6) (m + 1) (by omega))
        (Frames_vCas (3 * (m + 1) + 6) (m + 1 + 2) (by omega)))
      (Frames_comp (3 * (m + 1) + 6) (vRevSeg (m + 1) (m + 1)) vMFirst
        (Frames_vRevSeg (3 * (m + 1) + 6) (m + 1) (by omega) (m + 1))
        (Frames_vMFirst (3 * (m + 1) + 6) (by omega)))
  have hFrB1 : Frames B (fun f => shiftMap dlogBase
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h))))
      (Gate.applyNat (shiftGate dlogBase
        (prepareConstRead (m + 1 + 2) (l2P (m + 2) cl modulus))) f)) :=
    Frames_comp B (Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2P (m + 2) cl modulus))))
      (shiftMap dlogBase
        (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h)))))
      hpC hcC
  exact Frames_comp B (fun f => shiftMap dlogBase
    (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h))))
    (Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2P (m + 2) cl modulus))) f))
    (Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2P (m + 2) cl modulus)))) hFrB1 hpC

/-- ★★★★★★ **THE INVERSE STEP'S MIXTURE LEDGER.**  ⚠ BOTH FACTORS PINNED at every `Frames_comp`
and at `MxLC_seq'`: with `_`s the higher-order unifier takes `F := id`. -/
theorem MxLC_gUnloop2Step (dim m cl modulus dlogBase cb : Nat)
    (hqcb : dlogBase + (3 * m + 12) ≤ cb) (hcbd : cb + (2 * m + 3) ≤ dim) :
    MxLC dim cb (2 * m + 3)
      (Com.useq (u2sCom1 dim dlogBase m cl modulus cb) (u2sCom2 dim dlogBase m cl modulus cb))
      (fun f => u2sMap2 dlogBase m cl modulus (u2sMap1 dlogBase m cl modulus f)) := by
  have hmaskWT : FormalRV.BQAlgo.Gate.WellTyped (3 * m + 8)
      (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1)) :=
    prepareMaskedConstRead_wt_at (3 * m + 8) (m + 2) _ (3 * (m + 2) + 1)
      (by omega) (by omega) (by omega)
      (fun j _ => by unfold FormalRV.BQAlgo.read_idx; omega)
  have hA : MxLC dim cb (m + 1) (u2sCom1 dim dlogBase m cl modulus cb)
      (u2sMap1 dlogBase m cl modulus) :=
    MxLC_condAddPNCAt dim dlogBase m (u2C m cl modulus) (3 * (m + 2) + 1) (3 * m + 8) cb
      (by omega) (by omega) (by omega) hmaskWT (by omega) (by omega)
  have hB : MxLC dim (cb + (m + 1)) (m + 2) (u2sCom2 dim dlogBase m cl modulus cb)
      (u2sMap2 dlogBase m cl modulus) :=
    MxLC_addConstNoCarryAt dim dlogBase (m + 1) (l2P (m + 2) cl modulus) (cb + (m + 1))
      (by omega) (by omega) (by omega)
  have hpM : Frames cb (Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1)))) :=
    Frames_mono (Frames_of_wellTyped (dlogBase + (3 * m + 8)) _
      (shiftGate_wellTyped dlogBase (3 * m + 8) _ hmaskWT)) (by omega)
  have hpC : Frames cb (Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2P (m + 2) cl modulus)))) :=
    Frames_mono (Frames_of_wellTyped (dlogBase + 3 * (m + 1 + 2)) _
      (shiftGate_wellTyped dlogBase (3 * (m + 1 + 2)) _
        (prepareConstRead_wt_at (3 * (m + 1 + 2)) (m + 1 + 2) _ (by omega) (by omega))))
      (by omega)
  have hcM : Frames cb (shiftMap dlogBase
      (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h))))) := by
    refine Frames_mono (Frames_shiftMap dlogBase (3 * m + 6) _ ?_) (by omega)
    exact Frames_comp (3 * m + 6) (fun h => vCas (m + 2) (vFwd m h))
      (fun h => vMFirst (vRevSeg m m h))
      (Frames_comp (3 * m + 6) (vFwd m) (vCas (m + 2))
        (Frames_vFwd (3 * m + 6) m (by omega)) (Frames_vCas (3 * m + 6) (m + 2) (by omega)))
      (Frames_comp (3 * m + 6) (vRevSeg m m) vMFirst
        (Frames_vRevSeg (3 * m + 6) m (by omega) m) (Frames_vMFirst (3 * m + 6) (by omega)))
  have hcC : Frames cb (shiftMap dlogBase
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h))))) := by
    refine Frames_mono (Frames_shiftMap dlogBase (3 * (m + 1) + 6) _ ?_) (by omega)
    exact Frames_comp (3 * (m + 1) + 6) (fun h => vCas (m + 1 + 2) (vFwd (m + 1) h))
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) h))
      (Frames_comp (3 * (m + 1) + 6) (vFwd (m + 1)) (vCas (m + 1 + 2))
        (Frames_vFwd (3 * (m + 1) + 6) (m + 1) (by omega))
        (Frames_vCas (3 * (m + 1) + 6) (m + 1 + 2) (by omega)))
      (Frames_comp (3 * (m + 1) + 6) (vRevSeg (m + 1) (m + 1)) vMFirst
        (Frames_vRevSeg (3 * (m + 1) + 6) (m + 1) (by omega) (m + 1))
        (Frames_vMFirst (3 * (m + 1) + 6) (by omega)))
  have hFrA1 : Frames cb (fun f => shiftMap dlogBase
      (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h))))
      (Gate.applyNat (shiftGate dlogBase
        (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1))) f)) :=
    Frames_comp cb (Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1))))
      (shiftMap dlogBase (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h))))) hpM hcM
  have hFrA : Frames cb (u2sMap1 dlogBase m cl modulus) :=
    Frames_comp cb (fun f => shiftMap dlogBase
      (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h))))
      (Gate.applyNat (shiftGate dlogBase
        (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1))) f))
      (Gate.applyNat (shiftGate dlogBase
        (prepareMaskedConstRead (m + 2) (u2C m cl modulus) (3 * (m + 2) + 1)))) hFrA1 hpM
  have hFrB1 : Frames cb (fun f => shiftMap dlogBase
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h))))
      (Gate.applyNat (shiftGate dlogBase
        (prepareConstRead (m + 1 + 2) (l2P (m + 2) cl modulus))) f)) :=
    Frames_comp cb (Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2P (m + 2) cl modulus))))
      (shiftMap dlogBase
        (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h)))))
      hpC hcC
  have hFrB : Frames cb (u2sMap2 dlogBase m cl modulus) :=
    Frames_comp cb (fun f => shiftMap dlogBase
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h))))
      (Gate.applyNat (shiftGate dlogBase
        (prepareConstRead (m + 1 + 2) (l2P (m + 2) cl modulus))) f))
      (Gate.applyNat (shiftGate dlogBase
        (prepareConstRead (m + 1 + 2) (l2P (m + 2) cl modulus)))) hFrB1 hpC
  exact MxLC_seq' (dim := dim) cb cb (m + 1) (m + 2) (2 * m + 3)
    (u2sCom1 dim dlogBase m cl modulus cb) (u2sCom2 dim dlogBase m cl modulus cb)
    (u2sMap1 dlogBase m cl modulus) (u2sMap2 dlogBase m cl modulus)
    (le_refl cb) (by omega) hA hB hFrA hFrB

/-! ## §2 THE TWO MAPS ARE `cB2`/`cB1` AT THIS BLOCK'S CONSTANTS -/

theorem u2sMap1_eq_shift (dlogBase m cl modulus : Nat) :
    u2sMap1 dlogBase m cl modulus = shiftMap dlogBase (cB2 m (u2C m cl modulus)) := by
  show (fun g => Gate.applyNat (shiftGate dlogBase (cP2 m (u2C m cl modulus)))
      (shiftMap dlogBase (cV2 m)
        (Gate.applyNat (shiftGate dlogBase (cP2 m (u2C m cl modulus))) g))) = _
  exact cB2_shift dlogBase m (u2C m cl modulus)

theorem u2sMap2_eq_shift (dlogBase m cl modulus : Nat) :
    u2sMap2 dlogBase m cl modulus = shiftMap dlogBase (cB1 m (l2P (m + 2) cl modulus)) := by
  show (fun g => Gate.applyNat (shiftGate dlogBase (cP1 m (l2P (m + 2) cl modulus)))
      (shiftMap dlogBase (cV1 m)
        (Gate.applyNat (shiftGate dlogBase (cP1 m (l2P (m + 2) cl modulus))) g))) = _
  exact cB1_shift dlogBase m (l2P (m + 2) cl modulus)

theorem u2sMap_eq_shift (dlogBase m cl modulus : Nat) :
    (fun f => u2sMap2 dlogBase m cl modulus (u2sMap1 dlogBase m cl modulus f))
      = shiftMap dlogBase
          (fun f => cB1 m (l2P (m + 2) cl modulus) (cB2 m (u2C m cl modulus) f)) := by
  rw [shiftMap_comp dlogBase (cB2 m (u2C m cl modulus)) (cB1 m (l2P (m + 2) cl modulus)),
    u2sMap1_eq_shift, u2sMap2_eq_shift]

/-! ## §3 ★★★★★★★ THE TWO STATEMENTS, COMPOSED, ARE `unloop2Step` -/

theorem wideCond_is_u2borrow (m cl modulus x : Nat)
    (hthr : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) :
    wideCond m (u2C m cl modulus) x = u2borrowNat cl modulus x (m + 2) :=
  u2borrow_is_condAdd cl modulus x (m + 2) hthr

theorem wideAdd_is_u2add (m cl modulus Y : Nat) :
    wideAdd m (l2P (m + 2) cl modulus) Y = u2addNat cl modulus Y (m + 2) := rfl

/-- ★★★★★★★ **THE WHOLE GADGET'S DATA MAP, AT BASE ZERO, IS `unloop2Step`.** -/
theorem u2sBoth_state (m cl modulus x : Nat)
    (hthr : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) :
    cB1 m (l2P (m + 2) cl modulus) (cB2 m (u2C m cl modulus) (adder_input_F (m + 4) 0 x))
      = adder_input_F (m + 4) 0 (unloop2StepNat cl modulus x (m + 2)) := by
  rw [cB2_wide, cB1_wide, wideAdd_is_u2add, wideCond_is_u2borrow m cl modulus x hthr]
  rfl


/-- ★★★★★★★ **THE WIDTH-GENERIC FORM — what a LOOP over this gadget must compose through.**

⚠ A LOOP CANNOT CITE `gUnloop2Step`'s ROW: that row's binder is `∀ x < 2^(n+2)`, this gadget's OWN
register width, and `gUnloop2` feeds it values from a register `2^k` times larger.  Stating the MAP
at an arbitrary band width `W` removes the obstruction — the mirror of `Loop2StepRow`'s
`l2sBoth_state_at`, and for the same reason. -/
theorem u2sBoth_state_at (m cl modulus x W : Nat) (hW : m + 3 ≤ W)
    (hthr : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) :
    cB1 m (l2P (m + 2) cl modulus) (cB2 m (u2C m cl modulus) (adder_input_F W 0 x))
      = adder_input_F W 0 (unloop2StepNat cl modulus x (m + 2)) := by
  rw [cB2_wideAt m (u2C m cl modulus) x W hW,
      cB1_wideAt m (l2P (m + 2) cl modulus) (wideCond m (u2C m cl modulus) x) W hW,
      wideAdd_is_u2add, wideCond_is_u2borrow m cl modulus x hthr]
  rfl

/-- ★ **THE FIXED-WIDTH STATEMENT IS THE `W := m+4` INSTANCE** — so the generalisation is strict
and nothing downstream of `u2sBoth_state` needs re-proving. -/
theorem u2sBoth_state_at_extends (m cl modulus x : Nat)
    (hthr : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) :
    cB1 m (l2P (m + 2) cl modulus) (cB2 m (u2C m cl modulus) (adder_input_F (m + 4) 0 x))
      = adder_input_F (m + 4) 0 (unloop2StepNat cl modulus x (m + 2)) :=
  u2sBoth_state_at m cl modulus x (m + 4) (by omega) hthr

/-! ## §4 THE DATA MAP AT THE OFFSET -/

theorem u2Map_target (dlogBase m cl modulus xv j : Nat)
    (hthr : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) (hj : j < m + 4) :
    u2sMap2 dlogBase m cl modulus (u2sMap1 dlogBase m cl modulus
        (writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false)))
        (dlogBase + 1 + 3 * j)
      = Nat.testBit (unloop2StepNat cl modulus xv (m + 2)) j := by
  have hcomp := congrFun (u2sMap_eq_shift dlogBase m cl modulus)
    (writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false))
  rw [show dlogBase + 1 + 3 * j = (1 + 3 * j) + dlogBase from by omega]
  rw [hcomp, shiftMap_at, input_shift, u2sBoth_state m cl modulus xv hthr,
    adder_input_apply, show (1 + 3 * j) % 3 = 1 from by omega,
    show (1 + 3 * j) / 3 = j from by omega]
  simp [hj]

/-! ## §5 ★★★★★★★ THE ROW -/

qparmspec_def gU2SReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gUnloop2Step"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gU2SReq_is_a_full_triple :
    (gU2SReq.assumes.isSome && gU2SReq.ensures.isSome) = true := rfl

def u2SLo : SExpr := (SExpr.var "dlogBase").add (.lit 1)
def u2SHi : SExpr :=
  ((SExpr.var "dlogBase").add ((SExpr.lit 3).mul ((SExpr.var "n").add (.lit 2)))).add (.lit 1)
def u2SBand : Band := .strided .q u2SLo u2SHi (.lit 3)
def u2SVal : SExpr :=
  SExpr.app "unloop2Step" [.var "cl", .var "modulus", .var "x", .var "n"]

theorem u2s_binders :
    gU2SReq.binders = [("x", some ((SExpr.lit 2).pow ((SExpr.var "n").add (.lit 2))))] := rfl

theorem u2s_assumes : gU2SReq.assumes = some { ket := .w (.ketE (.var "x") u2SBand) } := rfl

theorem u2s_ensures : gU2SReq.ensures = some { ket := .w (.ketE u2SVal u2SBand) } := rfl

/-- ★★★★★★★ **`70_Gidney2025`'s `gUnloop2Step` MEETS ITS SPEC.**

★ ITS `requires` IS WEAKER THAN `gLoop2Step`'s AND STILL SUFFICES: `modulus < 2^cl ∧ cl ≤ n`
DERIVES `modulus·2^(n−cl) < 2^n` (`Loop2Arith.thr_lt_of_modulus_lt`), so the conjunct `gLoop2Step`
states explicitly is redundant here rather than missing.

⚠ `hqcb` IS NOT IN THE `requires` — see the file header.

★★ NUMERICALLY VALIDATED BEFORE PROVED: 43,152 states over 243 settings, zero mismatches, four
mutation controls rejecting, and `unloop2Step ∘ loop2Step = id` on every state. -/
theorem gUnloop2Step_correct (F : Nat) (c : Ctx) (dim m cl modulus dlogBase cb : Nat)
    (hclC : c.lookupVar "cl" = ((cl : Nat) : ℂ))
    (hmdC : c.lookupVar "modulus" = ((modulus : Nat) : ℂ))
    (hdbC : c.lookupVar "dlogBase" = ((dlogBase : Nat) : ℂ))
    (hnC : c.lookupVar "n" = ((m + 2 : Nat) : ℂ))
    -- the `requires`, VERBATIM …
    (hcln : cl ≤ m + 2) (hmd : modulus < 2 ^ cl) (hcbd : cb + (2 * m + 3) ≤ dim)
    -- … and the wire separation, which the `requires` now STATES (repaired 2026-08-29;
    --   `hqcb` is `dlogBase + 3*(n+2) ≤ cb` at `n = m+2`)
    (hqcb : dlogBase + (3 * m + 12) ≤ cb) :
    specTriple gU2SReq gDefs (F + 4) c dim
      (Com.useq (u2sCom1 dim dlogBase m cl modulus cb)
        (u2sCom2 dim dlogBase m cl modulus cb)) := by
  have hthr : l2thrNat cl modulus (m + 2) < 2 ^ (m + 2) :=
    thr_lt_of_modulus_lt cl modulus (m + 2) hcln hmd
  refine FormalRV.QParamSpec.CorpusMeasAdder.specTriple_of_basis_mixture
    gU2SReq gDefs (F + 4) c dim _ _ _ rfl rfl rfl ?_
  rw [u2s_binders]
  intro xv _
  set cc : Ctx := c.withVar "x" ((xv : Nat) : ℂ) with hcc
  have hcl : cc.lookupVar "cl" = ((cl : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hclC
  have hmdv : cc.lookupVar "modulus" = ((modulus : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hmdC
  have hdb : cc.lookupVar "dlogBase" = ((dlogBase : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hdbC
  have hn : cc.lookupVar "n" = ((m + 2 : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnC
  have hx : cc.lookupVar "x" = ((xv : Nat) : ℂ) := by rw [hcc]; rfl
  have vcl : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "cl") = ((cl : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hcl
  have vmd : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "modulus") = ((modulus : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hmdv
  have vdb : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "dlogBase") = ((dlogBase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hdb
  have vn : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "n") = ((m + 2 : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hn
  have vx : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "x") = ((xv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hx
  have hLo : ∀ f, SExpr.evalF gDefs f cc u2SLo = ((dlogBase + 1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ dlogBase 1 (vdb _) (valN_lit _ _ _ _)
  have hHi : ∀ f, SExpr.evalF gDefs f cc u2SHi = ((dlogBase + 3 * (m + 4) + 1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (dlogBase + 3 * (m + 4)) 1
      (valN_add _ _ _ _ _ dlogBase (3 * (m + 4)) (vdb _)
        (valN_mul _ _ _ _ _ 3 (m + 4) (valN_lit _ _ _ _)
          (valN_add _ _ _ _ _ (m + 2) 2 (vn _) (valN_lit _ _ _ _))))
      (valN_lit _ _ _ _)
  have hSt : ∀ f, SExpr.evalF gDefs f cc (SExpr.lit 3) = ((3 : Nat) : ℂ) :=
    fun f => valN_lit _ _ _ _
  have hband : Band.wires gDefs (F + 4) cc u2SBand = strideWires (dlogBase + 1) 3 (m + 4) := by
    rw [u2SBand, FormalRV.QParamSpec.CorpusRail.wires_strided_q gDefs (F + 4) cc _ _ _
      (dlogBase + 1) (dlogBase + 3 * (m + 4) + 1) 3 (hLo _) (hHi _) (hSt _) (by omega),
      show (dlogBase + 3 * (m + 4) + 1 - (dlogBase + 1) + 3 - 1) / 3 = m + 4 from by omega]
  have hbasis : basisOf gDefs (F + 4) cc (Writer.ketE (SExpr.var "x") u2SBand) (fun _ => false)
      = writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false) := by
    simp only [basisOf, hband, valN_toN (vx _)]
  have hrec : ∀ i, i < 2 * m + 3 →
      writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false) (cb + i) = false := by
    intro i _
    rw [writeBits_stride_off (dlogBase + 1) 3 xv (m + 4) _ (cb + i) (fun k hk he => by omega)]
  have hval : SExpr.evalF gDefs (F + 4) cc u2SVal
      = ((unloop2StepNat cl modulus xv (m + 2) : Nat) : ℂ) :=
    gUnloop2Step_value F cc _ _ _ _ cl modulus xv (m + 2) (vcl _) (vmd _) (vx _) (vn _) hcln
  refine Exists.intro (FormalRV.QParamSpec.MeasAdder.bandMix dim cb (2 * m + 3)
      ((fun f => u2sMap2 dlogBase m cl modulus (u2sMap1 dlogBase m cl modulus f))
        (writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false))))
    (And.intro (FormalRV.QParamSpec.CorpusMeasAdder.bandMix_conjT dim cb (2 * m + 3) _)
      (And.intro ?_ ?_))
  · refine FormalRV.QParamSpec.CorpusMeasAdder.bandMix_support dim cb _ (2 * m + 3) _ ?_
    intro h hh
    refine writer_proj_support gDefs (F + 4) cc dim _ rfl h ?_
    intro q hq
    obtain ⟨j, hj, hq1, hq2⟩ :=
      FormalRV.QParamSpec.CorpusStridedBand.writerCells_strided_mem gDefs (F + 4) cc _ _ _ _
        (dlogBase + 1) (dlogBase + 3 * (m + 4) + 1) 3 (m + 4)
        (unloop2StepNat cl modulus xv (m + 2))
        (hLo _) (hHi _) (hSt _) (by omega) (by omega) hval q hq
    refine ⟨by omega, ?_⟩
    rw [hq1, hq2, hh (dlogBase + 1 + 3 * j) (by omega)]
    exact u2Map_target dlogBase m cl modulus xv j hthr hj
  · show c_eval (Com.useq (u2sCom1 dim dlogBase m cl modulus cb)
        (u2sCom2 dim dlogBase m cl modulus cb))
        (pureOf dim (basisOf gDefs (F + 4) cc
          (Writer.ketE (SExpr.var "x") u2SBand) (fun _ => false))) = _
    rw [hbasis]
    exact MxLC_gUnloop2Step dim m cl modulus dlogBase cb hqcb hcbd _ hrec

end FormalRV.Audit.Gidney2025.Unloop2StepRow
