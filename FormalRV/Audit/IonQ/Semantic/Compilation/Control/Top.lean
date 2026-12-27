import FormalRV.Audit.IonQ.Semantic.Compilation.Control.Leaves
import FormalRV.Audit.IonQ.Semantic.Compilation.Control.Arithmetic
import FormalRV.Audit.IonQ.Semantic.Compilation.Control.Lookups
import FormalRV.Audit.IonQ.Semantic.Compilation.Control.Affine

/-!
# IonQ control reading: the library

`libKC`: for a wire `q` below the quantum width `Q`, every gadget of the inlined source meets its
control contract (`Contracts.KC`): 54 gadgets never target `q` and have the admission contract
at the two widths, the lookups and the phase lookup's steps never target `q` off their ancillas
and outputs, the point addition reads `q` as a control; the twenty-one gadgets no call reaches
have the contract `False`.  Each rests on the gadget's admission contract (`Admission/Top`), at
the width `Q` and, for the 54, at the width `q` too.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Control

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Audit.IonQ.Compilation
open FormalRV.Audit.IonQ.Compilation.Admission

variable (q Q D : Nat) (ae : ArrEnv)

/-- A gadget that is not one of the five and never targets `q`. -/
theorem kc_default {g : String}
    (hg : ¬ (g = "iqQrom2" ∨ g = "iqQrom1" ∨ g = "iqPfStep" ∨ g = "iqPfFinish" ∨
      g = "iqAffineAdd"))
    (h1 : GadgetOK q D ae g) (h2 : GadgetOK Q D ae g) (hf : GadgetFrz q Q D ae q g) :
    GadgetKC iqInlinedLit q ae (KC q Q D) g :=
  gadgetKC_of_admit (fun g e ↦ KC_rank q Q D q D g e)
    (fun e o hp ↦ by simp only [KC, ite_eq_right hg] at hp; exact hp) h1 h2
    (fun d hd R hR env off hp ↦ FrzL.ctl env off R (hf d hd R hR env off hp))

/-- A gadget no call reaches. -/
theorem kc_unused {g : String}
    (hg : ¬ (g = "iqQrom2" ∨ g = "iqQrom1" ∨ g = "iqPfStep" ∨ g = "iqPfFinish" ∨
      g = "iqAffineAdd"))
    (h : ∀ e o, ¬ (K q D g).pre e o) : GadgetKC iqInlinedLit q ae (KC q Q D) g :=
  gadgetKC_unused g (fun e o hp ↦ by simp only [KC, ite_eq_right hg] at hp; exact h e o hp.1)

/-- One of the five. -/
theorem kc_special {g : String}
    (hg : g = "iqQrom2" ∨ g = "iqQrom1" ∨ g = "iqPfStep" ∨ g = "iqPfFinish" ∨ g = "iqAffineAdd")
    (h : GadgetOK Q D ae g)
    (hc : ∀ d, GadgetEnv.find iqInlinedLit g = some d → ∀ R, dict d.body = some R → ∀ env off,
      (KC q Q D g).pre env off →
        CtlL (UpgC iqInlinedLit ae (K Q D) (K Q D) (KC q Q D)) q ae env off R ∧
          parL q ae env off R = false) :
    GadgetKC iqInlinedLit q ae (KC q Q D) g :=
  gadgetKC_of_admit (fun g e ↦ KC_rank q Q D Q D g e)
    (fun e o hp ↦ by simp only [KC, ite_eq_left hg] at hp; exact ⟨hp.1, hp.1⟩) h h hc

/-- One of the five that never targets `q`. -/
theorem kc_special_frz {g : String}
    (hg : g = "iqQrom2" ∨ g = "iqQrom1" ∨ g = "iqPfStep" ∨ g = "iqPfFinish" ∨ g = "iqAffineAdd")
    (h : GadgetOK Q D ae g) (hf : GadgetFrz q Q D ae Q g) :
    GadgetKC iqInlinedLit q ae (KC q Q D) g :=
  kc_special q Q D ae hg h
    (fun d hd R hR env off hp ↦ FrzL.ctl env off R (hf d hd R hR env off hp))

variable (hlt : q < Q) (hQD : Q ≤ D)

include hlt hQD in
theorem all_kc : ∀ g ∈ iqInlinedLit.map (·.name), GadgetKC iqInlinedLit q ae (KC q Q D) g := by
  have hqD : q ≤ D := le_trans (le_of_lt hlt) hQD
  rw [show iqInlinedLit.map (·.name) =
    ["gidneyAddNoCarry", "gidneyForward", "gidneyForwardProp", "gidneyFirst", "gidneyInterior",
      "gidneyLast", "finalCxCascade", "gidneyMeasInteriorRev", "gidneyMeasFirstRev",
      "iqXorConst", "iqCxConst", "iqAddCarry", "iqAndRelease", "iqCmpReverse", "iqMbuLT",
      "iqModAdd", "iqModCompl", "iqModSub", "iqTopEqLow", "iqAndLadder", "iqAndLadderRelease",
      "iqModNeg", "iqSquareStep", "iqSquareUnstep", "iqSquare", "iqSquareInv", "iqComplC",
      "iqLocalAdd", "iqWrapAdd", "iqModAddAt", "iqModComplAt", "iqModSubAt", "iqTopEqLowAt",
      "iqAndLadderAt", "iqAndLadderReleaseAt", "iqModNegAt", "iqLocalSub", "iqWrapSub",
      "iqAddBDigit", "iqAddBPlus", "iqAddBMinus", "iqAddCDigit", "iqHsDigit", "iqGDigit",
      "iqHsCompute", "iqHsUncompute", "iqGCompute", "iqGUncompute", "iqAddCMinus", "iqSqLow",
      "iqSqHigh", "iqSqCross", "iqSquareSub", "iqCswap", "iqCmpAnd", "iqCompress6",
      "iqDecompress6", "iqGcdStep", "iqGcdUnstep", "iqGcdStore", "iqGcdFetch", "iqGcdGroup",
      "iqGcdUngroup", "iqGcdRecord", "iqGcdUnrecord", "iqHalveMod", "iqDoubleMod", "iqZeroPSwap",
      "iqGcdDivAdd", "iqGcdDivStep", "iqGcdMulStep", "iqGcdDiv", "iqGcdMul", "iqQrom2",
      "iqQrom1", "iqXClear", "iqPfStep", "iqPfFinish", "iqAddMask", "iqAffineAdd"]
      from inlined_names]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_default q Q D ae (by decide) (ok_xorConst q D ae hqD) (ok_xorConst Q D ae hQD)
      (frz_xorConst q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_cxConst q D ae hqD) (ok_cxConst Q D ae hQD)
      (frz_cxConst q Q D ae hlt),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_default q Q D ae (by decide) (ok_squareStep q D ae hqD) (ok_squareStep Q D ae hQD)
      (frz_squareStep q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_squareUnstep q D ae hqD) (ok_squareUnstep Q D ae hQD)
      (frz_squareUnstep q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_square q D ae hqD) (ok_square Q D ae hQD)
      (frz_square q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_squareInv q D ae hqD) (ok_squareInv Q D ae hQD)
      (frz_squareInv q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_complC q D ae hqD) (ok_complC Q D ae hQD)
      (frz_complC q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_localAdd q D ae hqD) (ok_localAdd Q D ae hQD)
      (frz_localAdd q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_wrapAdd q D ae hqD) (ok_wrapAdd Q D ae hQD)
      (frz_wrapAdd q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_modAddAt q D ae hqD) (ok_modAddAt Q D ae hQD)
      (frz_modAddAt q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_modComplAt q D ae hqD) (ok_modComplAt Q D ae hQD)
      (frz_modComplAt q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_modSubAt q D ae hqD) (ok_modSubAt Q D ae hQD)
      (frz_modSubAt q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_topEqLowAt q D ae hqD) (ok_topEqLowAt Q D ae hQD)
      (frz_topEqLowAt q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_andLadderAt q D ae hqD) (ok_andLadderAt Q D ae hQD)
      (frz_andLadderAt q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_andLadderReleaseAt q D ae hqD)
      (ok_andLadderReleaseAt Q D ae hQD) (frz_andLadderReleaseAt q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_modNegAt q D ae hqD) (ok_modNegAt Q D ae hQD)
      (frz_modNegAt q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_localSub q D ae hqD) (ok_localSub Q D ae hQD)
      (frz_localSub q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_wrapSub q D ae hqD) (ok_wrapSub Q D ae hQD)
      (frz_wrapSub q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_addBDigit q D ae hqD) (ok_addBDigit Q D ae hQD)
      (frz_addBDigit q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_addBPlus q D ae hqD) (ok_addBPlus Q D ae hQD)
      (frz_addBPlus q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_addBMinus q D ae hqD) (ok_addBMinus Q D ae hQD)
      (frz_addBMinus q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_addCDigit q D ae hqD) (ok_addCDigit Q D ae hQD)
      (frz_addCDigit q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_hsDigit q D ae hqD) (ok_hsDigit Q D ae hQD)
      (frz_hsDigit q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gDigit q D ae hqD) (ok_gDigit Q D ae hQD)
      (frz_gDigit q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_hsCompute q D ae hqD) (ok_hsCompute Q D ae hQD)
      (frz_hsCompute q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_hsUncompute q D ae hqD) (ok_hsUncompute Q D ae hQD)
      (frz_hsUncompute q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gCompute q D ae hqD) (ok_gCompute Q D ae hQD)
      (frz_gCompute q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gUncompute q D ae hqD) (ok_gUncompute Q D ae hQD)
      (frz_gUncompute q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_addCMinus q D ae hqD) (ok_addCMinus Q D ae hQD)
      (frz_addCMinus q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_sqLow q D ae hqD) (ok_sqLow Q D ae hQD)
      (frz_sqLow q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_sqHigh q D ae hqD) (ok_sqHigh Q D ae hQD)
      (frz_sqHigh q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_sqCross q D ae hqD) (ok_sqCross Q D ae hQD)
      (frz_sqCross q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_squareSub q D ae hqD) (ok_squareSub Q D ae hQD)
      (frz_squareSub q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_cswap q D ae hqD) (ok_cswap Q D ae hQD)
      (frz_cswap q Q D ae hlt),
    kc_unused q Q D ae (by decide) (fun _ _ h ↦ h),
    kc_default q Q D ae (by decide) (ok_compress6 q D ae hqD) (ok_compress6 Q D ae hQD)
      (frz_compress6 q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_decompress6 q D ae hqD) (ok_decompress6 Q D ae hQD)
      (frz_decompress6 q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gcdStep q D ae hqD) (ok_gcdStep Q D ae hQD)
      (frz_gcdStep q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gcdUnstep q D ae hqD) (ok_gcdUnstep Q D ae hQD)
      (frz_gcdUnstep q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gcdStore q D ae hqD) (ok_gcdStore Q D ae hQD)
      (frz_gcdStore q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gcdFetch q D ae hqD) (ok_gcdFetch Q D ae hQD)
      (frz_gcdFetch q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gcdGroup q D ae hqD) (ok_gcdGroup Q D ae hQD)
      (frz_gcdGroup q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gcdUngroup q D ae hqD) (ok_gcdUngroup Q D ae hQD)
      (frz_gcdUngroup q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gcdRecord q D ae hqD) (ok_gcdRecord Q D ae hQD)
      (frz_gcdRecord q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gcdUnrecord q D ae hqD) (ok_gcdUnrecord Q D ae hQD)
      (frz_gcdUnrecord q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_halveMod q D ae hqD) (ok_halveMod Q D ae hQD)
      (frz_halveMod q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_doubleMod q D ae hqD) (ok_doubleMod Q D ae hQD)
      (frz_doubleMod q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_zeroPSwap q D ae hqD) (ok_zeroPSwap Q D ae hQD)
      (frz_zeroPSwap q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gcdDivAdd q D ae hqD) (ok_gcdDivAdd Q D ae hQD)
      (frz_gcdDivAdd q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gcdDivStep q D ae hqD) (ok_gcdDivStep Q D ae hQD)
      (frz_gcdDivStep q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gcdMulStep q D ae hqD) (ok_gcdMulStep Q D ae hQD)
      (frz_gcdMulStep q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gcdDiv q D ae hqD) (ok_gcdDiv Q D ae hQD)
      (frz_gcdDiv q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_gcdMul q D ae hqD) (ok_gcdMul Q D ae hQD)
      (frz_gcdMul q Q D ae hlt),
    kc_special_frz q Q D ae (by decide) (ok_qrom2 Q D ae hQD) (frz_qrom2 q Q D ae hlt),
    kc_special_frz q Q D ae (by decide) (ok_qrom1 Q D ae hQD) (frz_qrom1 q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_xClear q D ae) (ok_xClear Q D ae) (frz_xClear q Q D ae hlt),
    kc_special_frz q Q D ae (by decide) (ok_pfStep Q D ae hQD) (frz_pfStep q Q D ae hlt),
    kc_special_frz q Q D ae (by decide) (ok_pfFinish Q D ae hQD) (frz_pfFinish q Q D ae hlt),
    kc_default q Q D ae (by decide) (ok_addMask q D ae hqD) (ok_addMask Q D ae hQD)
      (frz_addMask q Q D ae hlt),
    kc_special q Q D ae (by decide) (ok_affineAdd Q D ae hQD) (ctl_affineAdd q Q D ae hlt)⟩

include hlt hQD in
/-- **The inlined IonQ library meets its control contracts**, for every wire `q` below the
quantum width. -/
theorem libKC : LibKC iqInlinedLit q ae (KC q Q D) :=
  libKC_of_names (all_kc q Q D ae hlt hQD)

#verify_clean kc_default
#verify_clean kc_special
#verify_clean all_kc
#verify_clean libKC

end FormalRV.Audit.IonQ.Compilation.Control
