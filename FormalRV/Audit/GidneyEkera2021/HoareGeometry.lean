import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.QParamMeaning
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct

/-!
Geometry obligations for the actual GE program and its segmented QROM contract.
These source pins reject the former contiguous-layout interpretation. The arithmetic
lemmas justify the caller's segmented target bounds independently of any channel claim.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FormalRV.Audit.GidneyEkera2021.HoareGeometry

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupPosDistinct

qparmspec_def draftTop from "FormalRV/Audit/GidneyEkera2021/60_GE2021.draft_critiqr.prog"
  for "ge2021Ideal"
qparmspec_def draftQROM from "FormalRV/Audit/GidneyEkera2021/60_GE2021.draft_critiqr.prog"
  for "unaryQROMSegCoh"
qparmspec_def draftUnlookup from "FormalRV/Audit/GidneyEkera2021/60_GE2021.draft_critiqr.prog"
  for "ge2021Unlookup"
qparmspec_def draftLookupAdd from "FormalRV/Audit/GidneyEkera2021/60_GE2021.draft_critiqr.prog"
  for "gLaRunwayAt"

def runwayGeometry : SProp' :=
  .and (.cmp .le (.var "gSep") (.var "pieceLen"))
    (.and (.cmp .lt (.lit 0) (.var "W"))
      (.cmp .le (.var "W") ((SExpr.var "gSep").mul
        (.app "pieceCount" [.var "bits", .var "gSep"]))))

theorem top_requires_runway_geometry (de : DefEnv) (fuel : Nat) (c : Ctx)
    (h : SProp'.holds de fuel c draftTop.requires) :
    SProp'.holds de fuel c runwayGeometry := by
  unfold draftTop at h
  simp only [SProp'.holds, runwayGeometry] at h ⊢
  tauto

/-- The repaired target writer uses the physical segmented word over its whole region. -/
theorem qrom_assumes_segmented_word :
    draftQROM.assumes = some { ket := (
      .sum "k" ((SExpr.lit 2).pow (.var "d"))
        (.smul (.amp "α" (.var "k")) (.w
          (.tensor
            (.tensor
              (.tensor
                (.ketE (.var "k") (.range .q (.var "addrBase")
                  ((SExpr.var "addrBase").add (.var "d"))))
                (.ketE (.app "segWord" [.var "W", .var "y", .var "posStride",
                    .var "segLen", .var "segStride"])
                  (.range .q (.var "posBase") ((SExpr.var "posBase").add
                    (.app "segExtent" [.var "W", .var "posStride", .var "segLen",
                      .var "segStride"])))))
              (.ketConst false (.range .q (.var "ancBase")
                ((SExpr.var "ancBase").add (.var "d")))))
            (.ketE (.var "u") (.one .q (.var "ctrl"))))))) } := rfl

/-- At the actual caller, target bit `i` is inside the declared runway register. -/
theorem runway_target_lt (runBase pieces pieceLen gSep i : Nat)
    (hsep : 0 < gSep) (hpiece : gSep ≤ pieceLen) (hi : i < pieces * gSep) :
    segPos (runBase + pieces * pieceLen) (pieceLen + 1) 1 gSep i <
      runBase + pieces * (2 * pieceLen + 1) := by
  have hdiv : i / gSep < pieces := (Nat.div_lt_iff_lt_mul hsep).mpr hi
  have hmod := Nat.mod_lt i hsep
  have hmul := Nat.mul_le_mul_left (pieceLen + 1) (Nat.succ_le_of_lt hdiv)
  simp only [segPos, Nat.one_mul]
  nlinarith

/-- The previous QROM ordering requirement contradicted its caller's layout. -/
theorem previous_order_rejects_caller (runBase pieces pieceLen addrBase ancBase w : Nat)
    (hw : 0 < w)
    (hrun : runBase + pieces * (2 * pieceLen + 1) ≤ addrBase)
    (hanc : addrBase + w ≤ ancBase) :
    ¬ ancBase + w ≤ runBase + pieces * pieceLen := by
  have : pieces * pieceLen ≤ pieces * (2 * pieceLen + 1) :=
    Nat.mul_le_mul_left pieces (by omega)
  omega

/-- Crossing one runway segment necessarily differs from the former contiguous writer. -/
theorem previous_linear_target_rejects_gap (posBase pieceLen gSep : Nat)
    (hsep : 0 < gSep) (hpiece : gSep ≤ pieceLen) :
    segPos posBase (pieceLen + 1) 1 gSep gSep ≠ posBase + gSep := by
  simp only [segPos, Nat.div_self hsep, Nat.mod_self,
    Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  omega

/-- The already-repaired standalone unlookup excludes the invalid zero low half-width. -/
theorem unlookup_requires_positive_low_half (de : DefEnv) (fuel : Nat) (c : Ctx)
    (w : Nat) (hw : c.lookupVar "w" = (w : ℂ))
    (h : SProp'.holds de fuel c draftUnlookup.requires) : 0 < w / 2 := by
  have hwidth : SProp'.holds de fuel c (.cmp .lt (.lit 1) (.var "w")) := by
    unfold draftUnlookup at h
    simp only [SProp'.holds] at h ⊢
    tauto
  norm_num [SProp'.holds, CmpOp.rel, SExpr.evalF, hw, toI] at hwidth
  omega

/-- Its standalone caller carries the same width requirement in the checked source. -/
theorem lookupAdd_requires_positive_low_half (de : DefEnv) (fuel : Nat) (c : Ctx)
    (w : Nat) (hw : c.lookupVar "w" = (w : ℂ))
    (h : SProp'.holds de fuel c draftLookupAdd.requires) : 0 < w / 2 := by
  have hwidth : SProp'.holds de fuel c (.cmp .lt (.lit 1) (.var "w")) := by
    unfold draftLookupAdd at h
    simp only [SProp'.holds] at h ⊢
    tauto
  norm_num [SProp'.holds, CmpOp.rel, SExpr.evalF, hw, toI] at hwidth
  omega

#verify_clean top_requires_runway_geometry
#verify_clean qrom_assumes_segmented_word
#verify_clean runway_target_lt
#verify_clean previous_order_rejects_caller
#verify_clean previous_linear_target_rejects_gap
#verify_clean unlookup_requires_positive_low_half
#verify_clean lookupAdd_requires_positive_low_half

end FormalRV.Audit.GidneyEkera2021.HoareGeometry
