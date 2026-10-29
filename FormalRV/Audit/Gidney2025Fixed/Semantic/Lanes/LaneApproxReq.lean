import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LanePrimesRow
import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ApproxRow

/-!
# The lane approximate modular exponentiation's spec row, as parsed

`gApproxModexpL` is Gidney2025's `gApproxModexp` with the lane prime loop: its `assumes` and
`ensures` writers (`aInL`, `aOutL`) are Gidney2025's with the lanes' extra registers clean,
`[dlogBase + 3(D+2), accBase)` and `[accBase + 3(f+2), resBase)`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open OnePrimeFramed (e3D e3f2 e3f1 eM zs clr clr3 cwE conj holds_conj pW)
open PrimesFramed (e3mb holds_of_conjs nconj cw_at)
open ApproxFramed (cwaE aIdx normE cwa_value)
open ResourceProof (gDefs)
open HoareTailRow (tailWidth)

qparmspec_def arowL from
  "FormalRV/Audit/Gidney2025Fixed/Gidney2025FixedLanes.prog" for "gApproxModexpL"

/-- the `assumes` writer: Gidney2025's, with the lanes' extra registers clean -/
def aInL : Writer :=
  ((((((((((((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "expBase"))).tensor
    (.ketE (.var "y") (.range .q (.var "expBase") eM))).tensor
    (zs eM (.var "dlogBase"))).tensor
    (clr3 (.var "dlogBase") e3D)).tensor
    (clr3 (.add (.var "dlogBase") (.lit 1)) (.add e3D (.lit 1)))).tensor
    (clr3 (.add (.var "dlogBase") (.lit 2)) (.add e3D (.lit 2)))).tensor
    (clr e3D (.var "accBase"))).tensor
    (clr3 (.var "accBase") e3f2)).tensor
    (clr3 (.add (.var "accBase") (.lit 1)) (.add e3mb (.lit 1)))).tensor
    (clr3 (.add e3mb (.lit 1)) (.add e3f2 (.lit 1)))).tensor
    (clr3 (.add (.var "accBase") (.lit 2)) (.add e3f2 (.lit 2)))).tensor
    (clr e3f2 (.var "resBase"))).tensor
    (clr (.var "resBase") (.var "helpBase"))).tensor
    (clr (.var "helpBase") (.var "addrBase"))).tensor
    (clr (.var "addrBase") (.var "ppBase"))).tensor
    (clr (.var "ppBase") (.var "top"))).tensor
    (zs (.var "top") (.var "cb"))).tensor
    (clr (.var "cb") (.add (.var "cb") cwaE))).tensor
    (zs (.add (.var "cb") cwaE) (.var "recBase"))).tensor
    (clr (.var "recBase") (.var "recTop"))).tensor
    (zs (.var "recTop") (.var "dim"))

/-- the `ensures` writer: Gidney2025's, with the lanes' extra registers clean -/
def aOutL : Writer :=
  ((((((((((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "expBase"))).tensor
    (.ketE (.var "y") (.range .q (.var "expBase") eM))).tensor
    (zs eM (.var "dlogBase"))).tensor
    (clr3 (.var "dlogBase") e3D)).tensor
    (clr3 (.add (.var "dlogBase") (.lit 1)) (.add e3D (.lit 1)))).tensor
    (clr3 (.add (.var "dlogBase") (.lit 2)) (.add e3D (.lit 2)))).tensor
    (clr e3D (.var "accBase"))).tensor
    (clr3 (.var "accBase") e3f2)).tensor
    (.ketE (.mod (.add (.var "s") (.app "approxResidue" [.var "P", .var "y"])) (.var "trunc"))
      (.strided .q (.add (.var "accBase") (.lit 1)) (.add e3f1 (.lit 1)) (.lit 3)))).tensor
    (.ketConst false (.one .q (.add e3f1 (.lit 1))))).tensor
    (clr3 (.add (.var "accBase") (.lit 2)) (.add e3f2 (.lit 2)))).tensor
    (clr e3f2 (.var "resBase"))).tensor
    (clr (.var "resBase") (.var "helpBase"))).tensor
    (clr (.var "helpBase") (.var "addrBase"))).tensor
    (clr (.var "addrBase") (.var "ppBase"))).tensor
    (clr (.var "ppBase") (.var "top"))).tensor
    (zs (.var "top") (.var "cb"))).tensor
    (zs (.add (.var "cb") cwaE) (.var "recBase"))).tensor
    (zs (.var "recTop") (.var "dim"))

def famInL : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim")) (.sum "y" (.pow (.lit 2) (.var "m"))
    (.smul (.amp "α" aIdx) (.w aInL)))

def famOutL : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim")) (.sum "y" (.pow (.lit 2) (.var "m"))
    (.sum "s" (.pow (.lit 2) (.var "maskBits")) (.smul (.mul (.amp "α" aIdx) normE) (.w aOutL))))

theorem arowL_binders : arowL.binders = [("α", none)] := rfl
theorem arowL_given : arowL.given = none := rfl
theorem arowL_assumes : arowL.assumes = some { ket := famInL } := rfl
theorem arowL_ensures : arowL.ensures = some { ket := famOutL } := rfl
theorem aInL_basis : isBasisWriter aInL = true := rfl
theorem aOutL_basis : isBasisWriter aOutL = true := rfl

section req
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c arowL.requires)
include hFL hu hr

/-- the lane prime loop's `requires`, from the row's -/
theorem a_prowL : SProp'.holds gDefs FL c prowL.requires := by
  have VC (s : String) := valN_var gDefs FL c s (u s) (hu s)
  have L (n : Nat) := evalF_lit_any gDefs FL c n
  have p4 : 2 ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "D") (holds_conj _ _ _ 4 _ hr)
  have p10 : u "cl" ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (VC "cl") (VC "D")
    (holds_conj _ _ _ 10 _ hr)
  have p13 : 2 ≤ u "W3a" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "W3a") (holds_conj _ _ _ 13 _ hr)
  have p38 : u "cb" + (u "P" * pW u + tailWidth u) ≤ u "recBase" := by
    obtain ⟨G, hG⟩ : ∃ G, FL = G + 2 := ⟨FL - 2, by omega⟩
    subst hG
    exact le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "cb")
      (cwa_value G c u hu (.var "P") (u "P") (valN_var _ _ _ _ _ (hu "P")) p4 p10 p13))
      (VC "recBase") (holds_conj _ _ _ 38 _ hr)
  have n48 : SProp'.holds gDefs FL c (conj 48 prowL.requires) :=
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "cb")
      (cw_at FL (by omega) c u hu p4 p10 p13 (.var "P") (u "P") (valN_var _ _ _ _ _ (hu "P"))))
      (VC "recBase") (by omega)
  refine holds_of_conjs _ _ _ _ (fun j hj ↦ ?_)
  rw [show nconj prowL.requires = 61 from rfl] at hj
  interval_cases j
  · rw [show conj 0 prowL.requires = conj 2 arowL.requires from rfl]
    exact holds_conj _ _ _ 2 _ hr
  · rw [show conj 1 prowL.requires = conj 3 arowL.requires from rfl]
    exact holds_conj _ _ _ 3 _ hr
  · rw [show conj 2 prowL.requires = conj 4 arowL.requires from rfl]
    exact holds_conj _ _ _ 4 _ hr
  · rw [show conj 3 prowL.requires = conj 5 arowL.requires from rfl]
    exact holds_conj _ _ _ 5 _ hr
  · rw [show conj 4 prowL.requires = conj 6 arowL.requires from rfl]
    exact holds_conj _ _ _ 6 _ hr
  · rw [show conj 5 prowL.requires = conj 7 arowL.requires from rfl]
    exact holds_conj _ _ _ 7 _ hr
  · rw [show conj 6 prowL.requires = conj 8 arowL.requires from rfl]
    exact holds_conj _ _ _ 8 _ hr
  · rw [show conj 7 prowL.requires = conj 9 arowL.requires from rfl]
    exact holds_conj _ _ _ 9 _ hr
  · rw [show conj 8 prowL.requires = conj 10 arowL.requires from rfl]
    exact holds_conj _ _ _ 10 _ hr
  · rw [show conj 9 prowL.requires = conj 11 arowL.requires from rfl]
    exact holds_conj _ _ _ 11 _ hr
  · rw [show conj 10 prowL.requires = conj 12 arowL.requires from rfl]
    exact holds_conj _ _ _ 12 _ hr
  · rw [show conj 11 prowL.requires = conj 13 arowL.requires from rfl]
    exact holds_conj _ _ _ 13 _ hr
  · rw [show conj 12 prowL.requires = conj 14 arowL.requires from rfl]
    exact holds_conj _ _ _ 14 _ hr
  · rw [show conj 13 prowL.requires = conj 15 arowL.requires from rfl]
    exact holds_conj _ _ _ 15 _ hr
  · rw [show conj 14 prowL.requires = conj 16 arowL.requires from rfl]
    exact holds_conj _ _ _ 16 _ hr
  · rw [show conj 15 prowL.requires = conj 17 arowL.requires from rfl]
    exact holds_conj _ _ _ 17 _ hr
  · rw [show conj 16 prowL.requires = conj 18 arowL.requires from rfl]
    exact holds_conj _ _ _ 18 _ hr
  · rw [show conj 17 prowL.requires = conj 19 arowL.requires from rfl]
    exact holds_conj _ _ _ 19 _ hr
  · rw [show conj 18 prowL.requires = conj 20 arowL.requires from rfl]
    exact holds_conj _ _ _ 20 _ hr
  · rw [show conj 19 prowL.requires = conj 21 arowL.requires from rfl]
    exact holds_conj _ _ _ 21 _ hr
  · rw [show conj 20 prowL.requires = conj 22 arowL.requires from rfl]
    exact holds_conj _ _ _ 22 _ hr
  · rw [show conj 21 prowL.requires = conj 0 arowL.requires from rfl]
    exact holds_conj _ _ _ 0 _ hr
  · rw [show conj 22 prowL.requires = conj 1 arowL.requires from rfl]
    exact holds_conj _ _ _ 1 _ hr
  · rw [show conj 23 prowL.requires = conj 23 arowL.requires from rfl]
    exact holds_conj _ _ _ 23 _ hr
  · rw [show conj 24 prowL.requires = conj 24 arowL.requires from rfl]
    exact holds_conj _ _ _ 24 _ hr
  · rw [show conj 25 prowL.requires = conj 39 arowL.requires from rfl]
    exact holds_conj _ _ _ 39 _ hr
  · rw [show conj 26 prowL.requires = conj 40 arowL.requires from rfl]
    exact holds_conj _ _ _ 40 _ hr
  · rw [show conj 27 prowL.requires = conj 41 arowL.requires from rfl]
    exact holds_conj _ _ _ 41 _ hr
  · rw [show conj 28 prowL.requires = conj 42 arowL.requires from rfl]
    exact holds_conj _ _ _ 42 _ hr
  · rw [show conj 29 prowL.requires = conj 43 arowL.requires from rfl]
    exact holds_conj _ _ _ 43 _ hr
  · rw [show conj 30 prowL.requires = conj 44 arowL.requires from rfl]
    exact holds_conj _ _ _ 44 _ hr
  · rw [show conj 31 prowL.requires = conj 45 arowL.requires from rfl]
    exact holds_conj _ _ _ 45 _ hr
  · rw [show conj 32 prowL.requires = conj 46 arowL.requires from rfl]
    exact holds_conj _ _ _ 46 _ hr
  · rw [show conj 33 prowL.requires = conj 47 arowL.requires from rfl]
    exact holds_conj _ _ _ 47 _ hr
  · rw [show conj 34 prowL.requires = conj 48 arowL.requires from rfl]
    exact holds_conj _ _ _ 48 _ hr
  · rw [show conj 35 prowL.requires = conj 25 arowL.requires from rfl]
    exact holds_conj _ _ _ 25 _ hr
  · rw [show conj 36 prowL.requires = conj 26 arowL.requires from rfl]
    exact holds_conj _ _ _ 26 _ hr
  · rw [show conj 37 prowL.requires = conj 27 arowL.requires from rfl]
    exact holds_conj _ _ _ 27 _ hr
  · rw [show conj 38 prowL.requires = conj 28 arowL.requires from rfl]
    exact holds_conj _ _ _ 28 _ hr
  · rw [show conj 39 prowL.requires = conj 29 arowL.requires from rfl]
    exact holds_conj _ _ _ 29 _ hr
  · rw [show conj 40 prowL.requires = conj 30 arowL.requires from rfl]
    exact holds_conj _ _ _ 30 _ hr
  · rw [show conj 41 prowL.requires = conj 31 arowL.requires from rfl]
    exact holds_conj _ _ _ 31 _ hr
  · rw [show conj 42 prowL.requires = conj 32 arowL.requires from rfl]
    exact holds_conj _ _ _ 32 _ hr
  · rw [show conj 43 prowL.requires = conj 33 arowL.requires from rfl]
    exact holds_conj _ _ _ 33 _ hr
  · rw [show conj 44 prowL.requires = conj 34 arowL.requires from rfl]
    exact holds_conj _ _ _ 34 _ hr
  · rw [show conj 45 prowL.requires = conj 35 arowL.requires from rfl]
    exact holds_conj _ _ _ 35 _ hr
  · rw [show conj 46 prowL.requires = conj 36 arowL.requires from rfl]
    exact holds_conj _ _ _ 36 _ hr
  · rw [show conj 47 prowL.requires = conj 37 arowL.requires from rfl]
    exact holds_conj _ _ _ 37 _ hr
  · exact n48
  · rw [show conj 49 prowL.requires = conj 49 arowL.requires from rfl]
    exact holds_conj _ _ _ 49 _ hr
  · rw [show conj 50 prowL.requires = conj 50 arowL.requires from rfl]
    exact holds_conj _ _ _ 50 _ hr
  · rw [show conj 51 prowL.requires = conj 51 arowL.requires from rfl]
    exact holds_conj _ _ _ 51 _ hr
  · rw [show conj 52 prowL.requires = conj 52 arowL.requires from rfl]
    exact holds_conj _ _ _ 52 _ hr
  · rw [show conj 53 prowL.requires = conj 53 arowL.requires from rfl]
    exact holds_conj _ _ _ 53 _ hr
  · rw [show conj 54 prowL.requires = conj 54 arowL.requires from rfl]
    exact holds_conj _ _ _ 54 _ hr
  · rw [show conj 55 prowL.requires = conj 55 arowL.requires from rfl]
    exact holds_conj _ _ _ 55 _ hr
  · rw [show conj 56 prowL.requires = conj 57 arowL.requires from rfl]
    exact holds_conj _ _ _ 57 _ hr
  · rw [show conj 57 prowL.requires = conj 58 arowL.requires from rfl]
    exact holds_conj _ _ _ 58 _ hr
  · rw [show conj 58 prowL.requires = conj 59 arowL.requires from rfl]
    exact holds_conj _ _ _ 59 _ hr
  · rw [show conj 59 prowL.requires = conj 60 arowL.requires from rfl]
    exact holds_conj _ _ _ 60 _ hr
  · rw [show conj 60 prowL.requires = conj 61 arowL.requires from rfl]
    exact holds_conj _ _ _ 61 _ hr

end req

#verify_clean a_prowL

end FormalRV.Audit.Gidney2025Fixed.Lanes
