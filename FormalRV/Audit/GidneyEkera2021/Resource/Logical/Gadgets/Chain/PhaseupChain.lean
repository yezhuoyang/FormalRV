import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops
import FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Chain

/-!
# Resource column of the unlookup's phase-up

The printed cost of `powerProductRelease` and of `ge2021UnlookPhaseup`, a chain of five calls,
proved equal to the cost of the parsed gadgets, with concrete examples and negative controls.
`Chain` continues with the lookup-addition and the passes built from it.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

open FormalRV.Audit.SharedGadgets.ResourceProof
open FormalRV.QParamSpec
open FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Binding
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)

/-! Shared width evaluation for gadget assertions and program resource formulas. -/

theorem regWidth_value_gen (F : Nat) (c : Ctx) (BE GE PE : SExpr) (b g p : Nat)
    (hbg : 1 ≤ b + g)
    (hB : ∀ f, SExpr.evalF geDefs f c BE = ((b : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c GE = ((g : ℕ) : ℂ))
    (hP : ∀ f, SExpr.evalF geDefs f c PE = ((p : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "regWidth" [BE, GE, PE])
      = ((regWidthN b g p : ℕ) : ℂ) := by
  simp only [regWidthN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app3_unfold "regWidth" "bits" "gSep" "pieceLen" _ regWidth_lookup (F + 2) c BE GE PE,
      hB (F + 2), hG (F + 2), hP (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ))
                      :: ("pieceLen", ((p : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "pieceLen" = ((p : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hright : SExpr.evalF geDefs (F + 2) c1 (.add (.var "pieceLen") (.lit 1))
      = ((p + 1 : ℕ) : ℂ) :=
    evalF_add_nat geDefs (F + 2) c1 _ _ p 1 (by rw [evalF_var_any]; exact l3)
      (evalF_lit_any geDefs (F + 2) c1 1)
  have hpc : SExpr.evalF geDefs (F + 2) c1 (.app "pieceCount" [.var "bits", .var "gSep"])
      = (((b + g - 1) / g : ℕ) : ℂ) := by
    rw [show F + 2 = (F + 1) + 1 from rfl,
        evalF_app2_unfold "pieceCount" "bits" "gSep" _ pieceCount_lookup (F + 1) c1
          (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, l1, l2]
    set c2 : Ctx :=
      { c1 with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ)) :: c1.vars } with hc2
    have m1 : c2.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    have m2 : c2.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    rw [show F + 1 = F + 1 from rfl,
        evalF_app2_unfold "ceilDiv" "x" "y" _ ceilDiv_lookup F c2 (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, m1, m2]
    set c3 : Ctx :=
      { c2 with vars := ("x", ((b : ℕ) : ℂ)) :: ("y", ((g : ℕ) : ℂ)) :: c2.vars } with hc3
    have n1 : c3.lookupVar "x" = ((b : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    have n2 : c3.lookupVar "y" = ((g : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    exact evalF_fdiv_nat geDefs F c3 _ _ (b + g - 1) g
      (evalF_sub_nat geDefs F c3 _ _ (b + g) 1 hbg
        (evalF_add_nat geDefs F c3 _ _ b g
          (by rw [evalF_var_any]; exact n1) (by rw [evalF_var_any]; exact n2))
        (evalF_lit_any geDefs F c3 1))
      (by rw [evalF_var_any]; exact n2)
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ ((b + g - 1) / g) (p + 1) hpc hright

/-! ### §19a The context — `W`, `w`, `tOff` -/

noncomputable def geCtxU (dim Wv wv tOffv : Nat) : Ctx :=
  ctxOf geTopReq dim [("W", Wv), ("w", wv), ("tOff", tOffv)]

theorem geCtxU_vars (dim Wv wv tOffv : Nat) :
    (geCtxU dim Wv wv tOffv).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("W", ((Wv : ℕ) : ℂ)), ("w", ((wv : ℕ) : ℂ)),
       ("tOff", ((tOffv : ℕ) : ℂ))] := rfl

theorem lookU_W (dim Wv wv tOffv : Nat) :
    (geCtxU dim Wv wv tOffv).lookupVar "W" = ((Wv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxU_vars]

theorem lookU_w (dim Wv wv tOffv : Nat) :
    (geCtxU dim Wv wv tOffv).lookupVar "w" = ((wv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxU_vars]

/-! ### §19b The `Ctx`-general value lemmas — §12's two, and the four the halves reach -/

theorem halfLo_lookup :
    geDefs.find? (fun p => p.1 == "halfLo")
      = some ("halfLo", { params := ["w"], body := SExpr.fdiv (.var "w") (.lit 2) }) := rfl

theorem halfHi_lookup :
    geDefs.find? (fun p => p.1 == "halfHi")
      = some ("halfHi",
              { params := ["w"],
                body := SExpr.sub (.var "w") (.fdiv (.var "w") (.lit 2)) }) := rfl

theorem cliffPPRelease_lookup :
    geDefs.find? (fun p => p.1 == "cliffPPRelease")
      = some ("cliffPPRelease",
              { params := ["k"],
                body := SExpr.add (.add (.mul (.lit 5) (.app "toffPP" [.var "k"])) (.var "k"))
                                  (.lit 1) }) := rfl

theorem measPPRelease_lookup :
    geDefs.find? (fun p => p.1 == "measPPRelease")
      = some ("measPPRelease",
              { params := ["k"], body := SExpr.app "toffPP" [.var "k"] }) := rfl

theorem toffPhaseup_lookup :
    geDefs.find? (fun p => p.1 == "toffPhaseup")
      = some ("toffPhaseup",
              { params := ["w"],
                body := SExpr.add (.app "toffPP" [.app "halfLo" [.var "w"]])
                                  (.app "toffPP" [.app "halfHi" [.var "w"]]) }) := rfl

theorem czUnlookup_lookup :
    geDefs.find? (fun p => p.1 == "czUnlookup")
      = some ("czUnlookup",
              { params := ["W", "w", "tOff"],
                body := SExpr.mul (.pow (.lit 2) (.app "halfLo" [.var "w"]))
                          (.pow (.lit 2) (.app "halfHi" [.var "w"])) }) := rfl

theorem cliffUnlookup_lookup :
    geDefs.find? (fun p => p.1 == "cliffUnlookup")
      = some ("cliffUnlookup",
              { params := ["W", "w", "tOff"],
                body :=
                  SExpr.add
                    (.add
                      (.add
                        (.add
                          (.add (.mul (.lit 2) (.var "W"))
                                (.app "cliffPP" [.app "halfLo" [.var "w"]]))
                          (.app "cliffPP" [.app "halfHi" [.var "w"]]))
                        (.app "cliffPPRelease" [.app "halfLo" [.var "w"]]))
                      (.app "cliffPPRelease" [.app "halfHi" [.var "w"]]))
                    (.mul (.lit 3)
                      (.app "czUnlookup" [.var "W", .var "w", .var "tOff"])) }) := rfl

theorem measUnlookup_lookup :
    geDefs.find? (fun p => p.1 == "measUnlookup")
      = some ("measUnlookup",
              { params := ["W", "w"],
                body := SExpr.add
                          (.add (.var "W") (.app "measPPRelease" [.app "halfLo" [.var "w"]]))
                          (.app "measPPRelease" [.app "halfHi" [.var "w"]]) }) := rfl

/-- `2 ^ A` at an arbitrary exponent expression — `evalF_pow_two_var` only sees a `.var`, and
    `czUnlookup` raises `2` to an `.app`. -/
private theorem evalF_pow_two_gen (F : Nat) (c : Ctx) (A : SExpr) (e : Nat)
    (hA : SExpr.evalF geDefs F c A = ((e : ℕ) : ℂ)) :
    SExpr.evalF geDefs F c (.pow (.lit 2) A) = ((2 ^ e : ℕ) : ℂ) := by
  rw [evalF_pow_any, evalF_lit_any, hA, toI_natCast, zpow_natCast]
  push_cast; ring

theorem halfLo_value (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : SExpr.evalF geDefs F c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "halfLo" [A]) = ((wv / 2 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "halfLo" "w" _ halfLo_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_fdiv_nat geDefs F c1 _ _ wv 2 (by rw [evalF_var_any]; exact l1)
    (evalF_lit_any geDefs F c1 2)

theorem halfHi_value (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : SExpr.evalF geDefs F c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "halfHi" [A]) = ((wv - wv / 2 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "halfHi" "w" _ halfHi_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat geDefs F c1 _ _ wv (wv / 2) (Nat.div_le_self wv 2)
    (by rw [evalF_var_any]; exact l1)
    (evalF_fdiv_nat geDefs F c1 _ _ wv 2 (by rw [evalF_var_any]; exact l1)
      (evalF_lit_any geDefs F c1 2))

/-- §12's `toffPP_value`, `Ctx`-general and at an arbitrary argument.  Carries no hypothesis on
`kv`: `kv + 1 ≤ 2 ^ kv` holds at `0` too. -/
theorem toffPP_value_gen (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF geDefs F c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "toffPP" [A]) = ((2 ^ kv - kv - 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "toffPP" "k" _ toffPP_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hle : kv + 1 ≤ 2 ^ kv := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have h1 : SExpr.evalF geDefs F c1 (.sub (.pow (.lit 2) (.var "k")) (.var "k"))
      = ((2 ^ kv - kv : ℕ) : ℂ) :=
    evalF_sub_nat geDefs F c1 _ _ (2 ^ kv) kv (by omega)
      (evalF_pow_two_var geDefs F c1 "k" kv l1) (by rw [evalF_var_any]; exact l1)
  exact evalF_sub_nat geDefs F c1 _ _ (2 ^ kv - kv) 1 (by omega) h1
    (evalF_lit_any geDefs F c1 1)

theorem cliffPP_value_gen (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF geDefs F c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "cliffPP" [A]) = ((kv + 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "cliffPP" "k" _ cliffPP_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs F c1 _ _ kv 1 (by rw [evalF_var_any]; exact l1)
    (evalF_lit_any geDefs F c1 1)

theorem cliffPPRelease_value_gen (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF geDefs (F + 1) c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "cliffPPRelease" [A])
      = ((5 * (2 ^ kv - kv - 1) + kv + 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "cliffPPRelease" "k" _ cliffPPRelease_lookup (F + 1) c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat geDefs (F + 1) c1 _ _ (5 * (2 ^ kv - kv - 1) + kv) 1 ?_
    (evalF_lit_any geDefs (F + 1) c1 1)
  refine evalF_add_nat geDefs (F + 1) c1 _ _ (5 * (2 ^ kv - kv - 1)) kv ?_
    (by rw [evalF_var_any]; exact l1)
  exact evalF_mul_nat geDefs (F + 1) c1 _ _ 5 (2 ^ kv - kv - 1)
    (evalF_lit_any geDefs (F + 1) c1 5)
    (toffPP_value_gen F c1 (.var "k") kv (by rw [evalF_var_any]; exact l1))

theorem measPPRelease_value_gen (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF geDefs (F + 1) c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "measPPRelease" [A])
      = ((2 ^ kv - kv - 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "measPPRelease" "k" _ measPPRelease_lookup (F + 1) c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact toffPP_value_gen F c1 (.var "k") kv (by rw [evalF_var_any]; exact l1)

theorem czUnlookup_value (F : Nat) (c : Ctx) (WE WW TO : SExpr) (wv : Nat)
    (hw : ∀ f, SExpr.evalF geDefs f c WW = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "czUnlookup" [WE, WW, TO])
      = ((czUnlookN (wv / 2) (wv - wv / 2) : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "czUnlookup" "W" "w" "tOff" _ czUnlookup_lookup (F + 3) c WE WW TO,
      hw (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("W", SExpr.evalF geDefs (F + 3) c WE) :: ("w", ((wv : ℕ) : ℂ))
                      :: ("tOff", SExpr.evalF geDefs (F + 3) c TO) :: c.vars } with hc1
  have lw : SExpr.evalF geDefs (F + 1) c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 3) c1 _ _ (2 ^ (wv / 2)) (2 ^ (wv - wv / 2))
    (evalF_pow_two_gen (F + 3) c1 _ (wv / 2) (halfLo_value (F + 2) c1 _ wv
      (by rw [evalF_var_any]; simp [hc1, Ctx.lookupVar])))
    (evalF_pow_two_gen (F + 3) c1 _ (wv - wv / 2) (halfHi_value (F + 2) c1 _ wv
      (by rw [evalF_var_any]; simp [hc1, Ctx.lookupVar])))

theorem toffPhaseup_value (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : ∀ f, SExpr.evalF geDefs f c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "toffPhaseup" [A])
      = ((toffPhaseupN wv : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "toffPhaseup" "w" _ toffPhaseup_lookup (F + 2) c A, hA (F + 2)]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 2) c1 _ _ _ _
    (toffPP_value_gen (F + 1) c1 _ (wv / 2) (halfLo_value F c1 _ wv (l1 F)))
    (toffPP_value_gen (F + 1) c1 _ (wv - wv / 2) (halfHi_value F c1 _ wv (l1 F)))

theorem measUnlookup_value (F : Nat) (c : Ctx) (WE WW : SExpr) (Wv wv : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((Wv : ℕ) : ℂ))
    (hw : ∀ f, SExpr.evalF geDefs f c WW = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "measUnlookup" [WE, WW])
      = ((measUnlookN Wv wv : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "measUnlookup" "W" "w" _ measUnlookup_lookup (F + 2) c WE WW,
      hW (F + 2), hw (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("W", ((Wv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have lW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat geDefs (F + 2) c1 _ _
    (Wv + (2 ^ (wv / 2) - wv / 2 - 1)) (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) ?_ ?_
  · exact evalF_add_nat geDefs (F + 2) c1 _ _ Wv (2 ^ (wv / 2) - wv / 2 - 1) (lW (F + 2))
      (measPPRelease_value_gen F c1 _ (wv / 2) (halfLo_value F c1 _ wv (lw F)))
  · exact measPPRelease_value_gen F c1 _ (wv - wv / 2) (halfHi_value F c1 _ wv (lw F))

theorem cliffUnlookup_value (F : Nat) (c : Ctx) (WE WW TO : SExpr) (Wv wv : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((Wv : ℕ) : ℂ))
    (hw : ∀ f, SExpr.evalF geDefs f c WW = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 5) c (SExpr.app "cliffUnlookup" [WE, WW, TO])
      = ((cliffUnlookN Wv wv : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "cliffUnlookup" "W" "w" "tOff" _ cliffUnlookup_lookup (F + 4) c WE WW TO,
      hW (F + 4), hw (F + 4)]
  set c1 : Ctx :=
    { c with vars := ("W", ((Wv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
                      :: ("tOff", SExpr.evalF geDefs (F + 4) c TO) :: c.vars } with hc1
  have lW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat geDefs (F + 4) c1 _ _
    (2 * Wv + (wv / 2 + 1) + ((wv - wv / 2) + 1)
      + (5 * (2 ^ (wv / 2) - wv / 2 - 1) + wv / 2 + 1)
      + (5 * (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) + (wv - wv / 2) + 1))
    (3 * czUnlookN (wv / 2) (wv - wv / 2)) ?_ ?_
  · refine evalF_add_nat geDefs (F + 4) c1 _ _
      (2 * Wv + (wv / 2 + 1) + ((wv - wv / 2) + 1)
        + (5 * (2 ^ (wv / 2) - wv / 2 - 1) + wv / 2 + 1))
      (5 * (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) + (wv - wv / 2) + 1) ?_
      (cliffPPRelease_value_gen (F + 2) c1 _ (wv - wv / 2)
        (halfHi_value (F + 2) c1 _ wv (lw (F + 2))))
    refine evalF_add_nat geDefs (F + 4) c1 _ _
      (2 * Wv + (wv / 2 + 1) + ((wv - wv / 2) + 1))
      (5 * (2 ^ (wv / 2) - wv / 2 - 1) + wv / 2 + 1) ?_
      (cliffPPRelease_value_gen (F + 2) c1 _ (wv / 2)
        (halfLo_value (F + 2) c1 _ wv (lw (F + 2))))
    refine evalF_add_nat geDefs (F + 4) c1 _ _
      (2 * Wv + (wv / 2 + 1)) ((wv - wv / 2) + 1) ?_
      (cliffPP_value_gen (F + 3) c1 _ (wv - wv / 2) (halfHi_value (F + 2) c1 _ wv (lw (F + 2))))
    exact evalF_add_nat geDefs (F + 4) c1 _ _ (2 * Wv) (wv / 2 + 1)
      (evalF_mul_nat geDefs (F + 4) c1 _ _ 2 Wv (evalF_lit_any geDefs (F + 4) c1 2) (lW (F + 4)))
      (cliffPP_value_gen (F + 3) c1 _ (wv / 2) (halfLo_value (F + 2) c1 _ wv (lw (F + 2))))
  · exact evalF_mul_nat geDefs (F + 4) c1 _ _ 3 (czUnlookN (wv / 2) (wv - wv / 2))
      (evalF_lit_any geDefs (F + 4) c1 3) (czUnlookup_value F c1 _ _ _ wv lw)

/-! ### §19c The two new circuits — `powerProductRelease` and `ge2021UnlookPhaseup`

Neither has a `spec` block.  They are internal to `ge2021Unlookup`; there is no column here and
none is claimed.  `CZ a b` is `.ctrl a (.Rz b (.lit 0))`
(`FormalRV/QParam/GateLang/CircAndGadgets.lean`) and a `.ctrl` costs its body at one more control,
so the frozen price is `crzCost 0 = { cliff := 3 }` — the same leaf §13 spends. -/

/-- the `2^(k−1−i)` half-stride, as the artifact spells it. -/
abbrev pprStride (K I : GExpr) : GExpr := .pow (.lit 2) (.sub (.sub K (.lit 1)) I)

/-- the wire the trip measures.  `.var "S"` is the inner binder, not a parameter. -/
abbrev pprWire (P K I : GExpr) : GExpr := .add (.add P (.var "S")) (pprStride K I)

/-- the record slot, in the ℕ-monus-hostile spelling the `.prog` documents. -/
abbrev pprSlot (CB K I : GExpr) : GExpr :=
  .add (.sub (.add CB (.mul (.sub (.pow (.lit 2) I) (.lit 1)) (.pow (.lit 2) (.sub K I)))) I)
       (.sub (.var "S") (.lit 1))

abbrev pprBody (K A P CB : GExpr) : Circ :=
  Circ.seq
    (Circ.forRange "i" (.lit 0) K
      (Circ.forRange "S" (.lit 1) (pprStride K (.var "i"))
        (Circ.seq (Circ.H (pprWire P K (.var "i")))
          (Circ.seq (Circ.measure (pprWire P K (.var "i")) (pprSlot CB K (.var "i")))
            (Circ.cif (pprSlot CB K (.var "i"))
              (Circ.seq
                (Circ.ctrl (.add P (.var "S"))
                  (Circ.Rz (.sub (.sub (.add A K) (.lit 1)) (.var "i")) (.lit 0)))
                (Circ.X (pprWire P K (.var "i")))))))))
    (Circ.seq
      (Circ.forRange "i" (.lit 0) K
        (Circ.CX (.add A (.var "i")) (.add P (.pow (.lit 2) (.var "i")))))
      (Circ.X P))

theorem powerProductRelease_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "powerProductRelease" = some d
      ∧ d.params = ["k", "addrBase", "ppBase", "cb"]
      ∧ d.body = pprBody (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- `Σ_{i<m} (2^i − 1) = 2^m − m − 1` — the reflected companion of §12's `sum_two_pow_sub_one`. -/
theorem sum_two_pow_sub_one' (m : Nat) :
    ∑ j ∈ Finset.range m, (2 ^ j - 1) = 2 ^ m - m - 1 := by
  induction m with
  | zero => rfl
  | succ p ih =>
      have hp : p + 1 ≤ 2 ^ p := Nat.succ_le_of_lt Nat.lt_two_pow_self
      rw [Finset.sum_range_succ, ih, show (2 : Nat) ^ (p + 1) = 2 * 2 ^ p by ring]
      omega

/-- …and the circuit indexes its inner bound by `k − 1 − i`, so the reconciliation is
`Finset.sum_range_reflect` and nothing else. -/
theorem sum_two_pow_rev_sub_one (kv : Nat) :
    ∑ i ∈ Finset.range kv, (2 ^ (kv - 1 - i) - 1) = 2 ^ kv - kv - 1 := by
  rw [Finset.sum_range_reflect (fun j => 2 ^ j - 1) kv]
  exact sum_two_pow_sub_one' kv

def ppReleaseCost (kv : Nat) : Cost :=
  { cliff := 5 * (2 ^ kv - kv - 1) + kv + 1, meas := 2 ^ kv - kv - 1 }

/-- **`powerProductRelease` prices to `cliffPPRelease` / `measPPRelease`.**  No hypothesis on
`kv`: at `kv = 0` both loops are empty and the circuit is the single `X`, which is exactly
`5·(2^0 − 0 − 1) + 0 + 1 = 1`.  (`powerProduct` needs `1 ≤ k`.) -/
theorem powerProductRelease_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kE aE pE cE : GExpr) (m : MapExpr) (hm : m.isId = true) (kv : Nat)
    (hkE : kE.eval eenv aenv = kv) :
    (elabAt geGadgets aenv (f + 10) eenv
        (Circ.call "powerProductRelease" [kE, aE, pE, cE] m)).costN? 0 lenv aenv
      = some (ppReleaseCost kv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := powerProductRelease_defines
  have hsub : d.body.substE (d.params.zip
      ([kE, aE, pE, cE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = pprBody (.lit (kE.eval eenv aenv)) (.lit (aE.eval eenv aenv))
          (.lit (pE.eval eenv aenv)) (.lit (cE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 9 + 1) eenv
    (Circ.call "powerProductRelease" [kE, aE, pE, cE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 9) eenv hfind [kE, aE, pE, cE] hm,
      hsub, hkE, show f + 9 = f + 8 + 1 from rfl, FormalRV.QParam.elab_seq]
  have hn : (GExpr.lit kv).eval eenv aenv - (GExpr.lit 0).eval eenv aenv = kv := by
    simp [nexpr_eval]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (x := ({ cliff := 5 * (2 ^ kv - kv - 1), meas := 2 ^ kv - kv - 1 } : Cost))
    (y := ({ cliff := kv + 1 } : Cost)) ?hA ?hB) ?_
  case hA =>
    -- the release loop: `Σ_{i<k} (2^(k−1−i) − 1)` trips of `{ cliff := 5, meas := 1 }`
    rw [show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_forRange]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0
      (fun i => ({ cliff := 5 * (2 ^ (kv - 1 - i) - 1),
                   meas := 2 ^ (kv - 1 - i) - 1 } : Cost)) ?cell _) ?_
    case cell =>
      intro i
      rw [show f + 7 = f + 6 + 1 from rfl, FormalRV.QParam.elab_forRange]
      refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
        ({ cliff := 5, meas := 1 } : Cost) (fun s => rfl) _) ?_
      simp only [pprStride, nexpr_eval, List.find?, Option.some_inj, Cost.mk.injEq]
      and_intros <;> simp; omega
    rw [hn]
    have hs : ∑ i ∈ Finset.range kv, (2 ^ (kv - 1 - i) - 1) = 2 ^ kv - kv - 1 :=
      sum_two_pow_rev_sub_one kv
    have hs5 : ∑ i ∈ Finset.range kv, 5 * (2 ^ (kv - 1 - i) - 1) = 5 * (2 ^ kv - kv - 1) := by
      rw [← Finset.mul_sum, hs]
    simp only [Option.some_inj, Cost.mk.injEq]
    refine ⟨by simp, by simp, hs5, by simp, hs⟩
  case hB =>
    -- the uncompute cascade and the seed `X`
    rw [show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_seq,
        show f + 7 = f + 6 + 1 from rfl, FormalRV.QParam.elab_forRange]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (x := ({ cliff := kv } : Cost)) (y := ({ cliff := 1 } : Cost)) ?_ rfl) ?_
    · refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
        ({ cliff := 1 } : Cost) (fun i => rfl) _) ?_
      rw [hn]
      simp only [Option.some_inj, Cost.mk.injEq]
      (and_intros <;> first | trivial | omega)
    · simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq]
      all_goals (and_intros <;> first | trivial | omega)
  · simp only [Option.some_inj, ppReleaseCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq,
      Cost.mk.injEq]
    (and_intros <;> trivial)

abbrev phBody (W PB PS SL SS KL KH PL PH TO CB : GExpr) : Circ :=
  Circ.seq
    (Circ.forRange "i" (.lit 0) W
      (Circ.seq (Circ.H (phPos PB SS SL PS))
        (Circ.seq (Circ.measure (phPos PB SS SL PS) (.add CB (.var "i")))
          (Circ.cif (.add CB (.var "i")) (Circ.X (phPos PB SS SL PS))))))
    (Circ.call "maskedPhaseParity" [W, KL, KH, PL, PH, TO, CB] (MapExpr.gen (.var "#i")))

theorem ge2021UnlookPhaseup_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "ge2021UnlookPhaseup" = some d
      ∧ d.params = ["W", "posBase", "posStride", "segLen", "segStride", "kL", "kH",
                    "ppLow", "ppHigh", "tOff", "cb"]
      ∧ d.body = phBody (.var "W") (.var "posBase") (.var "posStride") (.var "segLen")
                   (.var "segStride") (.var "kL") (.var "kH") (.var "ppLow") (.var "ppHigh")
                   (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

def phaseupCost (Wv kL kH : Nat) : Cost :=
  { cliff := 2 * Wv + 3 * czUnlookN kL kH, meas := Wv }

/-- the release loop (`H`, the measurement, the conditional `X`: two Clifford gates and one
measurement per trip) and the one `maskedPhaseParity` call (§13) -/
theorem ge2021UnlookPhaseup_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE pbE psE slE ssE kLE kHE plE phE toE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (Wv kL kH : Nat)
    (hW : WE.eval eenv aenv = Wv) (hkL : kLE.eval eenv aenv = kL)
    (hkH : kHE.eval eenv aenv = kH) :
    (elabAt geGadgets aenv (f + 12) eenv
        (Circ.call "ge2021UnlookPhaseup"
          [WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE] m)).costN? 0 lenv aenv
      = some (phaseupCost Wv kL kH) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := ge2021UnlookPhaseup_defines
  have hsub : d.body.substE (d.params.zip
      ([WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = phBody (.lit (WE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (psE.eval eenv aenv))
          (.lit (slE.eval eenv aenv)) (.lit (ssE.eval eenv aenv)) (.lit (kLE.eval eenv aenv))
          (.lit (kHE.eval eenv aenv)) (.lit (plE.eval eenv aenv)) (.lit (phE.eval eenv aenv))
          (.lit (toE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  rw [show f + 12 = f + 11 + 1 from rfl,
    FormalRV.QParam.elab_call_idM geGadgets aenv (f + 11) eenv hfind
      [WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE] hm, hsub, phBody,
    show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (x := ({ cliff := 2 * Wv, meas := Wv } : Cost)) ?_
    (maskedPhaseParity_elab_cost (aenv := aenv) eenv lenv (f + 4) _ _ _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl kL kH hkL hkH)) ?_
  · rw [show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_forRange]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0
      (fun _ => ({ cliff := 2, meas := 1 } : Cost)) (fun i => ?_) _) ?_
    · rw [show f + 9 = f + 8 + 1 from rfl, FormalRV.QParam.elab_seq,
        show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_seq,
        show f + 7 = f + 6 + 1 from rfl, FormalRV.QParam.elab_cif]
      rfl
    · have hn : (GExpr.lit (WE.eval eenv aenv)).eval eenv aenv
          - (GExpr.lit 0).eval eenv aenv = Wv := by simp [nexpr_eval, hW]
      rw [hn]
      simp only [Option.some_inj, Cost.mk.injEq]
      refine ⟨by simp, by simp, ?_, by simp, ?_⟩ <;> simp [mul_comm]
  · simp only [Option.some_inj, phaseupCost, maskedPhaseParityCost, czUnlookN,
      FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
    (and_intros <;> first | trivial | ring)

/-! ### §19d The composition — five calls, right-nested -/

abbrev unlookBody (W PB PS SL SS WW AB PL PH TO CB : GExpr) : Circ :=
  Circ.seq
    (Circ.call "powerProduct" [.div WW (.lit 2), AB, PL] (MapExpr.gen (.var "#i")))
    (Circ.seq
      (Circ.call "powerProduct"
        [.sub WW (.div WW (.lit 2)), .add AB (.div WW (.lit 2)), PH]
        (MapExpr.gen (.var "#i")))
      (Circ.seq
        (Circ.call "ge2021UnlookPhaseup"
          [W, PB, PS, SL, SS, .div WW (.lit 2), .sub WW (.div WW (.lit 2)), PL, PH, TO, CB]
          (MapExpr.gen (.var "#i")))
        (Circ.seq
          (Circ.call "powerProductRelease"
            [.div WW (.lit 2), AB, PL, .add CB W] (MapExpr.gen (.var "#i")))
          (Circ.call "powerProductRelease"
            [.sub WW (.div WW (.lit 2)), .add AB (.div WW (.lit 2)), PH,
             .add (.add CB W)
               (.sub (.sub (.pow (.lit 2) (.div WW (.lit 2))) (.div WW (.lit 2))) (.lit 1))]
            (MapExpr.gen (.var "#i"))))))

theorem ge2021Unlookup_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "ge2021Unlookup" = some d
      ∧ d.params = ["W", "posBase", "posStride", "segLen", "segStride", "w", "addrBase",
                    "ppLow", "ppHigh", "tOff", "cb"]
      ∧ d.body = unlookBody (.var "W") (.var "posBase") (.var "posStride") (.var "segLen")
                   (.var "segStride") (.var "w") (.var "addrBase") (.var "ppLow") (.var "ppHigh")
                   (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

def unlookCost (Wv wv : Nat) : Cost :=
  { t := 7 * toffPhaseupN wv, toff := toffPhaseupN wv,
    cliff := cliffUnlookN Wv wv, meas := measUnlookN Wv wv }

/-- **The five-way `.seq`, priced.**  `hw2 : 2 ≤ wv` is the circuit half's hypothesis
only — see §19's header. -/
theorem ge2021Unlookup_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE pbE psE slE ssE wE abE plE phE toE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (Wv wv : Nat) (hW : WE.eval eenv aenv = Wv) (hw : wE.eval eenv aenv = wv) (hw2 : 2 ≤ wv) :
    (elabAt geGadgets aenv (f + 16) eenv
        (Circ.call "ge2021Unlookup"
          [WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE] m)).costN? 0 lenv aenv
      = some (unlookCost Wv wv) := by
  subst hW; subst hw
  obtain ⟨d, hfind, hparams, hbody⟩ := ge2021Unlookup_defines
  have hsub : d.body.substE (d.params.zip
      ([WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = unlookBody (.lit (WE.eval eenv aenv)) (.lit (pbE.eval eenv aenv))
          (.lit (psE.eval eenv aenv)) (.lit (slE.eval eenv aenv)) (.lit (ssE.eval eenv aenv))
          (.lit (wE.eval eenv aenv)) (.lit (abE.eval eenv aenv)) (.lit (plE.eval eenv aenv))
          (.lit (phE.eval eenv aenv)) (.lit (toE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 15 + 1) eenv
    (Circ.call "ge2021Unlookup"
      [WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 15) eenv hfind
        [WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE] hm, hsub,
      show f + 15 = f + 14 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 14 = f + 13 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 13 = f + 12 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (powerProduct_elab_cost eenv lenv (f + 7) _ _ _ (MapExpr.gen (.var "#i")) rfl
      (wE.eval eenv aenv / 2) rfl (by omega))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (powerProduct_elab_cost eenv lenv (f + 6) _ _ _ (MapExpr.gen (.var "#i")) rfl
        (wE.eval eenv aenv - wE.eval eenv aenv / 2) rfl (by omega))
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (ge2021UnlookPhaseup_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl
          (WE.eval eenv aenv) (wE.eval eenv aenv / 2)
          (wE.eval eenv aenv - wE.eval eenv aenv / 2) rfl rfl rfl)
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (powerProductRelease_elab_cost eenv lenv (f + 1) _ _ _ _
            (MapExpr.gen (.var "#i")) rfl (wE.eval eenv aenv / 2) rfl)
          (powerProductRelease_elab_cost eenv lenv (f + 1) _ _ _ _
            (MapExpr.gen (.var "#i")) rfl
            (wE.eval eenv aenv - wE.eval eenv aenv / 2) rfl))))) ?_
  simp only [Option.some_inj, unlookCost, toffPhaseupN, cliffUnlookN, measUnlookN,
    powerProductCost, ppReleaseCost, phaseupCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  (and_intros <;> first | trivial | omega)

/-! ### §19e The parse pin and the column -/

theorem ge2021Unlookup_resource_is_the_parse :
    geUnlookReq.resource =
      [ (ResKey.toffoli, .app "toffPhaseup" [.var "w"])
      , (ResKey.t, .mul (.lit 7) (.app "toffPhaseup" [.var "w"]))
      , (ResKey.clifford, .app "cliffUnlookup" [.var "W", .var "w", .var "tOff"])
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measUnlookup" [.var "W", .var "w"]) ] := rfl

/-- **`ge2021Unlookup`'s `resource` column holds.**  All five declared keys are `specCostOK`
keys, so nothing here reads as `True`.  No hypothesis on `wv` — the spec half is true at every
width, including the `wv = 1` the circuit half cannot price. -/
theorem ge2021Unlookup_R_count_parsed (dim Wv wv tOffv : Nat) :
    specCostOK geUnlookReq geDefs 64 (geCtxU dim Wv wv tOffv)
      (unlookCost Wv wv) := by
  have lW : ∀ f, SExpr.evalF geDefs f (geCtxU dim Wv wv tOffv) (.var "W")
      = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact lookU_W dim Wv wv tOffv
  have lw : ∀ f, SExpr.evalF geDefs f (geCtxU dim Wv wv tOffv) (.var "w")
      = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact lookU_w dim Wv wv tOffv
  have htoff : SExpr.evalF geDefs 64 (geCtxU dim Wv wv tOffv)
      (SExpr.app "toffPhaseup" [.var "w"]) = ((toffPhaseupN wv : ℕ) : ℂ) :=
    toffPhaseup_value 61 _ _ wv lw
  have hcliff : SExpr.evalF geDefs 64 (geCtxU dim Wv wv tOffv)
      (SExpr.app "cliffUnlookup" [.var "W", .var "w", .var "tOff"])
      = ((cliffUnlookN Wv wv : ℕ) : ℂ) :=
    cliffUnlookup_value 59 _ _ _ _ Wv wv lW lw
  have hmeas : SExpr.evalF geDefs 64 (geCtxU dim Wv wv tOffv)
      (SExpr.app "measUnlookup" [.var "W", .var "w"]) = ((measUnlookN Wv wv : ℕ) : ℂ) :=
    measUnlookup_value 61 _ _ _ Wv wv lW lw
  intro key val hmem
  rw [ge2021Unlookup_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := toffPhaseupN wv) htoff
  · refine toI_of_natCast_eq (m := 7 * toffPhaseupN wv) ?_
    rw [evalF_mul', evalF_lit', htoff]
    show _ = ((7 * toffPhaseupN wv : ℕ) : ℂ)
    push_cast; ring
  · exact toI_of_natCast_eq (m := cliffUnlookN Wv wv) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := measUnlookN Wv wv) hmeas

/-- **The column, welded.** -/
theorem ge2021Unlookup_R_count_parsed_holds (dim Wv wv tOffv : Nat) (tb : Nat → Nat)
    (hw2 : 2 ≤ wv) (env : VarEnv) (off : Nat)
    (WE pbE psE slE ssE wE abE plE phE toE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hW : WE.eval env [("Tbar", tb)] = Wv) (hw : wE.eval env [("Tbar", tb)] = wv) :
    SpecCost env [("Tbar", tb)]
      (elabAt geGadgets [("Tbar", tb)] (off + 16) env
        (Circ.call "ge2021Unlookup"
          [WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE] m))
      geUnlookReq geDefs 64 (geCtxU dim Wv wv tOffv) :=
  Meaning.SpecCost.intro
    (ge2021Unlookup_elab_cost env env off WE pbE psE slE ssE wE abE plE phE toE cbE m hm
      Wv wv hW hw hw2)
    (ge2021Unlookup_R_count_parsed dim Wv wv tOffv)

/-! ### §19f Concrete resource examples

These examples check circuit costs and the parsed resource column. They do not prove the
semantic precondition or quantum contract. The first uses w = 2, W = 3, position wires
20--22, address wires 0--1, PP bands 2--5, and cb = 0; record separation needed by the
coherent semantic path is not supplied. The computed nonzero costs remain useful regression
evidence for the resource evaluator. -/

theorem ge2021Unlookup_circuit_costs_twentysix_clifford :
    Circ.cost? [] [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] 40 []
        (Circ.call "ge2021Unlookup"
          [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0,
           .lit 0] MapExpr.idM))
      = some { cliff := 26, meas := 3 } := rfl

/-- The second width — `w = 4, W = 5, tOff = 1`, where the Toffoli and `t` keys are nonzero too
(`halfLo 4 = halfHi 4 = 2`, `toffPP 2 = 1`). -/
theorem ge2021Unlookup_circuit_costs_two_toffoli_at_width_four :
    Circ.cost? [] [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] 60 []
        (Circ.call "ge2021Unlookup"
          [.lit 5, .lit 40, .lit 1, .lit 5, .lit 5, .lit 4, .lit 0, .lit 4, .lit 8, .lit 1,
           .lit 0] MapExpr.idM))
      = some { t := 14, toff := 2, cliff := 80, meas := 7 } := rfl

theorem ge2021Unlookup_column_is_satisfiable :
    SpecCost [] [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] (0 + 16) []
        (Circ.call "ge2021Unlookup"
          [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0,
           .lit 0] MapExpr.idM))
      geUnlookReq geDefs 64 (geCtxU 64 3 2 0) :=
  ge2021Unlookup_R_count_parsed_holds 64 3 2 0 (fun j => (7 * j + 3) % 8) (by omega) [] 0
    (.lit 3) (.lit 20) (.lit 1) (.lit 3) (.lit 3) (.lit 2) (.lit 0) (.lit 2) (.lit 4) (.lit 0)
    (.lit 0) MapExpr.idM rfl rfl rfl

/-! ### §19g The negative controls -/

/-- At zero fuel the call survives and `Circ.cost?` is `none`. The `∃` in `SpecCost` excludes this
case. -/
theorem ge2021Unlookup_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] 0 env
        (Circ.call "ge2021Unlookup"
          [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0,
           .lit 0] MapExpr.idM))
      = none := rfl

/-- …and a cost that gets the `meas` key wrong by the two `powerProductRelease` bands is refuted
too.  `measUnlookup` is `W + measPPRelease(halfLo) + measPPRelease(halfHi)`, so a `meas` of `W`
alone omits the second and third summands. -/
theorem ge2021Unlookup_refutes_a_release_blind_meas (dim Wv wv tOffv : Nat)
    (hnz : (2 ^ (wv / 2) - wv / 2 - 1) + (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) ≠ 0) :
    ¬ specCostOK geUnlookReq geDefs 64 (geCtxU dim Wv wv tOffv)
        { unlookCost Wv wv with meas := Wv } := by
  intro h
  have hgood := ge2021Unlookup_R_count_parsed dim Wv wv tOffv
  have hmem : (ResKey.meas, (SExpr.app "measUnlookup" [.var "W", .var "w"]))
      ∈ geUnlookReq.resource := by
    rw [ge2021Unlookup_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [unlookCost, measUnlookN] at h2
  omega

end FormalRV.Audit.GidneyEkera2021.ResourceProof
