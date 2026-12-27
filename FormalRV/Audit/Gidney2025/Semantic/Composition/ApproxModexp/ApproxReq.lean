import FormalRV.Audit.Gidney2025.Semantic.Composition.Tail.TailStage
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesStage

/-!
# Parsed approximate modexp row, record width and fuel

This module reads the framed `gApproxModexp` row `arow` as parsed: its family columns `famIn` and
`famOut` with the writers `aIn` and `aOut` (`arow_assumes`, `arow_ensures`), the approximate record width
`cWidthApprox(P)`, which is `n` primes' records and the tail's (`cwa_value`), and the row's fuel, the
prime loop's and the tail's alike (`rowFuel_lin`, `aFuel`). It defines the tail's values `tv` and call
context `ct`, both with the record base after the primes, from which the callees' `requires` at their
call contexts are read off the row's own.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.ApproxFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open ResourceProof (gDefs)
open HoareLoop4LawNumeric (bind_values)
open OnePrimeFramed (conj holds_conj e3D e3f2 e3f1 eM zs clr clr3 cwE pW pW_int)
open PrimesFramed (e3mb holds_of_conjs nconj holds_free okFree holds_agree envOK_loop pFuel
  cw_at mt_at)
open HoareTailRow (tailWidth)
open HoarePrimeRecordWidth (width_app_value widthInt)

qparmspec_def arow from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gApproxModexp"

/-! ### The columns -/

/-- the approximate record width `cWidthApprox(P)` -/
def cwaE : SExpr := .app "cWidthApprox" [.var "P"]

/-- the `assumes` writer: every record and the whole accumulator clean -/
def aIn : Writer :=
  ((((((((((((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "expBase"))).tensor
    (.ketE (.var "y") (.range .q (.var "expBase") eM))).tensor
    (zs eM (.var "dlogBase"))).tensor
    (clr3 (.var "dlogBase") e3D)).tensor
    (clr3 (.add (.var "dlogBase") (.lit 1)) (.add e3D (.lit 1)))).tensor
    (clr3 (.add (.var "dlogBase") (.lit 2)) (.add e3D (.lit 2)))).tensor
    (zs e3D (.var "accBase"))).tensor
    (clr3 (.var "accBase") e3f2)).tensor
    (clr3 (.add (.var "accBase") (.lit 1)) (.add e3mb (.lit 1)))).tensor
    (clr3 (.add e3mb (.lit 1)) (.add e3f2 (.lit 1)))).tensor
    (clr3 (.add (.var "accBase") (.lit 2)) (.add e3f2 (.lit 2)))).tensor
    (zs e3f2 (.var "resBase"))).tensor
    (clr (.var "resBase") (.var "helpBase"))).tensor
    (clr (.var "helpBase") (.var "addrBase"))).tensor
    (clr (.var "addrBase") (.var "ppBase"))).tensor
    (clr (.var "ppBase") (.var "top"))).tensor
    (zs (.var "top") (.var "cb"))).tensor
    (clr (.var "cb") (.add (.var "cb") cwaE))).tensor
    (zs (.add (.var "cb") cwaE) (.var "recBase"))).tensor
    (clr (.var "recBase") (.var "recTop"))).tensor
    (zs (.var "recTop") (.var "dim"))

/-- the `ensures` writer: the dlog register clean, the accumulated residue modulo `trunc`, every
record unnamed -/
def aOut : Writer :=
  ((((((((((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "expBase"))).tensor
    (.ketE (.var "y") (.range .q (.var "expBase") eM))).tensor
    (zs eM (.var "dlogBase"))).tensor
    (clr3 (.var "dlogBase") e3D)).tensor
    (clr3 (.add (.var "dlogBase") (.lit 1)) (.add e3D (.lit 1)))).tensor
    (clr3 (.add (.var "dlogBase") (.lit 2)) (.add e3D (.lit 2)))).tensor
    (zs e3D (.var "accBase"))).tensor
    (clr3 (.var "accBase") e3f2)).tensor
    (.ketE (.mod (.add (.var "s") (.app "approxResidue" [.var "P", .var "y"])) (.var "trunc"))
      (.strided .q (.add (.var "accBase") (.lit 1)) (.add e3f1 (.lit 1)) (.lit 3)))).tensor
    (.ketConst false (.one .q (.add e3f1 (.lit 1))))).tensor
    (clr3 (.add (.var "accBase") (.lit 2)) (.add e3f2 (.lit 2)))).tensor
    (zs e3f2 (.var "resBase"))).tensor
    (clr (.var "resBase") (.var "helpBase"))).tensor
    (clr (.var "helpBase") (.var "addrBase"))).tensor
    (clr (.var "addrBase") (.var "ppBase"))).tensor
    (clr (.var "ppBase") (.var "top"))).tensor
    (zs (.var "top") (.var "cb"))).tensor
    (zs (.add (.var "cb") cwaE) (.var "recBase"))).tensor
    (zs (.var "recTop") (.var "dim"))

/-- the input family's amplitude index -/
def aIdx : SExpr := .add (.var "z") (.mul (.pow (.lit 2) (.var "dim")) (.var "y"))

/-- the uniform mask weight `1/sqrt(2^maskBits)` -/
def normE : SExpr := .div (.lit 1) (.sqrt (.pow (.lit 2) (.var "maskBits")))

def famIn : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim")) (.sum "y" (.pow (.lit 2) (.var "m"))
    (.smul (.amp "α" aIdx) (.w aIn)))

def famOut : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim")) (.sum "y" (.pow (.lit 2) (.var "m"))
    (.sum "s" (.pow (.lit 2) (.var "maskBits")) (.smul (.mul (.amp "α" aIdx) normE) (.w aOut))))

theorem arow_binders : arow.binders = [("α", none)] := rfl
theorem arow_given : arow.given = none := rfl
theorem arow_assumes : arow.assumes = some { ket := famIn } := rfl
theorem arow_ensures : arow.ensures = some { ket := famOut } := rfl
theorem aIn_basis : isBasisWriter aIn = true := rfl
theorem aOut_basis : isBasisWriter aOut = true := rfl
theorem nconj_a : nconj arow.requires = 49 := rfl

/-! ### The approximate record width -/

def cwaBody : SExpr :=
  .add (.add (.add (.app "cWidthPrimes" [.var "nP"])
    (.mul (.var "W1") (.sub (.add (.sub (.pow (.lit 2) (.var "w1")) (.var "w1"))
      (.mul (.lit 2) (.var "D"))) (.lit 2)))) (.var "D"))
    (.mul (.var "W1") (.sub (.sub (.add (.pow (.lit 2) (.fdiv (.var "w1") (.lit 2)))
      (.pow (.lit 2) (.sub (.var "w1") (.fdiv (.var "w1") (.lit 2))))) (.var "w1")) (.lit 2)))

theorem cwa_shape : gDefs.find? (fun q ↦ q.1 == "cWidthApprox") =
    some ("cWidthApprox", ⟨["nP"], [], cwaBody⟩) := rfl

theorem pW_bind (v : String → Nat) (s : String) (n : Nat)
    (h : s ∉ ["W1", "w1", "D", "cl", "w3", "W3a", "W3b", "ell", "W4", "w4", "f"]) :
    pW (Symbolic.Env.update v s n) = pW v := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [pW, OnePrimeFramed.l2W, HoareLoop3Coherent.spanN, HoareUnloop3RecordSource.fourthWidth, OnePrimeFramed.u3W,
    HoareLoop1LookupContract.recordStride, Symbolic.Env.update, Ne.symm h.1, Ne.symm h.2.1,
    Ne.symm h.2.2.1, Ne.symm h.2.2.2.1, Ne.symm h.2.2.2.2.1, Ne.symm h.2.2.2.2.2.1,
    Ne.symm h.2.2.2.2.2.2.1, Ne.symm h.2.2.2.2.2.2.2.1, Ne.symm h.2.2.2.2.2.2.2.2.1,
    Ne.symm h.2.2.2.2.2.2.2.2.2.1, Ne.symm h.2.2.2.2.2.2.2.2.2.2]

/-- `cWidthApprox(n)` is `n` primes' records and the tail's -/
theorem cwa_value (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (N : SExpr) (n : Nat) (hn : SExpr.evalF gDefs (F + 1) c N = (n : ℂ)) (hD : 2 ≤ v "D")
    (hcl : v "cl" ≤ v "D") (ha : 2 ≤ v "W3a") :
    SExpr.evalF gDefs (F + 2) c (.app "cWidthApprox" [N]) =
      ((n * pW v + tailWidth v : Nat) : ℂ) := by
  rw [evalF_app_any gDefs (F + 1) c "cWidthApprox" "cWidthApprox" _ _ cwa_shape]
  simp only [List.map_cons, List.map_nil, hn]
  let cc : Ctx := { c with vars := [("nP", (n : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 1) cc cwaBody = _
  let w : String → Nat := Symbolic.Env.update v "nP" n
  have hw' : ∀ s, cc.lookupVar s = (w s : ℂ) := fun s ↦ by
    by_cases hs : s = "nP"
    · subst hs; simp [cc, w, Symbolic.Env.update, Ctx.lookupVar]
    · simpa [cc, w, Symbolic.Env.update, Ctx.lookupVar, hs, Ne.symm hs] using! hv s
  have hwv (s : String) (hs : s ≠ "nP") : w s = v s := by simp [w, Symbolic.Env.update, hs]
  have vv (s : String) (hs : s ≠ "nP") : SExpr.evalF gDefs (F + 1) cc (.var s) = (v s : ℂ) := by
    rw [← hwv s hs]; exact valN_var _ _ _ _ _ (hw' s)
  have hcw := width_app_value F cc w (.var "nP") n hw' (valN_var _ _ _ _ _ (by
    rw [hw']; simp [w, Symbolic.Env.update]))
  rw [← pW_int w (by rw [hwv "D" (by decide)]; exact hD)
    (by rw [hwv "D" (by decide), hwv "cl" (by decide)]; exact hcl)
    (by rw [hwv "W3a" (by decide)]; exact ha), pW_bind v "nP" n (by decide)] at hcw
  have hcw' : SExpr.evalF gDefs (F + 1) cc (.app "cWidthPrimes" [.var "nP"]) =
      ((n * pW v : Nat) : ℂ) := by rw [hcw]; push_cast; ring
  have h1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have h2 : v "w1" / 2 < 2 ^ (v "w1" / 2) := Nat.lt_two_pow_self
  have h3 : v "w1" - v "w1" / 2 < 2 ^ (v "w1" - v "w1" / 2) := Nat.lt_two_pow_self
  have hsplit : v "w1" / 2 ≤ v "w1" := Nat.div_le_self _ _
  have vw1 := vv "w1" (by decide)
  have vh := valN_fdiv gDefs (F + 1) cc (.var "w1") (.lit 2) (v "w1") 2 vw1 (evalF_lit_any _ _ _ _)
    (by omega)
  have T1 : SExpr.evalF gDefs (F + 1) cc (.mul (.var "W1") (.sub (.add (.sub (.pow (.lit 2)
      (.var "w1")) (.var "w1")) (.mul (.lit 2) (.var "D"))) (.lit 2))) =
      ((v "W1" * HoareLoop1LookupContract.recordStride v : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (vv "W1" (by decide)) (valN_sub _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
        vw1) vw1 h1.le) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vv "D" (by decide))))
      (evalF_lit_any _ _ _ _) (by omega))
  have T2 : SExpr.evalF gDefs (F + 1) cc (.mul (.var "W1") (.sub (.sub (.add (.pow (.lit 2)
      (.fdiv (.var "w1") (.lit 2))) (.pow (.lit 2) (.sub (.var "w1") (.fdiv (.var "w1")
        (.lit 2))))) (.var "w1")) (.lit 2))) =
      ((v "W1" * HoareTailRow.relStride v : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (vv "W1" (by decide)) (valN_sub _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vh)
        (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_sub _ _ _ _ _ _ _ vw1 vh hsplit)))
        vw1 (by omega)) (evalF_lit_any _ _ _ _) (by omega))
  have e := evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hcw' T1)
    (vv "D" (by decide))) T2
  rw [show n * pW v + tailWidth v =
    n * pW v + v "W1" * HoareLoop1LookupContract.recordStride v + v "D" +
      v "W1" * HoareTailRow.relStride v by unfold tailWidth; ring]
  exact e

/-! ### Fuel -/

theorem pFuel_lin (F : Nat) (u : String → Nat) : pFuel F u = F + pFuel 0 u := by
  unfold pFuel; omega

theorem rowFuel_lin (F : Nat) (v : String → Nat) :
    TailFramed.rowFuel F v = F + TailFramed.rowFuel 0 v := by
  unfold TailFramed.rowFuel HoareTailRow.tailFuel HoareLoop1LookupAgreement.fuel; omega

/-- the tail's values: the record base after the primes -/
def tv (u : String → Nat) : String → Nat := Symbolic.Env.update u "cb" (u "cb" + u "P" * pW u)

/-- the tail's call context -/
def ct (c : Ctx) (u : String → Nat) : Ctx := c.withVar "cb" ((u "cb" + u "P" * pW u : Nat) : ℂ)

theorem ct_values (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) :
    ∀ s, (ct c u).lookupVar s = (tv u s : ℂ) := bind_values c u hu "cb" _

theorem tv_ne (u : String → Nat) (s : String) (h : s ≠ "cb") : tv u s = u s := by
  simp [tv, Symbolic.Env.update, h]

theorem tv_cb (u : String → Nat) : tv u "cb" = u "cb" + u "P" * pW u := by
  simp [tv, Symbolic.Env.update]

theorem rowFuel_tv (F : Nat) (u : String → Nat) :
    TailFramed.rowFuel F (tv u) = TailFramed.rowFuel F u := by
  unfold TailFramed.rowFuel HoareTailRow.tailFuel HoareLoop1LookupAgreement.fuel
  simp (disch := decide) only [tv_ne]

/-- the row's fuel: the prime loop's fuel and the tail's alike -/
def aFuel (F : Nat) (u : String → Nat) : Nat := F + pFuel 0 u + TailFramed.rowFuel 0 u

theorem aFuel_p (F : Nat) (u : String → Nat) :
    pFuel (F + TailFramed.rowFuel 0 u) u = aFuel F u := by
  rw [pFuel_lin]; unfold aFuel; omega

theorem aFuel_t (F : Nat) (u : String → Nat) :
    TailFramed.rowFuel (F + pFuel 0 u) (tv u) = aFuel F u := by
  rw [rowFuel_tv, rowFuel_lin]; unfold aFuel; omega

end FormalRV.Audit.Gidney2025.ApproxFramed
