import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ApproxLower2

/-!
# Parsed `gidney2025` row and its requirements

This module reads the parsed `gidney2025` row `trow` and its `requires`, whose 65 conjuncts `nconj_t`
counts: the numeric layout it states (`TopNum`, `top_num`), the value of its record base `cb`, the
approximate modexp's records and the measured accumulator's (`c46`, `cbRhs_value`), and the
`gApproxModexp` requirement at the call context `cA` binding that callee's record base to `top`
(`top_req_approx`). Every callee clause but six is a clause of the caller verbatim (`aSrc`, `via_top`);
those six follow from it.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open ResourceProof (gDefs)
open OnePrimeFramed (conj holds_conj pW pW_int)
open PrimesFramed (holds_of_conjs nconj holds_agree envOK_loop)
open ApproxFramed (arow cwa_value)
open HoareTailRow (tailWidth)
open HoareLoop4LawNumeric (bind_values)
open HoarePrimeRecordWidth (widthInt)

qparmspec_def trow from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gidney2025"

theorem trow_binders : trow.binders = [] := rfl
theorem trow_given : trow.given = none := rfl
theorem nconj_t : nconj trow.requires = 65 := rfl
theorem trow_outcomes : trow.outcomes = ResourceProof.gTopReq.outcomes := rfl

/-! ### The record base's value -/

/-- the per-prime record width's source expression -/
def wbody : SExpr :=
  match ((gDefs.find? (fun q ↦ q.1 == "cWidthPrimes")).map
      (fun (q : String × Defn) ↦ q.2.body) : Option SExpr) with
  | some (SExpr.mul _ body) => body
  | _ => .lit 0

/-- the first loop's record words -/
def t1E : SExpr :=
  .mul (.var "W1") (.sub (.add (.sub (.pow (.lit 2) (.var "w1")) (.var "w1"))
    (.mul (.lit 2) (.var "D"))) (.lit 2))

/-- the relative-phase records of the tail -/
def t2E : SExpr :=
  .mul (.var "W1") (.sub (.sub (.add (.pow (.lit 2) (.fdiv (.var "w1") (.lit 2)))
    (.pow (.lit 2) (.sub (.var "w1") (.fdiv (.var "w1") (.lit 2))))) (.var "w1")) (.lit 2))

theorem c46 : conj 46 trow.requires = .cmp .eq (.var "cb")
    (.add (.add (.add (.add (.add (.mul (.var "P") wbody) t1E) (.var "D")) t2E) (.var "f"))
      (.lit 1)) := rfl

theorem wbody_value (FL : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) :
    SExpr.evalF gDefs FL c wbody = ((widthInt v : Int) : ℂ) := by
  have vv (name : String) : SExpr.evalF gDefs FL c (.var name) = (v name : ℂ) :=
    valN_var _ _ _ _ _ (hv name)
  have vp (name : String) :
      SExpr.evalF gDefs FL c (.pow (.lit 2) (.var name)) = ((2 ^ v name : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 (v name) (evalF_lit_any _ _ _ _) (vv name)
  have vp3 := valN_pow gDefs FL c (.lit 2) (.mul (.lit 2) (.var "w3"))
    2 (2 * v "w3") (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vv "w3"))
  have vh := valN_fdiv gDefs FL c (.var "w4") (.lit 2) (v "w4") 2
    (vv "w4") (evalF_lit_any _ _ _ _) (by omega)
  have vl := valN_sub gDefs FL c (.var "w4") (.fdiv (.var "w4") (.lit 2))
    (v "w4") (v "w4" / 2) (vv "w4") vh (Nat.div_le_self _ _)
  have vph := valN_pow gDefs FL c (.lit 2) (.fdiv (.var "w4") (.lit 2))
    2 (v "w4" / 2) (evalF_lit_any _ _ _ _) vh
  have vpl := valN_pow gDefs FL c (.lit 2)
    (.sub (.var "w4") (.fdiv (.var "w4") (.lit 2)))
    2 (v "w4" - v "w4" / 2) (evalF_lit_any _ _ _ _) vl
  conv_lhs => arg 4; simp [wbody, gDefs]
  simp only [evalF_add_any, evalF_sub_any, evalF_mul_any,
    vp "w1", vp "w3", vp "w4", vp3, vph, vpl, vv "W1", vv "w1", vv "D", vv "cl", vv "w3",
    vv "W3a", vv "W3b", vv "ell", vv "W4", vv "w4", vv "f", evalF_lit_any]
  simp [widthInt]

theorem cbRhs_value (FL : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hD : 2 ≤ v "D") (hcl : v "cl" ≤ v "D")
    (ha : 2 ≤ v "W3a") :
    SExpr.evalF gDefs FL c
      (.add (.add (.add (.add (.add (.mul (.var "P") wbody) t1E) (.var "D")) t2E) (.var "f"))
        (.lit 1)) = ((v "P" * pW v + tailWidth v + v "f" + 1 : Nat) : ℂ) := by
  have vv (name : String) : SExpr.evalF gDefs FL c (.var name) = (v name : ℂ) :=
    valN_var _ _ _ _ _ (hv name)
  have hw : SExpr.evalF gDefs FL c wbody = ((pW v : Nat) : ℂ) := by
    rw [wbody_value FL c v hv, ← pW_int v hD hcl ha]; push_cast; rfl
  have h1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have h2 : v "w1" / 2 < 2 ^ (v "w1" / 2) := Nat.lt_two_pow_self
  have h3 : v "w1" - v "w1" / 2 < 2 ^ (v "w1" - v "w1" / 2) := Nat.lt_two_pow_self
  have hsplit : v "w1" / 2 ≤ v "w1" := Nat.div_le_self _ _
  have vw1 := vv "w1"
  have vh := valN_fdiv gDefs FL c (.var "w1") (.lit 2) (v "w1") 2 vw1 (evalF_lit_any _ _ _ _)
    (by omega)
  have T1 : SExpr.evalF gDefs FL c t1E =
      ((v "W1" * HoareLoop1LookupContract.recordStride v : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (vv "W1") (valN_sub _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
        vw1) vw1 h1.le) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vv "D")))
      (evalF_lit_any _ _ _ _) (by omega))
  have T2 : SExpr.evalF gDefs FL c t2E = ((v "W1" * HoareTailRow.relStride v : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (vv "W1") (valN_sub _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vh)
        (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_sub _ _ _ _ _ _ _ vw1 vh hsplit)))
        vw1 (by omega)) (evalF_lit_any _ _ _ _) (by omega))
  have e := evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (vv "P") hw) T1)
      (vv "D")) T2) (vv "f")) (evalF_lit_any _ _ _ 1)
  rw [show v "P" * pW v + tailWidth v + v "f" + 1 =
    v "P" * pW v + v "W1" * HoareLoop1LookupContract.recordStride v + v "D" +
      v "W1" * HoareTailRow.relStride v + v "f" + 1 by unfold tailWidth; ring]
  exact e

/-! ### The numeric layout the row states -/

structure TopNum (u : String → Nat) : Prop where
  cl2 : 2 ≤ u "cl"
  clD : u "cl" ≤ u "D"
  mW : u "m" ≤ u "W1" * u "w1"
  W3a2 : 2 ≤ u "W3a"
  mb0 : 0 < u "maskBits"
  mbf : u "maskBits" ≤ u "f" + 1
  mxy : u "mx" + u "my" = u "m"
  mx1 : 1 ≤ u "mx"
  my1 : 1 ≤ u "my"
  g2 : 2 ≤ u "gradBits"
  w1 : 2 ≤ u "w1"
  w3 : 2 ≤ u "w3"
  f1 : 1 ≤ u "f"
  P0 : 0 < u "P"
  gb : u "gradBase" = u "dlogBase"
  gD : u "gradBits" ≤ u "D"
  topDim : u "top" ≤ u "dim"
  expDlog : u "expBase" + u "m" ≤ u "dlogBase"
  dlogAcc : u "dlogBase" + 3 * (u "D" + 2) ≤ u "accBase"
  accRes : u "accBase" + 3 * (u "f" + 2) ≤ u "resBase"
  resHelp : u "resBase" + 3 * (u "ell" + 2) ≤ u "helpBase"
  helpAddr : u "helpBase" + 3 * (u "ell" + 2) ≤ u "addrBase"
  addrPP : u "addrBase" + u "w1" ≤ u "ppBase"
  ppTop : u "ppBase" + 2 ^ u "w1" ≤ u "top"
  cbv : u "cb" = u "P" * pW u + tailWidth u + u "f" + 1
  recs : u "top" + u "cb" + u "mx" + (u "mx" - 1) * (u "gradBits" - 1) + u "my" +
    (u "my" - 1) * (u "gradBits" - 1) ≤ u "recBase"
  recTop : u "recBase" + u "P" * ((u "W3a" - 2) * u "W3b" + 2) ≤ u "recTop"
  recDim : u "recTop" ≤ u "dim"
  dlogDim : u "dlogBase" + 3 * u "D" + 1 ≤ u "dim"
  accDim : u "accBase" + 3 * (u "f" + 1) + 1 ≤ u "dim"

section num
variable (FL : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hr : SProp'.holds gDefs FL c trow.requires)
include hu hr

theorem top_num : TopNum u := by
  have VC (s : String) := valN_var gDefs FL c s (u s) (hu s)
  have L (n : Nat) := evalF_lit_any gDefs FL c n
  have H (j : Nat) := holds_conj gDefs FL c j _ hr
  have t0 : 2 ≤ u "cl" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "cl") (H 0)
  have t1 : u "cl" ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (VC "cl") (VC "D") (H 1)
  have t10 : 2 ≤ u "W3a" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "W3a") (H 10)
  have t16 : 1 ≤ u "mx" := le_of_holds _ _ _ _ _ _ _ (L 1) (VC "mx") (H 16)
  have t17 : 1 ≤ u "my" := le_of_holds _ _ _ _ _ _ _ (L 1) (VC "my") (H 17)
  have t18 : 2 ≤ u "gradBits" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "gradBits") (H 18)
  have t46 := H 46
  rw [c46] at t46
  have cbv := eq_of_holds _ _ _ _ _ _ _ (VC "cb")
    (cbRhs_value FL c u hu (by omega) t1 t10) t46
  have sx : SExpr.evalF gDefs FL c (.mul (.sub (.var "mx") (.lit 1))
      (.sub (.var "gradBits") (.lit 1))) = (((u "mx" - 1) * (u "gradBits" - 1) : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (VC "mx") (L 1) t16)
      (valN_sub _ _ _ _ _ _ _ (VC "gradBits") (L 1) (by omega))
  have sy : SExpr.evalF gDefs FL c (.mul (.sub (.var "my") (.lit 1))
      (.sub (.var "gradBits") (.lit 1))) = (((u "my" - 1) * (u "gradBits" - 1) : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (VC "my") (L 1) t17)
      (valN_sub _ _ _ _ _ _ _ (VC "gradBits") (L 1) (by omega))
  exact
  { cl2 := t0, clD := t1
    mW := le_of_holds _ _ _ _ _ _ _ (VC "m") (evalF_mul_nat _ _ _ _ _ _ _ (VC "W1") (VC "w1")) (H 3)
    W3a2 := t10
    mb0 := lt_of_holds _ _ _ _ _ _ _ (L 0) (VC "maskBits") (H 13)
    mbf := le_of_holds _ _ _ _ _ _ _ (VC "maskBits") (evalF_add_nat _ _ _ _ _ _ _ (VC "f") (L 1))
      (H 14)
    mxy := eq_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "mx") (VC "my")) (VC "m") (H 15)
    mx1 := t16, my1 := t17, g2 := t18
    w1 := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "w1") (H 19)
    w3 := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "w3") (H 20)
    f1 := le_of_holds _ _ _ _ _ _ _ (L 1) (VC "f") (H 23)
    P0 := lt_of_holds _ _ _ _ _ _ _ (L 0) (VC "P") (H 24)
    gb := eq_of_holds _ _ _ _ _ _ _ (VC "gradBase") (VC "dlogBase") (H 29)
    gD := le_of_holds _ _ _ _ _ _ _ (VC "gradBits") (VC "D") (H 30)
    topDim := le_of_holds _ _ _ _ _ _ _ (VC "top") (VC "dim") (H 31)
    expDlog := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "expBase") (VC "m"))
      (VC "dlogBase") (H 35)
    dlogAcc := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "dlogBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_add_nat _ _ _ _ _ _ _ (VC "D") (L 2)))) (VC "accBase")
      (H 36)
    accRes := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "accBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_add_nat _ _ _ _ _ _ _ (VC "f") (L 2)))) (VC "resBase")
      (H 37)
    resHelp := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "resBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_add_nat _ _ _ _ _ _ _ (VC "ell") (L 2)))) (VC "helpBase")
      (H 38)
    helpAddr := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_add_nat _ _ _ _ _ _ _ (VC "ell") (L 2)))) (VC "addrBase")
      (H 39)
    addrPP := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "addrBase") (VC "w1"))
      (VC "ppBase") (H 40)
    ppTop := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "ppBase")
      (valN_pow _ _ _ _ _ _ _ (L 2) (VC "w1"))) (VC "top") (H 43)
    cbv := cbv
    recs := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "top")
        (VC "cb")) (VC "mx")) sx) (VC "my")) sy) (VC "recBase") (H 47)
    recTop := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "recBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (VC "P") (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (VC "W3a") (L 2) t10) (VC "W3b")) (L 2)))) (VC "recTop") (H 48)
    recDim := le_of_holds _ _ _ _ _ _ _ (VC "recTop") (VC "dim") (H 49)
    dlogDim := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (VC "dlogBase") (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (VC "D"))) (L 1)) (VC "dim") (H 50)
    accDim := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (VC "accBase") (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_add_nat _ _ _ _ _ _ _ (VC "f") (L 1))))
      (L 1)) (VC "dim") (H 51) }

end num

/-! ### The approximate modexp's call context -/

/-- the callee's values: its record base bound to `top` -/
def uA (u : String → Nat) : String → Nat := Symbolic.Env.update u "cb" (u "top")

/-- the callee's context -/
def cA (c : Ctx) (u : String → Nat) : Ctx := c.withVar "cb" ((u "top" : Nat) : ℂ)

theorem cA_values (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) :
    ∀ s, (cA c u).lookupVar s = (uA u s : ℂ) :=
  bind_values c u hu "cb" (u "top")

theorem uA_ne (u : String → Nat) (s : String) (h : s ≠ "cb") : uA u s = u s := by
  simp only [uA, Symbolic.Env.update, ite_eq_right h]

theorem uA_cb (u : String → Nat) : uA u "cb" = u "top" := by simp [uA, Symbolic.Env.update]

theorem ag_cA (c : Ctx) (u : String → Nat) : OnePrimeFramed.Subst.Ag ["cb"] (cA c u) c := by
  refine ⟨fun s hs ↦ ?_, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  simp only [cA, lookupVar_withVar, ite_eq_right (Ne.symm hs)]

theorem pW_uA (u : String → Nat) : pW (uA u) = pW u :=
  ApproxFramed.pW_bind u "cb" (u "top") (by decide)

theorem tailWidth_uA (u : String → Nat) : tailWidth (uA u) = tailWidth u := by
  simp [tailWidth, HoareLoop1LookupContract.recordStride, HoareTailRow.relStride, uA,
    Symbolic.Env.update]

/-- which caller clause each verbatim callee clause is -/
def aSrc : List (Nat × Nat) :=
  [(0, 13), (1, 14), (3, 19), (5, 24), (6, 3), (7, 4), (8, 28), (9, 0), (10, 1), (11, 2),
    (13, 10), (14, 5), (15, 6), (16, 7), (17, 8), (18, 21), (19, 23), (20, 9), (21, 22),
    (23, 11), (24, 12), (25, 35), (26, 36), (27, 37), (28, 38), (29, 39), (30, 41), (31, 40),
    (32, 42), (33, 43), (34, 44), (35, 45), (36, 31), (39, 48), (40, 49), (41, 25), (42, 26),
    (43, 27), (44, 54), (45, 57), (46, 58), (47, 59)]

theorem aSrc_eq : ∀ p ∈ aSrc, conj p.1 arow.requires = conj p.2 trow.requires := by
  intro p hp
  simp only [aSrc, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> rfl

theorem aSrc_ok : ∀ p ∈ aSrc,
    OnePrimeFramed.Subst.okP gDefs ["cb"] [] [] (conj p.2 trow.requires) = true := by
  decide

/-- a verbatim callee clause holds at the call context -/
theorem via_top (c : Ctx) (u : String → Nat) (FL : Nat)
    (hr : SProp'.holds gDefs FL c trow.requires) (p : Nat × Nat) (hp : p ∈ aSrc) :
    SProp'.holds gDefs FL (cA c u) (conj p.1 arow.requires) := by
  rw [aSrc_eq p hp]
  exact (holds_agree ["cb"] envOK_loop FL _ (aSrc_ok p hp) (cA c u) c (ag_cA c u)).mpr
    (holds_conj _ _ _ p.2 _ hr)

/-- the `gApproxModexp` requirement at its call context, from the top requirement -/
theorem top_req_approx (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c trow.requires) :
    SProp'.holds gDefs FL (cA c u) arow.requires := by
  have N := top_num FL c u hu hr
  have hw := cA_values c u hu
  have V (s : String) (hs : s ≠ "cb") :
      SExpr.evalF gDefs FL (cA c u) (.var s) = (u s : ℂ) := by
    rw [evalF_var_any, hw, uA_ne u s hs]
  have Vcb : SExpr.evalF gDefs FL (cA c u) (.var "cb") = (u "top" : ℂ) := by
    rw [evalF_var_any, hw, uA_cb]
  have L (n : Nat) := evalF_lit_any gDefs FL (cA c u) n
  apply holds_of_conjs
  rw [ApproxFramed.nconj_a]
  intro j hj
  have T (i : Nat) (h : (j, i) ∈ aSrc) := via_top c u FL hr (j, i) h
  interval_cases j
  · exact T 13 (by decide)
  · exact T 14 (by decide)
  · have hW : 0 < u "W1" := by
      rcases Nat.eq_zero_or_pos (u "W1") with h | h
      · have h1 := N.mW
        rw [h, zero_mul] at h1
        have := N.mxy; have := N.mx1
        omega
      · exact h
    exact holds_lt _ _ _ _ _ _ _ (L 0) (V "W1" (by decide)) hW
  · exact T 19 (by decide)
  · exact holds_le _ _ _ _ _ _ _ (L 2) (V "D" (by decide)) (by have := N.cl2; have := N.clD; omega)
  · exact T 24 (by decide)
  · exact T 3 (by decide)
  · exact T 4 (by decide)
  · exact T 28 (by decide)
  · exact T 0 (by decide)
  · exact T 1 (by decide)
  · exact T 2 (by decide)
  · exact holds_le _ _ _ _ _ _ _ (V "mx" (by decide)) (V "m" (by decide))
      (by have := N.mxy; omega)
  · exact T 10 (by decide)
  · exact T 5 (by decide)
  · exact T 6 (by decide)
  · exact T 7 (by decide)
  · exact T 8 (by decide)
  · exact T 21 (by decide)
  · exact T 23 (by decide)
  · exact T 9 (by decide)
  · exact T 22 (by decide)
  · exact holds_lt _ _ _ _ _ _ _ (L 0) (V "w3" (by decide)) (by have := N.w3; omega)
  · exact T 11 (by decide)
  · exact T 12 (by decide)
  · exact T 35 (by decide)
  · exact T 36 (by decide)
  · exact T 37 (by decide)
  · exact T 38 (by decide)
  · exact T 39 (by decide)
  · exact T 41 (by decide)
  · exact T 40 (by decide)
  · exact T 42 (by decide)
  · exact T 43 (by decide)
  · exact T 44 (by decide)
  · exact T 45 (by decide)
  · exact T 31 (by decide)
  · exact holds_le _ _ _ _ _ _ _ (V "top" (by decide)) Vcb le_rfl
  · obtain ⟨G, rfl⟩ : ∃ G, FL = G + 2 := ⟨FL - 2, by omega⟩
    have hcw := cwa_value G (cA c u) (uA u) hw (.var "P") (u "P")
      (valN_var _ _ _ _ _ (by rw [hw, uA_ne u "P" (by decide)]))
      (by rw [uA_ne u "D" (by decide)]; have := N.cl2; have := N.clD; omega)
      (by rw [uA_ne u "D" (by decide), uA_ne u "cl" (by decide)]; exact N.clD)
      (by rw [uA_ne u "W3a" (by decide)]; exact N.W3a2)
    rw [pW_uA, tailWidth_uA] at hcw
    exact holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ Vcb hcw) (V "recBase" (by decide))
      (by have := N.recs; have := N.cbv; omega)
  · exact T 48 (by decide)
  · exact T 49 (by decide)
  · exact T 25 (by decide)
  · exact T 26 (by decide)
  · exact T 27 (by decide)
  · exact T 54 (by decide)
  · exact T 57 (by decide)
  · exact T 58 (by decide)
  · exact T 59 (by decide)
  · have e := eq_of_holds _ _ _ _ _ _ _ (valN_var gDefs FL c "trunc" _ (hu "trunc"))
      (PrimesFramed.mt_at FL (by omega) c u (hu "modN") (hu "shT")) (holds_conj _ _ _ 60 _ hr)
    exact holds_le _ _ _ _ _ _ _
      (PrimesFramed.mt_at FL (by omega) (cA c u) u (by rw [hw, uA_ne u "modN" (by decide)])
        (by rw [hw, uA_ne u "shT" (by decide)]))
      (V "trunc" (by decide)) (le_of_eq e.symm)

#verify_clean top_num
#verify_clean top_req_approx

end FormalRV.Audit.Gidney2025.TopFramed
