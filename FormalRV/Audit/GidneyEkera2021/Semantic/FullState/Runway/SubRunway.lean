import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.Basics

/-!
# Full-state row of `geSubRunway` from its callees' rows

This module parses the `geSubRunway` gadget of `GE2021.prog` (`rwSub`) and proves its row from its
five callees' rows only: complement the upper part, copy the runway into the work band, add, uncopy
and complement again, so the upper part loses the runway value modulo `2^n` (`ones_add_ones`,
`sub_word`, `sub_action`). `valN_modSub` reads the parser's `(a - b) % m` with a signed difference;
the results are `sub_parsedCall` and `sub_rowAction`.
-/

set_option autoImplicit false

/-! ## `geSubRunway` from its five callees' rows only

Complement the upper part, copy the runway into the work band, add, uncopy, complement again:
the upper part loses the runway value modulo `2^n`. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.SharedGadgets.RelocMajRow (Layout)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.SharedGadgets.FullState
  FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
qparmspec_def rwSub from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geSubRunway"

/-! ### Arithmetic -/

theorem testBit_ones_sub (n u i : ℕ) (hu : u < 2 ^ n) :
    (2 ^ n - 1 - u).testBit i = (decide (i < n) && !u.testBit i) := by
  induction n generalizing u i with
  | zero =>
    have : u = 0 := by simpa using hu
    subst this; simp
  | succ n ih =>
    have hd : 2 ^ (n + 1) - 1 - u = 2 * (2 ^ n - 1 - u / 2) + (1 - u % 2) := by
      have h2 : u / 2 < 2 ^ n := by omega
      have := Nat.div_add_mod u 2
      rw [pow_succ]; omega
    rw [hd]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one u with h | h <;>
        simp [h, Nat.testBit_zero, Nat.add_mod, Nat.mul_mod_right]
    | succ i =>
      rw [Nat.testBit_succ, show (2 * (2 ^ n - 1 - u / 2) + (1 - u % 2)) / 2 = 2 ^ n - 1 - u / 2
        by have : 1 - u % 2 < 2 := by omega
           omega]
      rw [ih (u / 2) i (by omega), Nat.testBit_succ]
      simp

/-- xor with the all-ones word is the complement -/
theorem xor_ones (n u : ℕ) (hu : u < 2 ^ n) : Nat.xor u (2 ^ n - 1) = 2 ^ n - 1 - u := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_natXor, testBit_ones_sub n u i hu, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · simp [hi]
  · have hle : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have : u.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu hle)
    simp [hi, this]

/-- complement, add, complement is subtraction -/
theorem ones_add_ones {M u r : ℕ} (hM : 0 < M) (hu : u < M) (hr : r ≤ M) :
    M - 1 - (M - 1 - u + r) % M = (u + M - r) % M := by
  by_cases h : r ≤ u
  · rw [Nat.mod_eq_of_lt (by omega : M - 1 - u + r < M),
      show u + M - r = (u - r) + M * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : u - r < M)]
    omega
  · rw [show M - 1 - u + r = (r - u - 1) + M * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : r - u - 1 < M), Nat.mod_eq_of_lt (by omega : u + M - r < M)]
    omega

/-- the parser's `(a - b) % m`, whose difference is signed, is `(x + M - y) % M` in ℕ -/
theorem valN_modSub (de : DefEnv) (fuel : Nat) (c : Ctx) (a b m : SExpr) (x y M : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ))
    (hm : SExpr.evalF de fuel c m = (M : ℂ)) (hM : 0 < M) (hy : y ≤ M) :
    SExpr.evalF de fuel c (SExpr.mod (SExpr.sub a b) m) = (((x + M - y) % M : Nat) : ℂ) := by
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hk : ((x : ℤ) - (y : ℤ)).emod (M : ℤ) = (((x + M - y) % M : Nat) : ℤ) := by
    rw [Int.natCast_emod, Nat.cast_sub (by omega), Nat.cast_add]
    rw [show (x : ℤ) + (M : ℤ) - (y : ℤ) = ((x : ℤ) - (y : ℤ)) + (M : ℤ) * 1 by ring,
      Int.add_mul_emod_self_left]
    rfl
  have hc : ((x : ℂ) - (y : ℂ)) = (((x : ℤ) - (y : ℤ) : ℤ) : ℂ) := by push_cast; ring
  simp only [SExpr.evalF, ha, hb, hm, toI_natCast]
  rw [hc, toI_intCast, ite_eq_right hMz, hk]
  norm_cast

/-! ### Register algebra -/

theorem xorRegN_ones (z b n : Nat) :
    xorRegN z b n (2 ^ n - 1) = setRegN z b n (2 ^ n - 1 - getRegN z b n) := by
  unfold xorRegN; rw [xor_ones n _ (getRegN_lt z b n)]

theorem xorRegN_of_zero {z b n v : Nat} (h : getRegN z b n = 0) :
    xorRegN z b n v = setRegN z b n v := by
  unfold xorRegN; rw [h, natXor_zero]

/-- a short value written at the bottom of a clear band reads back whole -/
theorem getRegN_setRegN_low {z b n m v : Nat} (hm : m ≤ n) (hv : v < 2 ^ m)
    (hz : getRegN z b n = 0) : getRegN (setRegN z b m v) b n = v := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_getRegN, testBit_setRegN]
  by_cases hj : j < n
  · have h0 := congrArg (fun w ↦ Nat.testBit w j) hz
    simp only [testBit_getRegN, decide_eq_true hj, Bool.true_and, Nat.zero_testBit] at h0
    by_cases hjm : j < m
    · rw [ite_eq_left (by omega), show b + j - b = j by omega]; simp [hj]
    · rw [ite_eq_right (by omega), h0]
      have hle : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv hle)]; simp [hj]
  · have hle : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv hle)]; simp [hj]

/-- five writes to two disjoint bands collapse to the last write of the first band -/
theorem collapse5 {w0 uB n a r b c add cm : Nat} (hd : uB + n ≤ add)
    (h0 : getRegN w0 add cm = 0) :
    setRegN (setRegN (setRegN (setRegN (setRegN w0 uB n a) add cm r) uB n b) add cm 0) uB n c =
      setRegN w0 uB n c := by
  rw [setRegN_comm (b := add) (n := cm) (v := 0) (b' := uB) (n' := n) (Or.inr hd),
    setRegN_setRegN_same,
    setRegN_comm (b := add) (n := cm) (v := r) (b' := uB) (n' := n) (Or.inr hd),
    setRegN_setRegN_same, setRegN_setRegN_same]
  apply setRegN_eq_self
  rw [getRegN_setRegN_off (Or.inr hd), h0, Nat.zero_mod]

/-- the geometry the row admits -/
structure SubGeom (dim n cm rB uB add : Nat) : Prop where
  hcm : 0 < cm
  hcn : cm ≤ n
  hru : rB + cm ≤ uB
  hua : uB + n ≤ add
  hfit : add + n + 1 ≤ dim

/-- the composite word: complement, copy, add, uncopy, complement -/
theorem sub_word {dim n cm rB uB add : Nat} (G : SubGeom dim n cm rB uB add) (z : Nat) :
    let w0 := setRegN z add (n + 1) 0
    let w1 := xorRegN w0 uB n (2 ^ n - 1)
    let w2 := xorRegSN w1 add 1 cm (getRegSN w1 rB 1 cm)
    let w3 := addN n uB add (setRegN w2 (add + n) 1 0)
    let w4 := xorRegSN w3 add 1 cm (getRegSN w3 rB 1 cm)
    xorRegN w4 uB n (2 ^ n - 1) =
      setRegN w0 uB n ((getRegN z uB n + 2 ^ n - getRegN z rB cm) % 2 ^ n) := by
  intro w0 w1 w2 w3 w4
  have hcm := G.hcm; have hcn := G.hcn; have hru := G.hru; have hua := G.hua
  set u := getRegN z uB n with hu
  set r := getRegN z rB cm with hr
  have hr_lt : r < 2 ^ cm := getRegN_lt _ _ _
  have hr_le : r ≤ 2 ^ n := le_of_lt (lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by omega) hcn))
  have g0u : getRegN w0 uB n = u := getRegN_setRegN_off (Or.inl hua)
  have g0r : getRegN w0 rB cm = r := getRegN_setRegN_off (Or.inl (by omega))
  have g0a : getRegN w0 add n = 0 := getRegN_setRegN_zero_sub ⟨le_rfl, by omega⟩
  have e1 : w1 = setRegN w0 uB n (2 ^ n - 1 - u) := by
    simp only [w1]; rw [xorRegN_ones, g0u]
  have g1r : getRegN w1 rB cm = r := by
    rw [e1, getRegN_setRegN_off (Or.inl (by omega)), g0r]
  have g1a : getRegN w1 add n = 0 := by rw [e1, getRegN_setRegN_off (Or.inr hua), g0a]
  have g1a' : getRegN w1 add cm = 0 := by
    have : getRegN w1 add cm = getRegN w1 add n % 2 ^ cm := by
      unfold getRegN; rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hcn)]
    rw [this, g1a, Nat.zero_mod]
  have e2 : w2 = setRegN w1 add cm r := by
    simp only [w2]; rw [getRegSN_one, xorRegSN_one, g1r, xorRegN_of_zero g1a']
  have hcarry : setRegN w2 (add + n) 1 0 = w2 := by
    apply setRegN_eq_self
    rw [e2, getRegN_setRegN_off (Or.inr (by omega)), e1,
      getRegN_setRegN_off (Or.inr (by omega)), getRegN_setRegN_zero_sub ⟨by omega, by omega⟩,
      Nat.zero_mod]
  have g2u : getRegN w2 uB n = 2 ^ n - 1 - u := by
    rw [e2, getRegN_setRegN_off (Or.inl hua), e1, getRegN_setRegN_same,
      Nat.mod_eq_of_lt (by have := getRegN_lt z uB n; omega)]
  have g2a : getRegN w2 add n = r := by rw [e2]; exact getRegN_setRegN_low hcn hr_lt g1a
  have e3 : w3 = setRegN w2 uB n (2 ^ n - 1 - u + r) := by
    simp only [w3]; rw [hcarry]; unfold addN; rw [g2u, g2a]
  have g3r : getRegN w3 rB cm = r := by
    rw [e3, getRegN_setRegN_off (Or.inl (by omega)), e2,
      getRegN_setRegN_off (Or.inl (by omega)), g1r]
  have g3a : getRegN w3 add cm = r := by
    rw [e3, getRegN_setRegN_off (Or.inr (by omega)), e2, getRegN_setRegN_same,
      Nat.mod_eq_of_lt hr_lt]
  have e4 : w4 = setRegN w3 add cm 0 := by
    simp only [w4]; rw [getRegSN_one, xorRegSN_one, g3r]; unfold xorRegN
    rw [g3a, show Nat.xor r r = 0 from Nat.xor_self r]
  have g4u : getRegN w4 uB n = (2 ^ n - 1 - u + r) % 2 ^ n := by
    rw [e4, getRegN_setRegN_off (Or.inl hua), e3, getRegN_setRegN_same]
  rw [xorRegN_ones, g4u, ones_add_ones (Nat.two_pow_pos n) (getRegN_lt z uB n) hr_le, e4, e3, e2,
    e1]
  exact collapse5 hua (getRegN_setRegN_zero_sub ⟨le_rfl, by omega⟩)

/-! ### The row -/

def subP : SExpr := .app "setReg" [.var "z", .var "addBase", (SExpr.var "n").add (.lit 1), .lit 0]

def subV : SExpr :=
  SExpr.mod (SExpr.sub (.app "getReg" [.var "z", .var "uBase", .var "n"])
    (.app "getReg" [.var "z", .var "rBase", .var "cm"])) ((SExpr.lit 2).pow (.var "n"))

def subQ : SExpr := .app "setReg" [subP, .var "uBase", .var "n", subV]

theorem sub_binders : rwSub.binders = [("α", none)] := rfl
theorem sub_assumes : rwSub.assumes = some { ket := fullKet subP } := rfl
theorem sub_ensures : rwSub.ensures = some { ket := fullKet subQ } := rfl

abbrev subBinds (dim n cm rB uB add : Nat) : List (String × Nat) :=
  [("dim", dim), ("n", n), ("cm", cm), ("rBase", rB), ("uBase", uB), ("addBase", add)]

/-- the row's output word -/
def subOutN (n cm rB uB add z : Nat) : Nat :=
  setRegN (setRegN z add (n + 1) 0) uB n ((getRegN z uB n + 2 ^ n - getRegN z rB cm) % 2 ^ n)

theorem subP_value (F : Nat) (cc : Ctx) {z n add : Nat} (hz : cc.lookupVar "z" = (z : ℂ))
    (hn : cc.lookupVar "n" = (n : ℂ)) (ha : cc.lookupVar "addBase" = (add : ℂ)) :
    SExpr.evalF newDefs (F + 1) cc subP = (setRegN z add (n + 1) 0 : ℂ) :=
  setReg_value newDefs new_setReg_lookup F cc _ _ _ _ z add (n + 1) 0 (valN_var _ _ _ _ _ hz)
    (valN_var _ _ _ _ _ ha) (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hn)
    (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _)

theorem subQ_value (F : Nat) (cc : Ctx) {z n cm rB uB add : Nat}
    (hz : cc.lookupVar "z" = (z : ℂ)) (hn : cc.lookupVar "n" = (n : ℂ))
    (hcm : cc.lookupVar "cm" = (cm : ℂ)) (hr : cc.lookupVar "rBase" = (rB : ℂ))
    (hu : cc.lookupVar "uBase" = (uB : ℂ)) (ha : cc.lookupVar "addBase" = (add : ℂ))
    (hle : cm ≤ n) :
    SExpr.evalF newDefs (F + 2) cc subQ = (subOutN n cm rB uB add z : ℂ) := by
  have vz := valN_var newDefs F cc _ _ hz
  have hrl : getRegN z rB cm ≤ 2 ^ n :=
    le_of_lt (lt_of_lt_of_le (getRegN_lt z rB cm) (Nat.pow_le_pow_right (by omega) hle))
  exact setReg_value newDefs new_setReg_lookup (F + 1) cc _ _ _ _ _ uB n _
    (subP_value F cc hz hn ha) (valN_var _ _ _ _ _ hu) (valN_var _ _ _ _ _ hn)
    (valN_modSub _ _ _ _ _ _ _ _ _
      (getReg_value newDefs new_getReg_lookup F cc _ _ _ z uB n vz (valN_var _ _ _ _ _ hu)
        (valN_var _ _ _ _ _ hn))
      (getReg_value newDefs new_getReg_lookup F cc _ _ _ z rB cm vz (valN_var _ _ _ _ _ hr)
        (valN_var _ _ _ _ _ hcm))
      (valN_pow _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn))
      (Nat.two_pow_pos n) hrl)

theorem sub_geom (F : Nat) (c : Ctx) {dim n cm rB uB add : Nat}
    (hc : Binds c (subBinds dim n cm rB uB add))
    (hr : SProp'.holds newDefs F c rwSub.requires) : SubGeom dim n cm rB uB add := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦ valN_var newDefs F c s x hs
  have vn := v _ _ (hc.get "n" n)
  have vc := v _ _ (hc.get "cm" cm)
  have vr := v _ _ (hc.get "rBase" rB)
  have vu := v _ _ (hc.get "uBase" uB)
  have va := v _ _ (hc.get "addBase" add)
  have vd := v _ _ (hc.get "dim" dim)
  exact ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vc h1,
    le_of_holds _ _ _ _ _ _ _ vc vn h2,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vr vc) vu h3,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vu vn) va h4,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vn)
      (evalF_lit_any _ _ _ _)) vd h5⟩

theorem sub_req (F : Nat) (c : Ctx) {dim n cm rB uB add : Nat}
    (hc : Binds c (subBinds dim n cm rB uB add)) (G : SubGeom dim n cm rB uB add) :
    SProp'.holds newDefs F c rwSub.requires := by
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦ valN_var newDefs F c s x hs
  have vn := v _ _ (hc.get "n" n)
  have vc := v _ _ (hc.get "cm" cm)
  have vr := v _ _ (hc.get "rBase" rB)
  have vu := v _ _ (hc.get "uBase" uB)
  have va := v _ _ (hc.get "addBase" add)
  have vd := v _ _ (hc.get "dim" dim)
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vc G.hcm,
    holds_le _ _ _ _ _ _ _ vc vn G.hcn,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vr vc) vu G.hru,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vu vn) va G.hua,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vn)
      (evalF_lit_any _ _ _ _)) vd G.hfit⟩

/-- the carry cell stays clear through the complement and the copy -/
theorem sub_carry {dim n cm rB uB add : Nat} (G : SubGeom dim n cm rB uB add) (z : Nat) :
    let w1 := xorRegN (setRegN z add (n + 1) 0) uB n (2 ^ n - 1)
    let w2 := xorRegSN w1 add 1 cm (getRegSN w1 rB 1 cm)
    setRegN w2 (add + n) 1 0 = w2 := by
  intro w1 w2
  have hcn := G.hcn; have hru := G.hru; have hua := G.hua
  apply setRegN_eq_self
  simp only [w2, w1]
  rw [getRegSN_one, xorRegSN_one]
  unfold xorRegN
  rw [getRegN_setRegN_off (Or.inr (by omega)), getRegN_setRegN_off (Or.inr (by omega)),
    getRegN_setRegN_zero_sub ⟨by omega, by omega⟩, Nat.zero_mod]

/-- the five callees' actions compose to the row's word -/
theorem sub_action {dim n cm rB uB add : Nat} (G : SubGeom dim n cm rB uB add)
    {C₁ C₂ C₃ C₄ C₅ : BaseCom dim}
    (p1 : PairAction C₁ id (fun z ↦ word dim (xorRegN z uB n (2 ^ n - 1))))
    (p2 : PairAction C₂ id (fun z ↦ word dim (xorRegSN z add 1 cm (getRegSN z rB 1 cm))))
    (p3 : PairAction C₃ (fun z ↦ setRegN z (add + n) 1 0)
      (fun z ↦ word dim (addN n uB add (setRegN z (add + n) 1 0))))
    (p4 : PairAction C₄ id (fun z ↦ word dim (xorRegSN z add 1 cm (getRegSN z rB 1 cm))))
    (p5 : PairAction C₅ id (fun z ↦ word dim (xorRegN z uB n (2 ^ n - 1)))) :
    PairAction (Com.useq C₁ (Com.useq C₂ (Com.useq C₃ (Com.useq C₄ C₅))))
      (fun z ↦ setRegN z add (n + 1) 0) (fun z ↦ word dim (subOutN n cm rB uB add z)) := by
  have hcm := G.hcm; have hcn := G.hcn; have hru := G.hru; have hua := G.hua
  have hfit := G.hfit
  let W0 := fun z ↦ setRegN z add (n + 1) 0
  let W1 := fun z ↦ xorRegN (W0 z) uB n (2 ^ n - 1)
  let W2 := fun z ↦ xorRegSN (W1 z) add 1 cm (getRegSN (W1 z) rB 1 cm)
  let W3 := fun z ↦ addN n uB add (setRegN (W2 z) (add + n) 1 0)
  let W4 := fun z ↦ xorRegSN (W3 z) add 1 cm (getRegSN (W3 z) rB 1 cm)
  have hx : ∀ w, w < 2 ^ dim → xorRegN w uB n (2 ^ n - 1) < 2 ^ dim := fun w hw ↦ by
    unfold xorRegN; exact setRegN_lt hw (by omega)
  have hs : ∀ w, w < 2 ^ dim → xorRegSN w add 1 cm (getRegSN w rB 1 cm) < 2 ^ dim :=
    fun w hw ↦ xorRegSN_lt (by omega) hw (fun i hi ↦ by omega)
  have ha : ∀ w, w < 2 ^ dim → addN n uB add (setRegN w (add + n) 1 0) < 2 ^ dim :=
    fun w hw ↦ by unfold addN; exact setRegN_lt (setRegN_lt hw (by omega)) (by omega)
  have b0 : ∀ z, z < 2 ^ dim → W0 z < 2 ^ dim := fun z hz ↦ setRegN_lt hz (by omega)
  have b1 : ∀ z, z < 2 ^ dim → W1 z < 2 ^ dim := fun z hz ↦ hx _ (b0 z hz)
  have b2 : ∀ z, z < 2 ^ dim → W2 z < 2 ^ dim := fun z hz ↦ hs _ (b1 z hz)
  have b3 : ∀ z, z < 2 ^ dim → W3 z < 2 ^ dim := fun z hz ↦ ha _ (b2 z hz)
  have b4 : ∀ z, z < 2 ^ dim → W4 z < 2 ^ dim := fun z hz ↦ hs _ (b3 z hz)
  have q1 : PairAction C₁ W0 (fun z ↦ word dim (W1 z)) := p1.pre W0 b0
  have q2 : PairAction C₂ W1 (fun z ↦ word dim (setRegN (W2 z) (add + n) 1 0)) :=
    (p2.precomp W1 b1).congr (fun z _ ↦ by
      show word dim (W2 z) = _
      rw [show setRegN (W2 z) (add + n) 1 0 = W2 z from sub_carry G z])
  have q3 : PairAction C₃ (fun z ↦ setRegN (W2 z) (add + n) 1 0) (fun z ↦ word dim (W3 z)) :=
    p3.precomp W2 b2
  have q4 : PairAction C₄ W3 (fun z ↦ word dim (W4 z)) := p4.precomp W3 b3
  have q5 : PairAction C₅ W4 (fun z ↦ word dim (xorRegN (W4 z) uB n (2 ^ n - 1))) :=
    p5.precomp W4 b4
  refine (q1.then (q2.then (q3.then (q4.then q5)))).congr (fun z _ ↦ ?_)
  show word dim (xorRegN (W4 z) uB n (2 ^ n - 1)) = _
  rw [sub_word G z]
  rfl

/-- **`geSubRunway` from its five calls' rows.** -/
theorem sub_parsedCall (F dim n cm rB uB add : Nat) (c : Ctx)
    (hc : Binds c (subBinds dim n cm rB uB add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 13) env
        (Circ.call "geSubRunway" [GExpr.lit n, GExpr.lit cm, GExpr.lit rB, GExpr.lit uB,
          GExpr.lit add] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block rwSub newDefs (F + 3) c dim C := by
  have h1 : Binds (bindCtx c (cpcBinds dim uB (2 ^ n - 1) n)) (cpcBinds dim uB (2 ^ n - 1) n) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have h2 : Binds (bindCtx c (ccBinds dim cm 1 rB 1 add)) (ccBinds dim cm 1 rB 1 add) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C₁, hl₁, hr₁⟩ := (cpc_parsedCall F (F + 7) dim uB (2 ^ n - 1) n _ h1 aenv env venv)
  obtain ⟨C₂, hl₂, hr₂⟩ := (cc_parsedCall F (F + 7) dim cm 1 rB 1 add _ h2 aenv env venv)
  obtain ⟨C₃, hl₃, hr₃⟩ := (adder_parsedCall F dim n uB add _ (chainCtx_bind c dim n uB add) aenv
      env venv)
  obtain ⟨C₄, hl₄, hr₄⟩ := (cc_parsedCall F (F + 5) dim cm 1 rB 1 add _ h2 aenv env venv)
  obtain ⟨C₅, hl₅, hr₅⟩ := (cpc_parsedCall F (F + 4) dim uB (2 ^ n - 1) n _ h1 aenv env venv)
  refine ⟨Com.useq C₁ (Com.useq C₂ (Com.useq C₃ (Com.useq C₄ C₅))), ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (F + 13) env
        (Circ.call "geSubRunway" [GExpr.lit n, GExpr.lit cm, GExpr.lit rB, GExpr.lit uB,
          GExpr.lit add] MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (F + 11) env
            (Circ.call "cPrepConst" [GExpr.lit uB, GExpr.lit (2 ^ n - 1), GExpr.lit n]
              MapExpr.idM))
          (Circ.seq
            (elabAt geGadgets aenv (F + 10) env
              (Circ.call "cxCascade" [GExpr.lit cm, GExpr.lit 1, GExpr.lit rB, GExpr.lit 1,
                GExpr.lit add] MapExpr.idM))
            (Circ.seq
              (elabAt geGadgets aenv (F + 9) env
                (Circ.call "relocAdder" [GExpr.lit n, GExpr.lit uB, GExpr.lit add] MapExpr.idM))
              (Circ.seq
                (elabAt geGadgets aenv (F + 8) env
                  (Circ.call "cxCascade" [GExpr.lit cm, GExpr.lit 1, GExpr.lit rB, GExpr.lit 1,
                    GExpr.lit add] MapExpr.idM))
                (elabAt geGadgets aenv (F + 8) env
                  (Circ.call "cPrepConst" [GExpr.lit uB, GExpr.lit (2 ^ n - 1), GExpr.lit n]
                    MapExpr.idM))))) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ hl₁ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₂
      (toBaseCom_seq aenv venv 0 _ _ _ _ hl₃ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₄ hl₅)))
  · apply block_of_pairActionR rwSub newDefs (F + 3) dim c _ subP _
      (fun z ↦ setRegN z add (n + 1) 0) (fun z ↦ word dim (subOutN n cm rB uB add z))
      sub_binders sub_assumes sub_ensures (hc.get "dim" dim)
      (fun g _ z ↦ by
        have h := hc.word (by simp) g z
        exact subP_value (F + 2) _ (wordVar c g z) (h.get "n" n) (h.get "addBase" add))
      (fun g hr ↦ by
        have G := sub_geom _ _ (hc.amp g) hr
        exact fullKet_out1 newDefs (F + 3) dim c subQ _ (hc.get "dim" dim) g (fun z ↦ by
          have h := hc.word (by simp) g z
          exact subQ_value (F + 1) _ (wordVar c g z) (h.get "n" n) (h.get "cm" cm)
            (h.get "rBase" rB) (h.get "uBase" uB) (h.get "addBase" add) G.hcn))
      (fun g _ ↦ fullKet_wires newDefs (F + 3) dim _ subQ (hc.get "dim" dim))
    intro g hreq
    have G := sub_geom _ _ (hc.amp g) hreq
    have hcm := G.hcm; have hcn := G.hcn; have hru := G.hru; have hua := G.hua
    have hfit := G.hfit
    have SG : StridedGeom dim cm rB 1 add 1 :=
      ⟨by omega, by omega, fun i hi ↦ ⟨by omega, by omega⟩, fun i j hi hj ↦ by omega⟩
    exact sub_action G
      (cpc_rowAction F dim uB (2 ^ n - 1) n _ h1 (by omega) C₁ hr₁)
      (cc_rowAction F dim cm 1 rB 1 add _ h2 SG C₂ hr₂)
      (adder_rowAction F dim n uB add _ (chainCtx_bind c dim n uB add)
        ⟨by omega, hua, by omega⟩ C₃ hr₃)
      (cc_rowAction F dim cm 1 rB 1 add _ h2 SG C₄ hr₄)
      (cpc_rowAction F dim uB (2 ^ n - 1) n _ h1 (by omega) C₅ hr₅)

/-- the `geSubRunway` row's action, read from the row alone -/
theorem sub_rowAction (F dim n cm rB uB add : Nat) (c : Ctx)
    (hc : Binds c (subBinds dim n cm rB uB add)) (G : SubGeom dim n cm rB uB add)
    (C : BaseCom dim) (hrow : Block rwSub newDefs (F + 3) c dim C) :
    PairAction C (fun z ↦ setRegN z add (n + 1) 0)
      (fun z ↦ word dim (subOutN n cm rB uB add z)) :=
  pairAction_of_blockR rwSub newDefs (F + 3) dim c C subP _ _ _ sub_binders sub_assumes
    sub_ensures (hc.get "dim" dim)
    (fun g _ z ↦ by
      have h := hc.word (by simp) g z
      exact subP_value (F + 2) _ (wordVar c g z) (h.get "n" n) (h.get "addBase" add))
    (fun g _ ↦ fullKet_out1 newDefs (F + 3) dim c subQ _ (hc.get "dim" dim) g (fun z ↦ by
      have h := hc.word (by simp) g z
      exact subQ_value (F + 1) _ (wordVar c g z) (h.get "n" n) (h.get "cm" cm)
        (h.get "rBase" rB) (h.get "uBase" uB) (h.get "addBase" add) G.hcn))
    (fun g _ ↦ fullKet_wires newDefs (F + 3) dim _ subQ (hc.get "dim" dim))
    (fun g ↦ sub_req _ _ (hc.amp g) G) hrow

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.sub_parsedCall
