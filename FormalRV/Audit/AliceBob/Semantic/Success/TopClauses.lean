import FormalRV.Audit.AliceBob.Semantic.Top.TopRow
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogAdmission

/-!
# The facts the success bound reads off the `requires` of `alicebob`

The row of `alicebob` (`Top/TopRow`, `abtrow`) states Gidney2025's top `requires` but for clauses 6
and 9. This module reads off `abtrow.requires` the facts that Gidney2025's success bound reads off
its own `requires`; none of them is clause 6 or clause 9.

* `ab_clause`: a clause of Gidney2025's `requires` at a position other than 6 and 9.
* `ab_top_num`: the numeric layout `TopNum u` of Gidney2025 (`Composition/Top/TopReq.top_num`);
  its fields are clauses 0, 1, 3, 10, 13 to 20, 23, 24, 29 to 31, 35 to 40, 43 and 46 to 51.
* `ab_analytic_top`: the Ekerå–Håstad parameter facts, clauses 32 to 34
  (`Composition/Top/TopRow3.analytic_top`).
* `ab_mtrunc_pos`, `ab_trunc_eq`, `ab_mask_fits`: the accumulator modulus is the truncated modulus
  `modN / 2^shT`, positive, above the mask and within the `f`-bit register: clauses 11, 12, 59, 60
  (`Contracts/HoareMaskAdmission`, `Composition/Success/MaskedStateDistance.mask_fits_of_top`).
* `ab_modN_gt_one`: `1 < modN`, from clauses 59 and 63 (`Primes/HoareDlogAdmission`).
* `ab_prime_values`: the widths and array values of each prime, clause 25
  (`Primes/HoarePrimeAdmission.prime_values_of_top`).
* `ab_table_powers`: every entry of the window table is a logarithm of its window product, clauses
  55 and 56 (`Primes/HoareDlogTables.top_table_powers`).
* `ab_exp_lt`, `ab_window_count`: `m < 2^(D - cl)` and `W1 ≤ m`, clauses 2 and 4.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Success

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.AliceBob.Semantic.Top
open ResourceProof (gDefs pAt_app_value)
open OnePrimeFramed (conj)
open HoareDlogTables (Tables)
open FormalRV.Shor.Witness (winProd)

/-- A clause of Gidney2025's top `requires` at a position other than 6 and 9 holds wherever the
`requires` of `alicebob` holds. -/
theorem ab_clause (F : Nat) (c : Ctx) (hr : SProp'.holds gDefs F c abtrow.requires) (n : Nat)
    (hn : n < 65 ∧ n ≠ 6 ∧ n ≠ 9 := by decide) :
    SProp'.holds gDefs F c (conj n trow.requires) :=
  abtrow_clause F c n hn.1 hn.2.1 hn.2.2 hr

/-! ### The numeric layout -/

/-- The numeric layout of Gidney2025's top row, from the `requires` of `alicebob`. -/
theorem ab_top_num (FL : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hr : SProp'.holds gDefs FL c abtrow.requires) : TopNum u := by
  have VC (s : String) := valN_var gDefs FL c s (u s) (hu s)
  have L (n : Nat) := evalF_lit_any gDefs FL c n
  have t0 : 2 ≤ u "cl" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "cl") (ab_clause FL c hr 0)
  have t1 : u "cl" ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (VC "cl") (VC "D") (ab_clause FL c hr 1)
  have t10 : 2 ≤ u "W3a" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "W3a") (ab_clause FL c hr 10)
  have t16 : 1 ≤ u "mx" := le_of_holds _ _ _ _ _ _ _ (L 1) (VC "mx") (ab_clause FL c hr 16)
  have t17 : 1 ≤ u "my" := le_of_holds _ _ _ _ _ _ _ (L 1) (VC "my") (ab_clause FL c hr 17)
  have t18 : 2 ≤ u "gradBits" :=
    le_of_holds _ _ _ _ _ _ _ (L 2) (VC "gradBits") (ab_clause FL c hr 18)
  have t46 := ab_clause FL c hr 46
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
    mW := le_of_holds _ _ _ _ _ _ _ (VC "m") (evalF_mul_nat _ _ _ _ _ _ _ (VC "W1") (VC "w1"))
      (ab_clause FL c hr 3)
    W3a2 := t10
    mb0 := lt_of_holds _ _ _ _ _ _ _ (L 0) (VC "maskBits") (ab_clause FL c hr 13)
    mbf := le_of_holds _ _ _ _ _ _ _ (VC "maskBits") (evalF_add_nat _ _ _ _ _ _ _ (VC "f") (L 1))
      (ab_clause FL c hr 14)
    mxy := eq_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "mx") (VC "my")) (VC "m")
      (ab_clause FL c hr 15)
    mx1 := t16, my1 := t17, g2 := t18
    w1 := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "w1") (ab_clause FL c hr 19)
    w3 := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "w3") (ab_clause FL c hr 20)
    f1 := le_of_holds _ _ _ _ _ _ _ (L 1) (VC "f") (ab_clause FL c hr 23)
    P0 := lt_of_holds _ _ _ _ _ _ _ (L 0) (VC "P") (ab_clause FL c hr 24)
    gb := eq_of_holds _ _ _ _ _ _ _ (VC "gradBase") (VC "dlogBase") (ab_clause FL c hr 29)
    gD := le_of_holds _ _ _ _ _ _ _ (VC "gradBits") (VC "D") (ab_clause FL c hr 30)
    topDim := le_of_holds _ _ _ _ _ _ _ (VC "top") (VC "dim") (ab_clause FL c hr 31)
    expDlog := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "expBase") (VC "m"))
      (VC "dlogBase") (ab_clause FL c hr 35)
    dlogAcc := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "dlogBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_add_nat _ _ _ _ _ _ _ (VC "D") (L 2)))) (VC "accBase")
      (ab_clause FL c hr 36)
    accRes := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "accBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_add_nat _ _ _ _ _ _ _ (VC "f") (L 2)))) (VC "resBase")
      (ab_clause FL c hr 37)
    resHelp := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "resBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_add_nat _ _ _ _ _ _ _ (VC "ell") (L 2)))) (VC "helpBase")
      (ab_clause FL c hr 38)
    helpAddr := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_add_nat _ _ _ _ _ _ _ (VC "ell") (L 2)))) (VC "addrBase")
      (ab_clause FL c hr 39)
    addrPP := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "addrBase") (VC "w1"))
      (VC "ppBase") (ab_clause FL c hr 40)
    ppTop := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "ppBase")
      (valN_pow _ _ _ _ _ _ _ (L 2) (VC "w1"))) (VC "top") (ab_clause FL c hr 43)
    cbv := cbv
    recs := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "top")
        (VC "cb")) (VC "mx")) sx) (VC "my")) sy) (VC "recBase") (ab_clause FL c hr 47)
    recTop := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "recBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (VC "P") (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (VC "W3a") (L 2) t10) (VC "W3b")) (L 2)))) (VC "recTop")
      (ab_clause FL c hr 48)
    recDim := le_of_holds _ _ _ _ _ _ _ (VC "recTop") (VC "dim") (ab_clause FL c hr 49)
    dlogDim := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (VC "dlogBase") (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (VC "D"))) (L 1)) (VC "dim")
      (ab_clause FL c hr 50)
    accDim := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (VC "accBase") (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_add_nat _ _ _ _ _ _ _ (VC "f") (L 1))))
      (L 1)) (VC "dim") (ab_clause FL c hr 51) }

/-- The Ekerå–Håstad parameter facts of the row: `2 ≤ mx - my` and `0 < ehLogD < 2^(mx - my)`. -/
theorem ab_analytic_top (FL : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c abtrow.requires) :
    2 ≤ u "mx" - u "my" ∧ 0 < u "ehLogD" ∧ u "ehLogD" < 2 ^ (u "mx" - u "my") := by
  have h32 := ab_clause FL c hr 32
  change SProp'.holds gDefs FL c (.cmp .le (.lit 2) (.sub (.var "mx") (.var "my"))) at h32
  simp only [SProp'.holds, CmpOp.rel, evalF_sub_any, evalF_var_any, evalF_lit_any, hu, toI,
    Complex.sub_re, Complex.natCast_re, Int.floor_natCast] at h32
  norm_num at h32
  have hm : 2 ≤ u "mx" - u "my" := by omega
  have hmxy : u "my" ≤ u "mx" := by omega
  have V (s : String) := valN_var gDefs FL c s (u s) (hu s)
  refine ⟨hm, lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (V "ehLogD") (ab_clause FL c hr 33),
    lt_of_holds _ _ _ _ _ _ _ (V "ehLogD") (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
      (valN_sub _ _ _ _ _ _ _ (V "mx") (V "my") hmxy)) (ab_clause FL c hr 34)⟩

/-- `m < 2^(D - cl)`: clause 2. -/
theorem ab_exp_lt (FL : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hr : SProp'.holds gDefs FL c abtrow.requires) : u "m" < 2 ^ (u "D" - u "cl") := by
  have N := ab_top_num FL c u hu hr
  have V (s : String) := valN_var gDefs FL c s (u s) (hu s)
  exact lt_of_holds _ _ _ _ _ _ _ (V "m")
    (valN_pow _ _ _ _ _ 2 (u "D" - u "cl") (evalF_lit_any _ _ _ _)
      (valN_sub _ _ _ _ _ _ _ (V "D") (V "cl") N.clD)) (ab_clause FL c hr 2)

/-- There are at most as many windows as exponent bits: `W1*w1 < m + w1` (clause 4) and
`2 ≤ w1`. -/
theorem ab_window_count (FL : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c abtrow.requires) :
    u "W1" ≤ u "m" := by
  have N := ab_top_num FL c u hu hr
  have V (s : String) := valN_var gDefs FL c s (u s) (hu s)
  exact HoareDlogBounds.windows_le_bits _ _ _ (by have := N.w1; omega)
    (lt_of_holds _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (V "W1") (V "w1"))
      (evalF_add_nat _ _ _ _ _ _ _ (V "m") (V "w1")) (ab_clause FL c hr 4))

/-! ### The accumulator modulus -/

/-- `0 < modN / 2^shT`: clause 59, `1 ≤ Mtrunc(modN, shT)`. -/
theorem ab_mtrunc_pos (F : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c abtrow.requires) : 0 < u "modN" / 2 ^ u "shT" :=
  HoareMaskAdmission.mtrunc_pos_of_holds F c u hu (ab_clause (F + 1) c hr 59)

/-- The accumulator modulus is the truncated modulus: clause 60, `trunc = Mtrunc(modN, shT)`. -/
theorem ab_trunc_eq (F : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c abtrow.requires) :
    u "trunc" = u "modN" / 2 ^ u "shT" :=
  eq_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "trunc"))
    (HoareMaskAdmission.truncated_modulus_value F c _ _ (hu "modN") (hu "shT"))
    (ab_clause (F + 1) c hr 60)

/-- The mask fits the accumulator modulus, which is positive and fits the accumulator:
clauses 11, 12, 59 and 60. -/
theorem ab_mask_fits (FL : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 1 ≤ FL) :
    0 < u "trunc" ∧ 2 ^ u "maskBits" ≤ u "trunc" ∧ u "trunc" ≤ 2 ^ u "f" := by
  obtain ⟨F, rfl⟩ : ∃ F, FL = F + 1 := ⟨FL - 1, by omega⟩
  have V (s : String) := valN_var gDefs (F + 1) c s (u s) (hu s)
  refine ⟨?_, ?_, ?_⟩
  · rw [ab_trunc_eq F c u hu hr]
    exact ab_mtrunc_pos F c u hu hr
  · exact le_of_holds _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (V "maskBits"))
      (V "trunc") (ab_clause (F + 1) c hr 11)
  · exact le_of_holds _ _ _ _ _ _ _ (V "trunc")
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (V "f")) (ab_clause (F + 1) c hr 12)

/-- `1 < modN`: at `modN ≤ 1` the source's `powMod(baseG, ehLogD, modN)` is `0`, so clause 63,
`powMod(baseG, ehLogD, modN) * baseH % modN = 1`, would read `0 = 1`; `modN = 0` is excluded by
clause 59. -/
theorem ab_modN_gt_one (F : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c abtrow.requires) : 1 < u "modN" := by
  by_contra hn
  have hle : u "modN" ≤ 1 := by omega
  have hpos : 0 < u "modN" := Nat.pos_of_div_pos (ab_mtrunc_pos F c u hu hr)
  have hs : SProp'.holds gDefs (F + 1) c
      (.cmp .eq (.mod (.mul (.app "powMod" [.var "baseG", .var "ehLogD", .var "modN"])
        (.var "baseH")) (.var "modN")) (.lit 1)) := ab_clause (F + 1) c hr 63
  have vr : SExpr.evalF gDefs (F + 1) c (.app "powMod" [.var "baseG", .var "ehLogD",
      .var "modN"]) = ((0 : ℕ) : ℂ) := by
    rw [HoarePrimeResidueValue.powMod_app_value_le_one F c _ _ _ (u "modN")
      (valN_var _ _ _ _ _ (hu "modN")) hle, Nat.cast_zero]
  have heq := eq_of_holds _ _ _ _ _ _ _
    (valN_mod gDefs (F + 1) c _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ vr (valN_var _ _ _ _ _ (hu "baseH")))
      (valN_var _ _ _ _ _ (hu "modN")) hpos)
    (evalF_lit_any _ _ _ _) hs
  rw [Nat.zero_mul, Nat.zero_mod] at heq
  exact absurd heq (by decide)

/-! ### The primes and the window table -/

/-- The prime fields of clause 25 that the arithmetic callees read. -/
theorem ab_prime_clause (F : Nat) (c : Ctx) (hr : SProp'.holds gDefs F c abtrow.requires) :
    SProp'.holds gDefs F c HoarePrimeAdmission.primeClause := by
  have h := ab_clause F c hr 25
  intro i hi
  have hp := h i hi
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩

/-- The widths and array values of each prime: `2 ≤ pAt(i)`, `pAt(i) - 1 < 2^cl`,
`pAt(i) ≤ 2^ell`, `Pmod[i] = pAt(i)` and `Pm1[i] = pAt(i) - 1`, at the instance's table. -/
theorem ab_prime_values (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c)
    (hr : SProp'.holds gDefs (F + 2) c abtrow.requires) :
    ∀ i < v "P", 2 ≤ T.pr i ∧ T.pr i - 1 < 2 ^ v "cl" ∧ T.pr i ≤ 2 ^ v "ell" ∧
      toN (c.lookupArr "Pmod" i) = T.pr i ∧ toN (c.lookupArr "Pm1" i) = T.pr i - 1 := by
  have hfields := ab_prime_clause (F + 2) c hr
  intro i hi
  have hi' : i < toN (SExpr.evalF gDefs (F + 2) c (.var "P")) := by
    simpa only [evalF_var_any, hv, toN_natCast] using! hi
  have hf := hfields i hi'
  let cc := c.withVar "i" (i : ℂ)
  have hpi := pAt_app_value F cc (.var "i") i
    (by simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]) T.pr hT.1
  have hcl : cc.lookupVar "cl" = (v "cl" : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar] using! hv "cl"
  have hell : cc.lookupVar "ell" = (v "ell" : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar] using! hv "ell"
  have hiVal : cc.lookupVar "i" = (i : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
  have hpowcl := valN_pow gDefs (F + 2) cc (.lit 2) (.var "cl") 2 (v "cl")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hcl)
  have hpowell := valN_pow gDefs (F + 2) cc (.lit 2) (.var "ell") 2 (v "ell")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hell)
  change SProp'.holds gDefs (F + 2) cc HoarePrimeAdmission.primeFields at hf
  have h2 : 2 ≤ T.pr i := le_of_holds _ _ _ _ _ 2 (T.pr i) (evalF_lit_any _ _ _ _) hpi
    (by simp only [HoarePrimeAdmission.primeFields] at hf; exact hf.1)
  have hp1 : 1 ≤ T.pr i := by omega
  simp only [HoarePrimeAdmission.primeFields, SProp'.holds, CmpOp.rel, hpi, hpowcl, hpowell,
    evalF_idx_any, evalF_var_any, evalF_sub_any, evalF_lit_any, hiVal, toN_natCast,
    ← Nat.cast_sub hp1, toI_natCast] at hf
  rcases hf with ⟨-, hclt, helt, hpm, hpm1⟩
  refine ⟨h2, by exact_mod_cast hclt, by exact_mod_cast helt, ?_, ?_⟩
  · exact congrArg Int.toNat hpm
  · exact congrArg Int.toNat hpm1

/-- Every entry of the window table is a logarithm of its window product, below `p - 1`, at every
prime index `i < P`: clauses 55 and 56. -/
theorem ab_table_powers (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c)
    (hp1 : ∀ i < v "P", 1 < T.pr i) (hn1 : 1 < v "modN")
    (hr : SProp'.holds gDefs (F + 4) c abtrow.requires) :
    ∀ i < v "P", ∀ j < v "W1", ∀ a < 2 ^ v "w1",
      T.dw ((i * v "W1" + j) * 2 ^ v "w1" + a) < T.pr i - 1 ∧
      T.gr i ^ T.dw ((i * v "W1" + j) * 2 ^ v "w1" + a) % T.pr i =
        winProd (v "baseG") (v "baseH") (v "modN") (v "w1") (v "mx") (v "m") j a % T.pr i := by
  have h55 : SProp'.holds gDefs (F + 4) c
      (HoareDlogTables.allEntries HoareDlogTables.entryBound) := ab_clause (F + 4) c hr 55
  have h56 : SProp'.holds gDefs (F + 4) c
      (HoareDlogTables.allEntries HoareDlogTables.entryLaw) := ab_clause (F + 4) c hr 56
  intro i hi j hj a ha
  have hc := HoareDlogTables.entryCtx_of c T v hT hv i j a
  exact ⟨(HoareDlogTables.entryBound_iff (F + 1) _ T i j a _ _ _ _ _ _ _ hc (hp1 i hi)).mp
      (HoareDlogTables.allEntries_at _ c v hv _ h55 i j a hi hj ha),
    (HoareDlogTables.entryLaw_iff F _ T i j a _ _ _ _ _ _ _ hc (hp1 i hi) hn1).mp
      (HoareDlogTables.allEntries_at _ c v hv _ h56 i j a hi hj ha)⟩

#verify_clean ab_clause
#verify_clean ab_top_num
#verify_clean ab_analytic_top
#verify_clean ab_mask_fits
#verify_clean ab_modN_gt_one
#verify_clean ab_prime_values
#verify_clean ab_table_powers

end FormalRV.Audit.AliceBob.Semantic.Success
