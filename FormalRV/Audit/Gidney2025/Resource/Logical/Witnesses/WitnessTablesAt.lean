/-
  FormalRV.Audit.Gidney2025.WitnessTablesAt — honest lookup tables at the admissibility witness
  point (`WitnessPoint.admCtx`), and the two table-law conjuncts of the parsed `spec gidney2025`
  `requires` (leaves 57 and 58) proved there.

  §1  the block functions: the value each table block must read back, spelled as the value lemmas
      of the `.prog`'s defines return it (`lookup1`, `lookup3cVal`, `lookup3aVal`,
      `lookup3aInvVal`, `lookup4Val`).
  §2  `tanfW` / `tbarW`: every block at base `t` holds `anfTab a W f` for its function `f`, so the
      `.prog`'s `lookupVal` reads back `f` (`WitnessTables.anfFoldN_anfTab`); `tbarW` is the
      transposed table `tbarOf` over `tanfW`.  Regions inside prime `i`'s stride `i*8192`:
        L1  `[0, 8)`        a = 2, W = 21   loop-1 windows `j < 2`
        L3c `[1024, 1040)`  a = 4, W = 17   `gpAt(i)^addr % pAt(i)`
        L3a `[1296, 2192)`  a = 4, W = 17   negated loop-3 windows `q = (u+2)*8 + k`
        L3b `[3072, 6656)`  a = 4, W = 17   the coherent pair's blocks `2*idx + cube`
        L4  `[7168, 7240)`  a = 2, W = 25   loop-4 contribution blocks `2*j + cube`
      and `0` elsewhere.  Leaf 58's top table is prime `2`'s L1 region.
  §3  the fuel-free evaluator `ev` and the value lemmas at fuel `F + 400`.
  §4  the parsed clauses, spelled out (`leaf57_eq`, `leaf58_eq` are `rfl`).
  §5  one lemma per clause, symbolic in every bound variable; §6 the two leaves.

  Every law is proved structurally for all indices at once.  No `sorry`, no `axiom`, no
  `native_decide`; `decide` only discharges string-literal name disequalities inside `ev`.
  `lookup3aInvVal` is evaluated over `gDefs` here (`lookup3aInv_gval`, the derivation of
  `HoareUnloop3Coherent.lookup3aInv_app_value`), so this file does not import the loop-3 pair.

  2026-10-01 (generalized source): the defines read the instance from the context (`Pmod`, `Gpr`,
  `DLG`, `DLH`, `modN`, `shT`); here they read the witness instance `WitnessPoint.admTables`
  (`Good.tab`), so the block functions are stated at `admTables`, `modN = 765770679491`, `shT = 20`.
-/
import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.WitnessPoint
import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.WitnessTables
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Lookup
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3Values
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareContributionValues

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000

namespace FormalRV.Audit.Gidney2025.WitnessTablesAt

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail (bitN toN_cast valN_mod valN_sub valN_mul valN_pow valN_lit
  valN_shr holds_eq holds_lt holds_le bit_value_gen)
open FormalRV.Audit.Gidney2025.WitnessPoint
open FormalRV.Audit.Gidney2025.WitnessTables (anfTab anfFoldN_anfTab tbarOf tbarOf_bitN)
open FormalRV.Audit.Gidney2025.AnfFold (anfFuel lookupVal_value_at)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs pAtN pAt_app_value)
open FormalRV.Audit.Gidney2025.HoarePrimeArithmetic
  (gpAtN gpAt_app_value powMod_app_value prime_table_facts)
open FormalRV.Audit.Gidney2025.HoareLoop1Lookup (lookupSum lookup1_app_value)
open FormalRV.Audit.Gidney2025.HoareLoop3Values (lookup3c_app_value lookup3a_app_value)
open FormalRV.Audit.Gidney2025.HoareContributionValues
  (windowContribution windowContribution_le lookup4_app_value modInv_app_value)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)

/-! ## §1  The block functions -/

/-- the `lookup3aVal(w3, i, j, k, addr)` value at `w3 = 2` -/
def v3a (i j k a : Nat) : Nat :=
  ((a % 2 ^ 2 * 2 ^ (k * 2)) % pAtN i * ((gpAtN i) ^ ((a / 2 ^ 2) * 2 ^ (j * 2)) % pAtN i))
    % pAtN i

/-- the `lookup3aInvVal(w3, i, j, k, addr)` value at `w3 = 2` -/
def v3inv (i j k a : Nat) : Nat :=
  ((a % 2 ^ 2 * 2 ^ (k * 2)) % pAtN i *
    (((gpAtN i) ^ (pAtN i - 2) % pAtN i) ^ ((a / 2 ^ 2) * 2 ^ (j * 2)) % pAtN i)) % pAtN i

/-- L1 block `j` of prime `i`: the `lookup1(P, mx, D, w1, i, j, ·)` sum (reduced by the fold) -/
def f1 (i j : Nat) : Nat → Nat := lookupSum admTables 2 2 3 1 21 2 i j

/-- L3c block of prime `i`: `lookup3cVal(i, addr)` -/
def f3c (i a : Nat) : Nat := gpAtN i ^ a % pAtN i

/-- L3a block `q = j*8 + k`: the negated loop-3 window `(2^17 - (p - v) % p) % 2^17` -/
def f3a (i q a : Nat) : Nat := (2 ^ 17 - (pAtN i - v3a i (q / 8) (q % 8) a) % pAtN i) % 2 ^ 17

/-- the coherent pair's cube-1 word at `idx = t*16 + r`: the inverse window for `r < 8`, the
negated forward window `(p - v) % p` for `r ≥ 8` -/
def f3b1 (i idx a : Nat) : Nat :=
  if idx % 16 < 8 then v3inv i (idx / 16) (idx % 16) a
  else (pAtN i - v3a i (idx / 16) (idx % 16 - 8) a) % pAtN i

/-- L3b block `q = 2*idx + cube`: cube 1 is `f3b1`, cube 0 its complement `(2^17 - (p - ·))` -/
def f3b (i q a : Nat) : Nat :=
  if q % 2 = 1 then f3b1 i (q / 2) a else (2 ^ 17 - (pAtN i - f3b1 i (q / 2) a)) % 2 ^ 17

/-- the `lookup4Val(w4, i, j, addr)` value at the witness instance (`P = 2`, `w4 = 2`) -/
def wc4 (i j a : Nat) : Nat := windowContribution admTables 2 765770679491 20 2 i j a

theorem wc4_le (i j a : Nat) : wc4 i j a ≤ 730294 := by
  have h := windowContribution_le admTables 2 765770679491 20 2 i j a
  have h2 : 765770679491 / 2 ^ 20 - 1 = 730294 := by norm_num
  unfold wc4; omega

/-- L4 block `q = 2*j + cube` of the truncated contribution `wc = lookup4Val(w4, i, j, addr)` -/
def f4 (i q a : Nat) : Nat :=
  if q % 2 = 0 then
    (2 ^ 25 - (14000000 - wc4 i (q / 2) a) % 14000000) % 2 ^ 25
  else 2 ^ 25 - (14000000 - (14000000 - wc4 i (q / 2) a) % 14000000)

theorem pAtN_pos (i : Nat) : 0 < pAtN i := by
  unfold pAtN; split_ifs <;> norm_num

theorem pAtN_le (i : Nat) : pAtN i ≤ 65536 := by
  unfold pAtN; split_ifs <;> norm_num

theorem pAtN_le17 (i : Nat) : pAtN i ≤ 2 ^ 17 := (pAtN_le i).trans (by norm_num)

theorem lt17 {x i : Nat} (h : x < pAtN i) : x < 2 ^ 17 := lt_of_lt_of_le h (pAtN_le17 i)

theorem v3a_lt (i j k a : Nat) : v3a i j k a < pAtN i := Nat.mod_lt _ (pAtN_pos i)

theorem v3inv_lt (i j k a : Nat) : v3inv i j k a < pAtN i := Nat.mod_lt _ (pAtN_pos i)

theorem f3b1_lt (i idx a : Nat) : f3b1 i idx a < pAtN i := by
  unfold f3b1
  split_ifs
  · exact v3inv_lt _ _ _ _
  · exact Nat.mod_lt _ (pAtN_pos i)

theorem f3b_c1 (i idx a : Nat) : f3b i (2 * idx + 1) a = f3b1 i idx a := by
  unfold f3b
  rw [if_pos (show (2 * idx + 1) % 2 = 1 by omega), show (2 * idx + 1) / 2 = idx by omega]

theorem f3b_c0 (i idx a : Nat) :
    f3b i (2 * idx) a = (2 ^ 17 - (pAtN i - f3b1 i idx a)) % 2 ^ 17 := by
  unfold f3b
  rw [if_neg (show ¬ (2 * idx % 2 = 1) by omega), show 2 * idx / 2 = idx by omega]

theorem f3b1_lo (i t r a : Nat) (hr : r < 8) : f3b1 i (t * 16 + r) a = v3inv i t r a := by
  unfold f3b1
  rw [if_pos (show (t * 16 + r) % 16 < 8 by omega), show (t * 16 + r) / 16 = t by omega,
    show (t * 16 + r) % 16 = r by omega]

theorem f3b1_hi (i t r a : Nat) (hr : r < 8) :
    f3b1 i (t * 16 + 8 + r) a = (pAtN i - v3a i t r a) % pAtN i := by
  unfold f3b1
  rw [if_neg (show ¬ ((t * 16 + 8 + r) % 16 < 8) by omega),
    show (t * 16 + 8 + r) / 16 = t by omega, show (t * 16 + 8 + r) % 16 - 8 = r by omega]

/-! ## §2  The tables -/

/-- ★ offset `r` of prime `i`'s stride: the ANF word of the block `r` falls in, or `0`. -/
noncomputable def tanfAt (i r : Nat) : Nat :=
  if r < 8 then anfTab 2 21 (f1 i (r / 4)) (r % 4)
  else if 1024 ≤ r ∧ r < 1040 then anfTab 4 17 (f3c i) (r - 1024)
  else if 1296 ≤ r ∧ r < 2192 then anfTab 4 17 (f3a i ((r - 1040) / 16)) ((r - 1040) % 16)
  else if 3072 ≤ r ∧ r < 6656 then anfTab 4 17 (f3b i ((r - 2048) / 16)) ((r - 2048) % 16)
  else if 7168 ≤ r ∧ r < 7240 then anfTab 2 25 (f4 i ((r - 7168) / 4)) ((r - 7168) % 4)
  else 0

/-- ★ THE WITNESS `Tanf`: entry `x` is offset `x % 8192` of prime `x / 8192`'s stride. -/
noncomputable def tanfW (x : Nat) : Nat := tanfAt (x / 8192) (x % 8192)

/-- the split width of a phase block: `w4 // 2 = 1` for the loop-4 bases, `w3 = 2` otherwise -/
def hOfW (base : Nat) : Nat := if 7168 ≤ base % 8192 then 1 else 2

/-- ★ THE WITNESS `Tbar`: the transposed phase table over `tanfW`. -/
noncomputable def tbarW : Nat → Nat := tbarOf hOfW 4 tanfW

theorem tanfW_at (i r : Nat) (hr : r < 8192) : tanfW (i * 8192 + r) = tanfAt i r := by
  unfold tanfW
  rw [show (i * 8192 + r) / 8192 = i by omega, show (i * 8192 + r) % 8192 = r by omega]

theorem tanfAt_L1 (i r : Nat) (h : r < 8) :
    tanfAt i r = anfTab 2 21 (f1 i (r / 4)) (r % 4) := by
  unfold tanfAt; rw [if_pos h]

theorem tanfAt_L3c (i r : Nat) (h1 : 1024 ≤ r) (h2 : r < 1040) :
    tanfAt i r = anfTab 4 17 (f3c i) (r - 1024) := by
  unfold tanfAt; split_ifs <;> omega

theorem tanfAt_L3a (i r : Nat) (h1 : 1296 ≤ r) (h2 : r < 2192) :
    tanfAt i r = anfTab 4 17 (f3a i ((r - 1040) / 16)) ((r - 1040) % 16) := by
  unfold tanfAt; split_ifs <;> omega

theorem tanfAt_L3b (i r : Nat) (h1 : 3072 ≤ r) (h2 : r < 6656) :
    tanfAt i r = anfTab 4 17 (f3b i ((r - 2048) / 16)) ((r - 2048) % 16) := by
  unfold tanfAt; split_ifs <;> omega

theorem tanfAt_L4 (i r : Nat) (h1 : 7168 ≤ r) (h2 : r < 7240) :
    tanfAt i r = anfTab 2 25 (f4 i ((r - 7168) / 4)) ((r - 7168) % 4) := by
  unfold tanfAt; split_ifs <;> omega

theorem tab_L1 (i j : Nat) (hj : j < 2) :
    ∀ s, s < 2 ^ 2 → tanfW (i * 8192 + j * 4 + s) = anfTab 2 21 (f1 i j) s := by
  intro s hs
  have hs' : s < 4 := by simpa using hs
  rw [show i * 8192 + j * 4 + s = i * 8192 + (j * 4 + s) by omega, tanfW_at i _ (by omega),
    tanfAt_L1 i _ (by omega), show (j * 4 + s) / 4 = j by omega,
    show (j * 4 + s) % 4 = s by omega]

theorem tab_L3c (i : Nat) :
    ∀ s, s < 2 ^ 4 → tanfW (i * 8192 + 1024 + s) = anfTab 4 17 (f3c i) s := by
  intro s hs
  have hs' : s < 16 := by simpa using hs
  rw [show i * 8192 + 1024 + s = i * 8192 + (1024 + s) by omega, tanfW_at i _ (by omega),
    tanfAt_L3c i _ (by omega) (by omega), show 1024 + s - 1024 = s by omega]

theorem tab_L3a (i q : Nat) (h1 : 16 ≤ q) (h2 : q < 72) :
    ∀ s, s < 2 ^ 4 → tanfW (i * 8192 + 1040 + q * 16 + s) = anfTab 4 17 (f3a i q) s := by
  intro s hs
  have hs' : s < 16 := by simpa using hs
  rw [show i * 8192 + 1040 + q * 16 + s = i * 8192 + (1040 + q * 16 + s) by omega,
    tanfW_at i _ (by omega), tanfAt_L3a i _ (by omega) (by omega),
    show (1040 + q * 16 + s - 1040) / 16 = q by omega,
    show (1040 + q * 16 + s - 1040) % 16 = s by omega]

theorem tab_L3b (i q : Nat) (h1 : 64 ≤ q) (h2 : q < 288) :
    ∀ s, s < 2 ^ 4 → tanfW (i * 8192 + 2048 + q * 16 + s) = anfTab 4 17 (f3b i q) s := by
  intro s hs
  have hs' : s < 16 := by simpa using hs
  rw [show i * 8192 + 2048 + q * 16 + s = i * 8192 + (2048 + q * 16 + s) by omega,
    tanfW_at i _ (by omega), tanfAt_L3b i _ (by omega) (by omega),
    show (2048 + q * 16 + s - 2048) / 16 = q by omega,
    show (2048 + q * 16 + s - 2048) % 16 = s by omega]

theorem tab_L4 (i q : Nat) (h : q < 18) :
    ∀ s, s < 2 ^ 2 → tanfW (i * 8192 + 7168 + q * 4 + s) = anfTab 2 25 (f4 i q) s := by
  intro s hs
  have hs' : s < 4 := by simpa using hs
  rw [show i * 8192 + 7168 + q * 4 + s = i * 8192 + (7168 + q * 4 + s) by omega,
    tanfW_at i _ (by omega), tanfAt_L4 i _ (by omega) (by omega),
    show (7168 + q * 4 + s - 7168) / 4 = q by omega,
    show (7168 + q * 4 + s - 7168) % 4 = s by omega]

theorem hOfW_lo (base : Nat) (h : base % 8192 < 7168) : 2 ^ hOfW base = 4 := by
  unfold hOfW; rw [if_neg (show ¬ (7168 ≤ base % 8192) by omega)]; rfl

theorem hOfW_hi (base : Nat) (h : 7168 ≤ base % 8192) : 2 ^ hOfW base = 2 := by
  unfold hOfW; rw [if_pos h]; rfl

/-! ## §3  The evaluator and the value lemmas at fuel `F + 400` -/

theorem lv_withVar_self (c : Ctx) (s : String) (x : ℂ) : (c.withVar s x).lookupVar s = x := by
  simp [Ctx.withVar, Ctx.lookupVar]

/-- a name bound by `withVar` shadows only itself -/
theorem lv_withVar_ne (c : Ctx) (s t : String) (x : ℂ) (h : s ≠ t) :
    (c.withVar t x).lookupVar s = c.lookupVar s := by
  have h' : (t == s) = false := by simpa [beq_iff_eq] using Ne.symm h
  simp [Ctx.withVar, Ctx.lookupVar, h']

theorem ev_pow (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.pow a b) = SExpr.evalF de f c a ^ toI (SExpr.evalF de f c b) := by
  simp [SExpr.evalF]

theorem natCast_sub_of_le (x y : Nat) (h : y ≤ x) :
    ((x : ℂ) - (y : ℂ)) = ((x - y : Nat) : ℂ) := by
  rw [Nat.cast_sub h]

abbrev sv (s : String) : SExpr := .var s
abbrev sl (n : Nat) : SExpr := .lit n

def eIPS : SExpr := (.mul (sv "i") (sv "primeStride"))
def eEll1 : SExpr := (.add (sv "ell") (sl 1))
def eF1 : SExpr := (.add (sv "f") (sl 1))
def ePAt : SExpr := (.app "pAt" [(sv "i")])
def eW3x2 : SExpr := (.mul (sl 2) (sv "w3"))
def eP16 : SExpr := (.pow (sl 2) eW3x2)
def eT : SExpr := (.sub (.sub (sv "W3a") (sl 1)) (sv "u2"))
def eB1 : SExpr :=
  (.add
    (.add eIPS (sv "offL3b"))
    (.mul
      (.mul
        (sl 2)
        (.sub (.sub (.add (.mul eT (.mul (sl 2) (sv "W3b"))) (sv "W3b")) (sl 1)) (sv "k2")))
      eP16))
def eB2 : SExpr :=
  (.add
    (.add eIPS (sv "offL3b"))
    (.mul
      (.mul
        (sl 2)
        (.sub
          (.sub (.add (.add (.mul eT (.mul (sl 2) (sv "W3b"))) (sv "W3b")) (sv "W3b")) (sl 1))
          (sv "k2")))
      eP16))

/-- ★ evaluate a fuel-free arithmetic `SExpr` in a witness context to a natural number: every
subtraction is discharged as a natural one by `omega`, then the two sides compare in `ℕ`. -/
macro "ev" : tactic => `(tactic| (simp (disch := first | omega | decide) only [evalF_add_any,
    evalF_mul_any, evalF_sub_any, evalF_var_any, evalF_lit_any, ev_pow, evalF_fdiv_any,
    lv_withVar_self, lv_withVar_ne, sv, sl,
    adm_P, adm_W1, adm_w1, adm_D, adm_w3, adm_W3a, adm_W3b, adm_ell, adm_w4, adm_W4, adm_f,
    adm_trunc, adm_primeStride, adm_offL1, adm_offL3b, adm_offL3c, adm_offL4, adm_mx,
    toI_natCast, zpow_natCast, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_pow, natCast_sub_of_le,
    Nat.cast_inj, Nat.cast_eq_zero, ← Int.ofNat_fdiv, Int.cast_natCast, eIPS, eEll1, eF1, eW3x2,
    eP16, eT, eB1, eB2, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv,
    Nat.reducePow, Nat.reduceEqDiff, reduceIte] <;> omega))

/-- the witness contexts carry the witness tables -/
structure Good (c : Ctx) : Prop where
  tanf : ∀ j, c.lookupArr "Tanf" j = ((tanfW j : Nat) : ℂ)
  tbar : ∀ j, c.lookupArr "Tbar" j = ((tbarW j : Nat) : ℂ)
  tab : admTables.At c

theorem good0 : Good (admCtx tanfW tbarW) :=
  ⟨adm_Tanf tanfW tbarW, adm_Tbar tanfW tbarW, adm_tables tanfW tbarW⟩

theorem Good.wv {c : Ctx} (h : Good c) (s : String) (x : ℂ) : Good (c.withVar s x) :=
  ⟨h.tanf, h.tbar, h.tab⟩

theorem pAtN_one_lt (i : Nat) : 1 < admTables.pr i := (prime_table_facts i).1.one_lt

theorem holds_allLt (de : DefEnv) (fu : Nat) (c : Ctx) (x : String) (bd : SExpr) (bo : SProp')
    (n : Nat) (hbd : SExpr.evalF de fu c bd = ((n : Nat) : ℂ))
    (h : ∀ k, k < n → SProp'.holds de fu (c.withVar x (k : ℂ)) bo) :
    SProp'.holds de fu c (.allLt x bd bo) := by
  intro k hk
  rw [hbd, toN_cast] at hk
  exact h k hk

theorem holds_and {de : DefEnv} {fu : Nat} {c : Ctx} {l r : SProp'}
    (h1 : SProp'.holds de fu c l) (h2 : SProp'.holds de fu c r) :
    SProp'.holds de fu c (.and l r) := And.intro h1 h2

theorem fuel4 : anfFuel 4 17 (2 ^ 4) + 2 ≤ 400 := by unfold anfFuel; norm_num
theorem fuel21 : anfFuel 2 21 (2 ^ 2) + 2 ≤ 400 := by unfold anfFuel; norm_num
theorem fuel25 : anfFuel 2 25 (2 ^ 2) + 2 ≤ 400 := by unfold anfFuel; norm_num

/-- ★ a `lookupVal` over a block holding `anfTab a W g` reads back `g addr % 2^W`. -/
theorem lv_read (F : Nat) (c : Ctx) (harr : ∀ j, c.lookupArr "Tanf" j = ((tanfW j : Nat) : ℂ))
    (a W tOff addr : Nat) (g : Nat → Nat) (hF : anfFuel a W (2 ^ a) + 2 ≤ 400)
    (htab : ∀ s, s < 2 ^ a → tanfW (tOff + s) = anfTab a W g s) (haddr : addr < 2 ^ a)
    (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = (a : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = (W : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = (tOff : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (addr : ℂ)) :
    SExpr.evalF gDefs (F + 400) c (.app "lookupVal" [Ae, We, Te, ADe])
      = ((g addr % 2 ^ W : Nat) : ℂ) := by
  obtain ⟨G, hG⟩ : ∃ G, F + 400 = G + anfFuel a W (2 ^ a) + 2 :=
    ⟨F + 400 - (anfFuel a W (2 ^ a) + 2), by omega⟩
  rw [hG, lookupVal_value_at tanfW a W tOff addr G c harr Ae We Te ADe hA hW hT hAD,
    anfFoldN_anfTab tanfW a W tOff g htab addr haddr]

theorem pAt_400 (F : Nat) (c : Ctx) (hc : Good c) (iE : SExpr) (i : Nat)
    (hi : ∀ f, SExpr.evalF gDefs f c iE = (i : ℂ)) :
    SExpr.evalF gDefs (F + 400) c (.app "pAt" [iE]) = ((pAtN i : Nat) : ℂ) := by
  have h := pAt_app_value (F + 398) c iE i (hi _) pAtN hc.tab.1
  rwa [show F + 398 + 2 = F + 400 by omega] at h

theorem lookup1_400 (F : Nat) (c : Ctx) (hc : Good c) (P M D W I J A : SExpr)
    (p mx my d i j a : Nat)
    (hmx : c.lookupVar "mx" = (mx : ℂ)) (hmy : c.lookupVar "my" = (my : ℂ))
    (hP : ∀ f, SExpr.evalF gDefs f c P = (p : ℂ)) (hM : ∀ f, SExpr.evalF gDefs f c M = (mx : ℂ))
    (hD : ∀ f, SExpr.evalF gDefs f c D = (d : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((2 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 400) c (.app "lookup1" [P, M, D, W, I, J, A])
      = ((lookupSum admTables 2 p mx my d 2 i j a % 2 ^ d : Nat) : ℂ) := by
  have h := lookup1_app_value (F + 391) c P M D W I J A p mx d 2 i j a admTables hc.tab my
    hmx hmy (hP _) (hM _) (hD _)
    (hW _) (hI _) (hJ _) (hA _)
  rwa [show F + 391 + 2 + 7 = F + 400 by omega] at h

theorem lookup3c_400 (F : Nat) (c : Ctx) (hc : Good c) (I A : SExpr) (i a : Nat)
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 400) c (.app "lookup3cVal" [I, A]) = ((f3c i a : Nat) : ℂ) := by
  have h := lookup3c_app_value (F + 396) c I A i a (hI _) (hA _) admTables hc.tab
    (pAtN_one_lt i)
  rw [show F + 396 + 4 = F + 400 by omega] at h
  exact h

theorem lookup3a_400 (F : Nat) (c : Ctx) (hc : Good c) (W I J K A : SExpr) (i j k a : Nat)
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((2 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hK : ∀ f, SExpr.evalF gDefs f c K = (k : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 400) c (.app "lookup3aVal" [W, I, J, K, A])
      = ((v3a i j k a : Nat) : ℂ) := by
  have h := lookup3a_app_value (F + 396) c W I J K A 2 i j k a (hW _) (hI _) (hJ _) (hK _) (hA _)
    admTables hc.tab (pAtN_one_lt i)
  rw [show F + 396 + 4 = F + 400 by omega] at h
  exact h

/-- the parsed `lookup3aInvVal` define (the coherent pair's inverse window) -/
theorem g_inv_lookup : gDefs.find? (fun q ↦ q.1 == "lookup3aInvVal") =
    some ("lookup3aInvVal", ⟨["wW", "i", "j", "k", "addr"], [],
      .mod (.mul (.mod (.mul (.mod (.var "addr") (.pow (.lit 2) (.var "wW")))
        (.pow (.lit 2) (.mul (.var "k") (.var "wW")))) (.app "pAt" [.var "i"]))
        (.app "powMod" [.app "modInv" [.app "gpAt" [.var "i"], .app "pAt" [.var "i"]],
          .mul (.shr (.var "addr") (.var "wW"))
            (.pow (.lit 2) (.mul (.var "j") (.var "wW"))),
          .app "pAt" [.var "i"]])) (.app "pAt" [.var "i"])⟩) := rfl

/-- `lookup3aInvVal` over `gDefs` — `HoareUnloop3Coherent.lookup3aInv_app_value`'s derivation,
read directly off the production table (`l3Defs` parses the same `.prog`). -/
theorem lookup3aInv_gval (F : Nat) (c : Ctx) (hc : Good c) (W I J K A : SExpr) (w i j k a : Nat)
    (hw : SExpr.evalF gDefs (F + 5) c W = (w : ℂ))
    (hi : SExpr.evalF gDefs (F + 5) c I = (i : ℂ))
    (hj : SExpr.evalF gDefs (F + 5) c J = (j : ℂ))
    (hk : SExpr.evalF gDefs (F + 5) c K = (k : ℂ))
    (ha : SExpr.evalF gDefs (F + 5) c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 6) c (.app "lookup3aInvVal" [W, I, J, K, A]) =
      (((a % 2 ^ w * 2 ^ (k * w)) % pAtN i *
        (((gpAtN i) ^ (pAtN i - 2) % pAtN i) ^ ((a / 2 ^ w) * 2 ^ (j * w)) % pAtN i)) %
          pAtN i : Nat) := by
  rw [evalF_app_any gDefs (F + 5) c "lookup3aInvVal" "lookup3aInvVal" [W, I, J, K, A] _
    g_inv_lookup]
  simp only [List.map_cons, List.map_nil, hw, hi, hj, hk, ha]
  let cc : Ctx := { c with vars := [("wW", (w : ℂ)), ("i", (i : ℂ)),
    ("j", (j : ℂ)), ("k", (k : ℂ)), ("addr", (a : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 5) cc _ = _
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vw (f : Nat) : SExpr.evalF gDefs f cc (.var "wW") = (w : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (a : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vj (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vk (f : Nat) : SExpr.evalF gDefs f cc (.var "k") = (k : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have hp := (prime_table_facts i).1.one_lt
  have vp (f : Nat) : SExpr.evalF gDefs (f + 2) cc (.app "pAt" [.var "i"]) =
      ((pAtN i : Nat) : ℂ) := pAt_app_value f cc (.var "i") i (vi _) pAtN hc.tab.1
  have vg (f : Nat) : SExpr.evalF gDefs (f + 2) cc (.app "gpAt" [.var "i"]) =
      ((gpAtN i : Nat) : ℂ) := gpAt_app_value f cc (.var "i") i (vi _) gpAtN hc.tab.2.1
  have vtw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.var "wW") 2 w
    (valN_lit _ _ _ _) (vw f)
  have vkw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.mul (.var "k") (.var "wW"))
    2 (k * w) (valN_lit _ _ _ _) (valN_mul _ _ _ _ _ _ _ (vk f) (vw f))
  have vjw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.mul (.var "j") (.var "wW"))
    2 (j * w) (valN_lit _ _ _ _) (valN_mul _ _ _ _ _ _ _ (vj f) (vw f))
  have vinv := modInv_app_value (F + 2) cc _ _ (gpAtN i) (pAtN i) (vg (F + 1)) (vp (F + 1)) hp
  have vsh : SExpr.evalF gDefs (F + 4) cc (.shr (.var "addr") (.var "wW")) =
      ((a / 2 ^ w : Nat) : ℂ) :=
    valN_shr gDefs (F + 4) cc _ _ _ _ (va _) (vw _)
  have vpow := powMod_app_value (F + 4) cc _ _ _ ((gpAtN i) ^ (pAtN i - 2) % pAtN i)
    ((a / 2 ^ w) * 2 ^ (j * w)) (pAtN i) vinv
    (valN_mul _ _ _ _ _ _ _ vsh (vjw _)) (vp (F + 2)) hp
  exact valN_mod _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _
    (valN_mul _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (va _) (vtw _) (Nat.two_pow_pos _))
      (vkw _)) (vp (F + 3)) (by omega)) vpow) (vp (F + 3)) (by omega)

theorem lookup3aInv_400 (F : Nat) (c : Ctx) (hc : Good c) (W I J K A : SExpr) (i j k a : Nat)
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((2 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hK : ∀ f, SExpr.evalF gDefs f c K = (k : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 400) c (.app "lookup3aInvVal" [W, I, J, K, A])
      = ((v3inv i j k a : Nat) : ℂ) := by
  have h := lookup3aInv_gval (F + 394) c hc W I J K A 2 i j k a (hW _) (hI _) (hJ _) (hK _)
    (hA _)
  rw [show F + 394 + 6 = F + 400 by omega] at h
  exact h

theorem lookup4_400 (F : Nat) (c : Ctx) (hc : Good c) (W I J A : SExpr) (i j a : Nat)
    (hP : c.lookupVar "P" = ((2 : Nat) : ℂ))
    (hN : c.lookupVar "modN" = ((765770679491 : Nat) : ℂ))
    (ht : c.lookupVar "shT" = ((20 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((2 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 400) c (.app "lookup4Val" [W, I, J, A])
      = ((wc4 i j a : Nat) : ℂ) := by
  have h := lookup4_app_value (F + 393) c W I J A 2 i j a admTables hc.tab 2 765770679491 20
    hP hN ht (hW _) (hI _) (hJ _) (hA _)
  rwa [show F + 393 + 2 + 5 = F + 400 by omega] at h

/-- `(2^w - (p - v) % p) % 2^w` -/
theorem val_negmod (fu : Nat) (c : Ctx) (E P V : SExpr) (w p v : Nat)
    (hE : SExpr.evalF gDefs fu c (.pow (sl 2) E) = ((2 ^ w : Nat) : ℂ))
    (hP : SExpr.evalF gDefs fu c P = (p : ℂ)) (hV : SExpr.evalF gDefs fu c V = (v : ℂ))
    (hp : 0 < p) (hpw : p ≤ 2 ^ w) (hv : v ≤ p) :
    SExpr.evalF gDefs fu c (.mod (.sub (.pow (sl 2) E) (.mod (.sub P V) P)) (.pow (sl 2) E))
      = (((2 ^ w - (p - v) % p) % 2 ^ w : Nat) : ℂ) :=
  valN_mod _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hE
    (valN_mod _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hP hV hv) hP hp)
    ((Nat.mod_lt _ hp).le.trans hpw)) hE (Nat.two_pow_pos w)

/-- `2^w - (t - (t - v) % t)` -/
theorem val_subsubmod (fu : Nat) (c : Ctx) (E T V : SExpr) (w t v : Nat)
    (hE : SExpr.evalF gDefs fu c (.pow (sl 2) E) = ((2 ^ w : Nat) : ℂ))
    (hT : SExpr.evalF gDefs fu c T = (t : ℂ)) (hV : SExpr.evalF gDefs fu c V = (v : ℂ))
    (ht : 0 < t) (htw : t ≤ 2 ^ w) (hv : v ≤ t) :
    SExpr.evalF gDefs fu c (.sub (.pow (sl 2) E) (.sub T (.mod (.sub T V) T)))
      = ((2 ^ w - (t - (t - v) % t) : Nat) : ℂ) :=
  valN_sub _ _ _ _ _ _ _ hE (valN_sub _ _ _ _ _ _ _ hT
    (valN_mod _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hT hV hv) hT ht) (Nat.mod_lt _ ht).le)
    ((Nat.sub_le _ _).trans htw)

/-- `(p - v) % p` -/
theorem val_modsub (fu : Nat) (c : Ctx) (P V : SExpr) (p v : Nat)
    (hP : SExpr.evalF gDefs fu c P = (p : ℂ)) (hV : SExpr.evalF gDefs fu c V = (v : ℂ))
    (hp : 0 < p) (hv : v ≤ p) :
    SExpr.evalF gDefs fu c (.mod (.sub P V) P) = (((p - v) % p : Nat) : ℂ) :=
  valN_mod _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hP hV hv) hP hp

/-- `(2^w - (p - l)) % 2^w` -/
theorem val_compl (fu : Nat) (c : Ctx) (E P L : SExpr) (w p l : Nat)
    (hE : SExpr.evalF gDefs fu c (.pow (sl 2) E) = ((2 ^ w : Nat) : ℂ))
    (hP : SExpr.evalF gDefs fu c P = (p : ℂ)) (hL : SExpr.evalF gDefs fu c L = (l : ℂ))
    (hpw : p ≤ 2 ^ w) (hl : l ≤ p) :
    SExpr.evalF gDefs fu c (.mod (.sub (.pow (sl 2) E) (.sub P L)) (.pow (sl 2) E))
      = (((2 ^ w - (p - l)) % 2 ^ w : Nat) : ℂ) :=
  valN_mod _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hE (valN_sub _ _ _ _ _ _ _ hP hL hl)
    ((Nat.sub_le _ _).trans hpw)) hE (Nat.two_pow_pos w)

/-- ★ the transposed-table bit law at a block `base` whose split multiplier is `m = 2^h`. -/
theorem bit_law (F : Nat) (c : Ctx) (hc : Good c) (TbE TaE bE mHE : SExpr)
    (base b mL mH m : Nat) (hm : 2 ^ hOfW base = m) (hmL : mL < m)
    (hr : b * m + mL < 4096) (hmH : mH < 4)
    (hTb : ∀ f, SExpr.evalF gDefs f c TbE = ((base * 4096 + b * m + mL : Nat) : ℂ))
    (hTa : ∀ f, SExpr.evalF gDefs f c TaE = ((base + mL + m * mH : Nat) : ℂ))
    (hb : ∀ f, SExpr.evalF gDefs f c bE = (b : ℂ))
    (hmHE : ∀ f, SExpr.evalF gDefs f c mHE = (mH : ℂ)) :
    SProp'.holds gDefs (F + 400) c
      (.cmp .eq (.app "bit" [.idx "Tbar" TbE, mHE]) (.app "bit" [.idx "Tanf" TaE, bE])) := by
  have h1 : ∀ f, SExpr.evalF gDefs f c (.idx "Tbar" TbE)
      = ((tbarW (base * 4096 + b * m + mL) : Nat) : ℂ) := by
    intro f; rw [evalF_idx_any, hTb, toN_cast]; exact hc.tbar _
  have h2 : ∀ f, SExpr.evalF gDefs f c (.idx "Tanf" TaE)
      = ((tanfW (base + mL + m * mH) : Nat) : ℂ) := by
    intro f; rw [evalF_idx_any, hTa, toN_cast]; exact hc.tanf _
  have hlaw := tbarOf_bitN hOfW 4 tanfW base b mL mH (by rw [hm]; exact hmL)
    (by rw [hm]; exact hr) hmH
  rw [hm] at hlaw
  apply holds_eq _ _ _ _ _ (bitN (tbarW (base * 4096 + b * m + mL)) mH)
    (bitN (tanfW (base + mL + m * mH)) b)
  · rw [show F + 400 = F + 399 + 1 by omega]
    exact bit_value_gen gDefs SubmaskPP.g_bit_lookup_at (F + 399) c _ _ _ _ (h1 _) (hmHE _)
  · rw [show F + 400 = F + 399 + 1 by omega]
    exact bit_value_gen gDefs SubmaskPP.g_bit_lookup_at (F + 399) c _ _ _ _ (h2 _) (hb _)
  · exact hlaw

/-! ## §4  The parsed clauses, spelled out -/

def cL1 : SProp' :=
  (.allLt "j"
    (sv "W1")
    (.allLt "addr"
      (.pow (sl 2) (sv "w1"))
      (.cmp .eq
        (.app "lookupVal"
          [(sv "w1")
          , (sv "D")
          , (.add (.add eIPS (sv "offL1")) (.mul (sv "j") (.pow (sl 2) (sv "w1"))))
          , (sv "addr")])
        (.app "lookup1"
          [(sv "P"), (sv "mx"), (sv "D"), (sv "w1"), (sv "i"), (sv "j"), (sv "addr")]))))

def cL3c : SProp' :=
  (.allLt "addr"
    eP16
    (.cmp .eq
      (.app "lookupVal" [eW3x2, eEll1, (.add eIPS (sv "offL3c")), (sv "addr")])
      (.app "lookup3cVal" [(sv "i"), (sv "addr")])))

def cL3a : SProp' :=
  (.allLt "u"
    (.sub (sv "W3a") (sl 2))
    (.allLt "k"
      (sv "W3b")
      (.allLt "addr"
        eP16
        (.cmp .eq
          (.app "lookupVal"
            [eW3x2
            , eEll1
            , (.add
                (.add (.add eIPS (sv "offL3c")) eP16)
                (.mul (.add (.mul (.add (sv "u") (sl 2)) (sv "W3b")) (sv "k")) eP16))
            , (sv "addr")])
          (.mod
            (.sub
              (.pow (sl 2) eEll1)
              (.mod
                (.sub
                  ePAt
                  (.app "lookup3aVal"
                    [(sv "w3"), (sv "i"), (.add (sv "u") (sl 2)), (sv "k"), (sv "addr")]))
                ePAt))
            (.pow (sl 2) eEll1))))))

def cL4a : SProp' :=
  (.allLt "j"
    (sv "W4")
    (.allLt "addr"
      (.pow (sl 2) (sv "w4"))
      (.cmp .eq
        (.app "lookupVal"
          [(sv "w4")
          , eF1
          , (.add (.add eIPS (sv "offL4")) (.mul (.mul (sv "j") (sl 2)) (.pow (sl 2) (sv "w4"))))
          , (sv "addr")])
        (.mod
          (.sub
            (.pow (sl 2) eF1)
            (.mod
              (.sub (sv "trunc") (.app "lookup4Val" [(sv "w4"), (sv "i"), (sv "j"), (sv "addr")]))
              (sv "trunc")))
          (.pow (sl 2) eF1)))))

def cL4t : SProp' :=
  (.allLt "j"
    (sv "W4")
    (.allLt "cube"
      (sl 2)
      (.allLt "b"
        eF1
        (.allLt "mL"
          (.pow (sl 2) (.fdiv (sv "w4") (sl 2)))
          (.allLt "mH"
            (.pow (sl 2) (.sub (sv "w4") (.fdiv (sv "w4") (sl 2))))
            (.cmp .eq
              (.app "bit"
                [(.idx "Tbar"
                    (.add
                      (.add
                        (.mul
                          (.add
                            (.add
                              (.add eIPS (sv "offL4"))
                              (.mul (.mul (sv "j") (sl 2)) (.pow (sl 2) (sv "w4"))))
                            (.mul (sv "cube") (.pow (sl 2) (sv "w4"))))
                          (sl 4096))
                        (.mul (sv "b") (.pow (sl 2) (.fdiv (sv "w4") (sl 2)))))
                      (sv "mL")))
                , (sv "mH")])
              (.app "bit"
                [(.idx "Tanf"
                    (.add
                      (.add
                        (.add
                          (.add
                            (.add eIPS (sv "offL4"))
                            (.mul (.mul (sv "j") (sl 2)) (.pow (sl 2) (sv "w4"))))
                          (.mul (sv "cube") (.pow (sl 2) (sv "w4"))))
                        (sv "mL"))
                      (.mul (.pow (sl 2) (.fdiv (sv "w4") (sl 2))) (sv "mH"))))
                , (sv "b")])))))))

def cL4b : SProp' :=
  (.allLt "j"
    (sv "W4")
    (.allLt "addr"
      (.pow (sl 2) (sv "w4"))
      (.cmp .eq
        (.app "lookupVal"
          [(sv "w4")
          , eF1
          , (.add
              (.add (.add eIPS (sv "offL4")) (.mul (.mul (sv "j") (sl 2)) (.pow (sl 2) (sv "w4"))))
              (.pow (sl 2) (sv "w4")))
          , (sv "addr")])
        (.sub
          (.pow (sl 2) eF1)
          (.sub
            (sv "trunc")
            (.mod
              (.sub (sv "trunc") (.app "lookup4Val" [(sv "w4"), (sv "i"), (sv "j"), (sv "addr")]))
              (sv "trunc")))))))

def cT3c : SProp' :=
  (.allLt "b"
    eEll1
    (.allLt "mL"
      (.pow (sl 2) (sv "w3"))
      (.allLt "mH"
        (.pow (sl 2) (sv "w3"))
        (.cmp .eq
          (.app "bit"
            [(.idx "Tbar"
                (.add
                  (.add
                    (.mul (.add eIPS (sv "offL3c")) (sl 4096))
                    (.mul (sv "b") (.pow (sl 2) (sv "w3"))))
                  (sv "mL")))
            , (sv "mH")])
          (.app "bit"
            [(.idx "Tanf"
                (.add
                  (.add (.add eIPS (sv "offL3c")) (sv "mL"))
                  (.mul (.pow (sl 2) (sv "w3")) (sv "mH"))))
            , (sv "b")])))))

def cL3bK : SProp' :=
  (.allLt "k"
    (sv "W3b")
    (.allLt "addr"
      eP16
      (.and
        (.cmp .eq
          (.app "lookupVal"
            [eW3x2
            , eEll1
            , (.add
                (.add
                  (.add eIPS (sv "offL3b"))
                  (.mul (.mul (sl 2) (.add (.mul eT (.mul (sl 2) (sv "W3b"))) (sv "k"))) eP16))
                eP16)
            , (sv "addr")])
          (.app "lookup3aInvVal" [(sv "w3"), (sv "i"), eT, (sv "k"), (sv "addr")]))
        (.cmp .eq
          (.app "lookupVal"
            [eW3x2
            , eEll1
            , (.add
                (.add
                  (.add eIPS (sv "offL3b"))
                  (.mul
                    (.mul
                      (sl 2)
                      (.add (.add (.mul eT (.mul (sl 2) (sv "W3b"))) (sv "W3b")) (sv "k")))
                    eP16))
                eP16)
            , (sv "addr")])
          (.mod
            (.sub ePAt (.app "lookup3aVal" [(sv "w3"), (sv "i"), eT, (sv "k"), (sv "addr")]))
            ePAt)))))

def cPle : SProp' := (.cmp .le ePAt (.pow (sl 2) (sv "ell")))

/-- the `∀ addr` read clause of the coherent pair's block pair at `eB` -/
def cRd (eB : SExpr) : SProp' :=
  (.allLt "addr"
    eP16
    (.and
      (.cmp .lt (.app "lookupVal" [eW3x2, eEll1, (.add eB eP16), (sv "addr")]) ePAt)
      (.cmp .eq
        (.app "lookupVal" [eW3x2, eEll1, eB, (sv "addr")])
        (.mod
          (.sub
            (.pow (sl 2) eEll1)
            (.sub ePAt (.app "lookupVal" [eW3x2, eEll1, (.add eB eP16), (sv "addr")])))
          (.pow (sl 2) eEll1)))))

/-- the transposed-table clause of the coherent pair's block pair at `eB` -/
def cTb (eB : SExpr) : SProp' :=
  (.allLt "cube"
    (sl 2)
    (.allLt "b"
      eEll1
      (.allLt "mL"
        (.pow (sl 2) (sv "w3"))
        (.allLt "mH"
          (.pow (sl 2) (sv "w3"))
          (.cmp .eq
            (.app "bit"
              [(.idx "Tbar"
                  (.add
                    (.add
                      (.mul (.add eB (.mul (sv "cube") eP16)) (sl 4096))
                      (.mul (sv "b") (.pow (sl 2) (sv "w3"))))
                    (sv "mL")))
              , (sv "mH")])
            (.app "bit"
              [(.idx "Tanf"
                  (.add
                    (.add (.add eB (.mul (sv "cube") eP16)) (sv "mL"))
                    (.mul (.pow (sl 2) (sv "w3")) (sv "mH"))))
              , (sv "b")]))))))

def cL3bK2 : SProp' :=
  (.allLt "k2" (sv "W3b")
    (.and cPle (.and (cRd eB1) (.and (cTb eB1) (.and cPle (.and (cRd eB2) (cTb eB2)))))))

def cL58 : SProp' :=
  (.allLt "j"
    (sv "W1")
    (.allLt "addr"
      (.pow (sl 2) (sv "w1"))
      (.cmp .eq
        (.app "lookupVal"
          [(sv "w1")
          , (sv "D")
          , (.add (.mul (sv "P") (sv "primeStride")) (.mul (sv "j") (.pow (sl 2) (sv "w1"))))
          , (sv "addr")])
        (.app "lookup1"
          [(sv "P"), (sv "mx"), (sv "D"), (sv "w1"), (sv "P"), (sv "j"), (sv "addr")]))))

/-- ★ leaf 57 of the parsed top `requires`, spelled out — by `rfl`. -/
theorem leaf57_eq : leaf 57 =
    .allLt "i" (sv "P") (.and cL1 (.and cL3c (.and cL3a (.and (.and cL4a (.and cL4t cL4b))
      (.and cT3c (.allLt "u2" (.sub (sv "W3a") (sl 2)) (.and cL3bK cL3bK2))))))) := rfl

/-- ★ leaf 58 of the parsed top `requires`, spelled out — by `rfl`. -/
theorem leaf58_eq : leaf 58 = cL58 := rfl

/-! ## §5  The clauses, one lemma each -/

local notation "Γ0" => admCtx tanfW tbarW

theorem cL1_holds (F i : Nat) : SProp'.holds gDefs (F + 400) ((Γ0).withVar "i" (i : ℂ)) cL1 := by
  refine holds_allLt _ _ _ _ _ _ 2 (by ev) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 4 (by ev) (fun a ha => ?_)
  have hc : Good _ := ((good0.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f1 i j a % 2 ^ 21) (lookupSum admTables 2 2 3 1 21 2 i j a % 2 ^ 21)
  · exact lv_read F _ hc.tanf 2 21 (i * 8192 + j * 4) a (f1 i j) fuel21 (tab_L1 i j hj)
      (by simpa using ha) _ _ _ _ (fun f => by ev) (fun f => by ev) (fun f => by ev)
      (fun f => by ev)
  · exact lookup1_400 F _ hc _ _ _ _ _ _ _ 2 3 1 21 i j a rfl rfl (fun f => by ev)
      (fun f => by ev)
      (fun f => by ev) (fun f => by ev) (fun f => by ev) (fun f => by ev) (fun f => by ev)
  · rfl

theorem cL58_holds (F : Nat) : SProp'.holds gDefs (F + 400) Γ0 cL58 := by
  refine holds_allLt _ _ _ _ _ _ 2 (by ev) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 4 (by ev) (fun a ha => ?_)
  have hc : Good _ := (good0.wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f1 2 j a % 2 ^ 21) (lookupSum admTables 2 2 3 1 21 2 2 j a % 2 ^ 21)
  · exact lv_read F _ hc.tanf 2 21 (2 * 8192 + j * 4) a (f1 2 j) fuel21 (tab_L1 2 j hj)
      (by simpa using ha) _ _ _ _ (fun f => by ev) (fun f => by ev) (fun f => by ev)
      (fun f => by ev)
  · exact lookup1_400 F _ hc _ _ _ _ _ _ _ 2 3 1 21 2 j a rfl rfl (fun f => by ev)
      (fun f => by ev)
      (fun f => by ev) (fun f => by ev) (fun f => by ev) (fun f => by ev) (fun f => by ev)
  · rfl

theorem cL3c_holds (F i : Nat) :
    SProp'.holds gDefs (F + 400) ((Γ0).withVar "i" (i : ℂ)) cL3c := by
  refine holds_allLt _ _ _ _ _ _ 16 (by ev) (fun a ha => ?_)
  have hc : Good _ := (good0.wv "i" (i : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f3c i a % 2 ^ 17) (f3c i a)
  · exact lv_read F _ hc.tanf 4 17 (i * 8192 + 1024) a (f3c i) fuel4 (tab_L3c i)
      (by simpa using ha) _ _ _ _ (fun f => by ev) (fun f => by ev) (fun f => by ev)
      (fun f => by ev)
  · exact lookup3c_400 F _ hc _ _ i a (fun f => by ev) (fun f => by ev)
  · exact Nat.mod_eq_of_lt (lt17 (Nat.mod_lt _ (pAtN_pos i)))

theorem cL3a_holds (F i : Nat) :
    SProp'.holds gDefs (F + 400) ((Γ0).withVar "i" (i : ℂ)) cL3a := by
  refine holds_allLt _ _ _ _ _ _ 7 (by ev) (fun u hu => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by ev) (fun k hk => ?_)
  refine holds_allLt _ _ _ _ _ _ 16 (by ev) (fun a ha => ?_)
  have hc : Good _ :=
    (((good0.wv "i" (i : ℂ)).wv "u" (u : ℂ)).wv "k" (k : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f3a i ((u + 2) * 8 + k) a % 2 ^ 17)
    ((2 ^ 17 - (pAtN i - v3a i (u + 2) k a) % pAtN i) % 2 ^ 17)
  · exact lv_read F _ hc.tanf 4 17 (i * 8192 + 1040 + ((u + 2) * 8 + k) * 16) a
      (f3a i ((u + 2) * 8 + k)) fuel4 (tab_L3a i _ (by omega) (by omega)) (by simpa using ha)
      _ _ _ _ (fun f => by ev) (fun f => by ev) (fun f => by ev) (fun f => by ev)
  · exact val_negmod _ _ _ _ _ 17 (pAtN i) (v3a i (u + 2) k a) (by ev)
      (pAt_400 F _ hc _ i (fun f => by ev))
      (lookup3a_400 F _ hc _ _ _ _ _ i (u + 2) k a (fun f => by ev) (fun f => by ev)
        (fun f => by ev) (fun f => by ev) (fun f => by ev))
      (pAtN_pos i) (pAtN_le17 i) (v3a_lt i _ _ _).le
  · unfold f3a
    rw [show ((u + 2) * 8 + k) / 8 = u + 2 by omega, show ((u + 2) * 8 + k) % 8 = k by omega,
      Nat.mod_mod]

theorem cL4a_holds (F i : Nat) :
    SProp'.holds gDefs (F + 400) ((Γ0).withVar "i" (i : ℂ)) cL4a := by
  refine holds_allLt _ _ _ _ _ _ 9 (by ev) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 4 (by ev) (fun a ha => ?_)
  have hc : Good _ := ((good0.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  have hw : wc4 i j a ≤ 730294 := wc4_le i j a
  apply holds_eq _ _ _ _ _ (f4 i (2 * j) a % 2 ^ 25)
    ((2 ^ 25 - (14000000 - wc4 i j a) % 14000000) % 2 ^ 25)
  · exact lv_read F _ hc.tanf 2 25 (i * 8192 + 7168 + (2 * j) * 4) a (f4 i (2 * j)) fuel25
      (tab_L4 i _ (by omega)) (by simpa using ha) _ _ _ _ (fun f => by ev) (fun f => by ev)
      (fun f => by ev) (fun f => by ev)
  · exact val_negmod _ _ _ _ _ 25 14000000 (wc4 i j a) (by ev) (by ev)
      (lookup4_400 F _ hc _ _ _ _ i j a rfl rfl rfl (fun f => by ev) (fun f => by ev)
        (fun f => by ev) (fun f => by ev))
      (by norm_num) (by norm_num) (by omega)
  · unfold f4
    rw [if_pos (show 2 * j % 2 = 0 by omega), show 2 * j / 2 = j by omega, Nat.mod_mod]

theorem cL4b_holds (F i : Nat) :
    SProp'.holds gDefs (F + 400) ((Γ0).withVar "i" (i : ℂ)) cL4b := by
  refine holds_allLt _ _ _ _ _ _ 9 (by ev) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 4 (by ev) (fun a ha => ?_)
  have hc : Good _ := ((good0.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  have hw : wc4 i j a ≤ 730294 := wc4_le i j a
  apply holds_eq _ _ _ _ _ (f4 i (2 * j + 1) a % 2 ^ 25)
    (2 ^ 25 - (14000000 - (14000000 - wc4 i j a) % 14000000))
  · exact lv_read F _ hc.tanf 2 25 (i * 8192 + 7168 + (2 * j + 1) * 4) a (f4 i (2 * j + 1))
      fuel25 (tab_L4 i _ (by omega)) (by simpa using ha) _ _ _ _ (fun f => by ev)
      (fun f => by ev) (fun f => by ev) (fun f => by ev)
  · exact val_subsubmod _ _ _ _ _ 25 14000000 (wc4 i j a) (by ev) (by ev)
      (lookup4_400 F _ hc _ _ _ _ i j a rfl rfl rfl (fun f => by ev) (fun f => by ev)
        (fun f => by ev) (fun f => by ev))
      (by norm_num) (by norm_num) (by omega)
  · unfold f4
    rw [if_neg (show ¬ ((2 * j + 1) % 2 = 0) by omega), show (2 * j + 1) / 2 = j by omega]
    have hm : (14000000 - wc4 i j a) % 14000000 < 14000000 :=
      Nat.mod_lt _ (by norm_num)
    apply Nat.mod_eq_of_lt
    rw [show (2 : Nat) ^ 25 = 33554432 by norm_num]
    omega

theorem cL4t_holds (F i : Nat) :
    SProp'.holds gDefs (F + 400) ((Γ0).withVar "i" (i : ℂ)) cL4t := by
  refine holds_allLt _ _ _ _ _ _ 9 (by ev) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 2 (by ev) (fun cube hcube => ?_)
  refine holds_allLt _ _ _ _ _ _ 25 (by ev) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 2 (by ev) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 2 (by ev) (fun mH hmH => ?_)
  have hc : Good _ := (((((good0.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "cube" (cube : ℂ)).wv
    "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 8192 + 7168 + j * 8 + cube * 4) b mL mH 2
    (hOfW_hi _ (by omega)) hmL (by omega) (by omega) (fun f => by ev) (fun f => by ev)
    (fun f => by ev) (fun f => by ev)

theorem cT3c_holds (F i : Nat) :
    SProp'.holds gDefs (F + 400) ((Γ0).withVar "i" (i : ℂ)) cT3c := by
  refine holds_allLt _ _ _ _ _ _ 17 (by ev) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 4 (by ev) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 4 (by ev) (fun mH hmH => ?_)
  have hc : Good _ :=
    (((good0.wv "i" (i : ℂ)).wv "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 8192 + 1024) b mL mH 4 (hOfW_lo _ (by omega)) hmL
    (by omega) hmH (fun f => by ev) (fun f => by ev) (fun f => by ev) (fun f => by ev)

/-- the coherent pair's cube-1 block at `idx` reads back `f3b1`. -/
theorem read3b1 (F : Nat) (c : Ctx) (hc : Good c) (i idx a : Nat) (h1 : 32 ≤ idx)
    (h2 : idx < 144) (ha : a < 16) (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = ((4 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = ((17 : Nat) : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = ((i * 8192 + 2048 + (2 * idx + 1) * 16 : Nat) : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (a : ℂ)) :
    SExpr.evalF gDefs (F + 400) c (.app "lookupVal" [Ae, We, Te, ADe])
      = ((f3b1 i idx a : Nat) : ℂ) := by
  have h := lv_read F c hc.tanf 4 17 _ a (f3b i (2 * idx + 1)) fuel4
    (tab_L3b i _ (by omega) (by omega)) (by simpa using ha) Ae We Te ADe hA hW hT hAD
  rwa [f3b_c1, Nat.mod_eq_of_lt (lt17 (f3b1_lt i idx a))] at h

/-- the coherent pair's cube-0 block at `idx` reads back the complement of `f3b1`. -/
theorem read3b0 (F : Nat) (c : Ctx) (hc : Good c) (i idx a : Nat) (h1 : 32 ≤ idx)
    (h2 : idx < 144) (ha : a < 16) (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = ((4 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = ((17 : Nat) : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = ((i * 8192 + 2048 + 2 * idx * 16 : Nat) : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (a : ℂ)) :
    SExpr.evalF gDefs (F + 400) c (.app "lookupVal" [Ae, We, Te, ADe])
      = (((2 ^ 17 - (pAtN i - f3b1 i idx a)) % 2 ^ 17 : Nat) : ℂ) := by
  have h := lv_read F c hc.tanf 4 17 _ a (f3b i (2 * idx)) fuel4
    (tab_L3b i _ (by omega) (by omega)) (by simpa using ha) Ae We Te ADe hA hW hT hAD
  rwa [f3b_c0, Nat.mod_mod] at h

theorem cL3bK_holds (F i u2 : Nat) (hu2 : u2 < 7) :
    SProp'.holds gDefs (F + 400) (((Γ0).withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)) cL3bK := by
  refine holds_allLt _ _ _ _ _ _ 8 (by ev) (fun k hk => ?_)
  refine holds_allLt _ _ _ _ _ _ 16 (by ev) (fun a ha => ?_)
  have hc : Good _ :=
    (((good0.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k" (k : ℂ)).wv "addr" (a : ℂ)
  refine holds_and ?_ ?_
  · apply holds_eq _ _ _ _ _ (f3b1 i ((8 - u2) * 16 + k) a) (v3inv i (8 - u2) k a)
    · exact read3b1 F _ hc i _ a (by omega) (by omega) ha _ _ _ _ (fun f => by ev)
        (fun f => by ev) (fun f => by ev) (fun f => by ev)
    · exact lookup3aInv_400 F _ hc _ _ _ _ _ i (8 - u2) k a (fun f => by ev) (fun f => by ev)
        (fun f => by ev) (fun f => by ev) (fun f => by ev)
    · exact f3b1_lo i _ k a hk
  · apply holds_eq _ _ _ _ _ (f3b1 i ((8 - u2) * 16 + 8 + k) a)
      ((pAtN i - v3a i (8 - u2) k a) % pAtN i)
    · exact read3b1 F _ hc i _ a (by omega) (by omega) ha _ _ _ _ (fun f => by ev)
        (fun f => by ev) (fun f => by ev) (fun f => by ev)
    · exact val_modsub _ _ _ _ (pAtN i) (v3a i (8 - u2) k a)
        (pAt_400 F _ hc _ i (fun f => by ev))
        (lookup3a_400 F _ hc _ _ _ _ _ i (8 - u2) k a (fun f => by ev) (fun f => by ev)
          (fun f => by ev) (fun f => by ev) (fun f => by ev))
        (pAtN_pos i) (v3a_lt i _ _ _).le
    · exact f3b1_hi i _ k a hk

theorem cRd_holds (F i u2 k2 r : Nat) (hu2 : u2 < 7) (hr : r < 16) (eB : SExpr)
    (hB : ∀ a f : Nat, SExpr.evalF gDefs f
      (((((Γ0).withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "addr" (a : ℂ)) eB = ((i * 8192 + 2048 + 2 * ((8 - u2) * 16 + r) * 16 : Nat) : ℂ)) :
    SProp'.holds gDefs (F + 400)
      ((((Γ0).withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) (cRd eB) := by
  refine holds_allLt _ _ _ _ _ _ 16 (by ev) (fun a ha => ?_)
  have hc : Good _ :=
    (((good0.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)).wv "addr" (a : ℂ)
  have hB16 : ∀ f, SExpr.evalF gDefs f
      (((((Γ0).withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "addr" (a : ℂ)) (.add eB eP16)
      = ((i * 8192 + 2048 + (2 * ((8 - u2) * 16 + r) + 1) * 16 : Nat) : ℂ) := by
    intro f; rw [evalF_add_any, hB]; ev
  refine holds_and ?_ ?_
  · exact holds_lt _ _ _ _ _ _ _
      (read3b1 F _ hc i ((8 - u2) * 16 + r) a (by omega) (by omega) ha _ _ _ _ (fun f => by ev)
        (fun f => by ev) hB16 (fun f => by ev))
      (pAt_400 F _ hc _ i (fun f => by ev)) (f3b1_lt i _ a)
  · exact holds_eq _ _ _ _ _ _ _
      (read3b0 F _ hc i _ a (by omega) (by omega) ha _ _ _ _ (fun f => by ev) (fun f => by ev)
        (hB a) (fun f => by ev))
      (val_compl _ _ _ _ _ 17 (pAtN i) (f3b1 i ((8 - u2) * 16 + r) a) (by ev)
        (pAt_400 F _ hc _ i (fun f => by ev))
        (read3b1 F _ hc i _ a (by omega) (by omega) ha _ _ _ _ (fun f => by ev)
          (fun f => by ev) hB16 (fun f => by ev))
        (pAtN_le17 i) (f3b1_lt i _ a).le) rfl

theorem cTb_holds (F i u2 k2 r : Nat) (hu2 : u2 < 7) (hr : r < 16) (eB : SExpr)
    (hB : ∀ cube b mL mH f : Nat, SExpr.evalF gDefs f
      ((((((((Γ0).withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "cube" (cube : ℂ)).withVar "b" (b : ℂ)).withVar "mL" (mL : ℂ)).withVar "mH" (mH : ℂ))
        eB = ((i * 8192 + 2048 + 2 * ((8 - u2) * 16 + r) * 16 : Nat) : ℂ)) :
    SProp'.holds gDefs (F + 400)
      ((((Γ0).withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) (cTb eB) := by
  refine holds_allLt _ _ _ _ _ _ 2 (by ev) (fun cube hcube => ?_)
  refine holds_allLt _ _ _ _ _ _ 17 (by ev) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 4 (by ev) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 4 (by ev) (fun mH hmH => ?_)
  have hc : Good _ := ((((((good0.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)).wv
    "cube" (cube : ℂ)).wv "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 8192 + 2048 + 2 * ((8 - u2) * 16 + r) * 16 + cube * 16)
    b mL mH 4 (hOfW_lo _ (by omega)) hmL (by omega) hmH
    (fun f => by simp only [evalF_add_any, evalF_mul_any, hB]; ev)
    (fun f => by simp only [evalF_add_any, evalF_mul_any, hB]; ev)
    (fun f => by ev) (fun f => by ev)

theorem cL3bK2_holds (F i u2 : Nat) (hu2 : u2 < 7) :
    SProp'.holds gDefs (F + 400) (((Γ0).withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)) cL3bK2 := by
  refine holds_allLt _ _ _ _ _ _ 8 (by ev) (fun k2 hk2 => ?_)
  have hle : SProp'.holds gDefs (F + 400)
      ((((Γ0).withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) cPle :=
    holds_le _ _ _ _ _ _ _
      (pAt_400 F _ (((good0.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)) _ i
        (fun f => by ev)) (by ev) (pAtN_le i)
  exact holds_and hle (holds_and
    (cRd_holds F i u2 k2 (7 - k2) hu2 (by omega) eB1 (fun a f => by ev))
    (holds_and (cTb_holds F i u2 k2 (7 - k2) hu2 (by omega) eB1 (fun _ _ _ _ f => by ev))
      (holds_and hle (holds_and
        (cRd_holds F i u2 k2 (15 - k2) hu2 (by omega) eB2 (fun a f => by ev))
        (cTb_holds F i u2 k2 (15 - k2) hu2 (by omega) eB2 (fun _ _ _ _ f => by ev))))))

/-! ## §6  The two leaves -/

/-- ★★★ **LEAF 57 HOLDS AT THE WITNESS**: every per-prime table law of the parsed top `requires`
(loop-1, loop-3 forward/negated/coherent-pair, loop-4 blocks, and the transposed phase tables),
for both primes, at every fuel above `400`. -/
theorem leaf57_holds (F : Nat) :
    SProp'.holds WitnessPoint.gAdmDefs (F + 400) (WitnessPoint.admCtx tanfW tbarW)
      (WitnessPoint.leaf 57) := by
  rw [leaf57_eq, gAdmDefs_is_gDefs]
  refine holds_allLt _ _ _ _ _ _ 2 (by ev) (fun i _ => ?_)
  exact holds_and (cL1_holds F i) (holds_and (cL3c_holds F i) (holds_and (cL3a_holds F i)
    (holds_and (holds_and (cL4a_holds F i) (holds_and (cL4t_holds F i) (cL4b_holds F i)))
      (holds_and (cT3c_holds F i) (holds_allLt _ _ _ _ _ _ 7 (by ev)
        (fun u2 hu2 => holds_and (cL3bK_holds F i u2 hu2) (cL3bK2_holds F i u2 hu2)))))))

/-- ★★★ **LEAF 58 HOLDS AT THE WITNESS**: the top table (`i := P = 2`) reads back
`lookup1(P, mx, D, w1, P, j, addr)`. -/
theorem leaf58_holds (F : Nat) :
    SProp'.holds WitnessPoint.gAdmDefs (F + 400) (WitnessPoint.admCtx tanfW tbarW)
      (WitnessPoint.leaf 58) := by
  rw [leaf58_eq, gAdmDefs_is_gDefs]
  exact cL58_holds F

#verify_clean leaf57_holds
#verify_clean leaf58_holds

end FormalRV.Audit.Gidney2025.WitnessTablesAt
