import FormalRV.Audit.Gidney2025.Semantic.Validation.BlockTables

/-!
# The two table-law conjuncts at a point laid out in blocks

The parsed `requires` of Gidney2025's program states the laws its lookup tables obey: conjunct 57
for the blocks of every prime and conjunct 58 for the top table. `Layout.prime_laws` and
`Layout.top_law` prove both at every context `At` a point `s` of `BlockTables.Layout`, whatever its
numbers. The clause shapes (`cL1`, …, `cL58`) are the parsed syntax, from `WitnessTablesAt`.

- §1 `At`: what a context at the point carries;
- §2 the program's lookup functions at such a context;
- §3 one lemma per clause, symbolic in every bound variable, and the two conjuncts.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.BlockTables.Layout

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail (bitN bit_value_gen holds_eq holds_lt holds_le)
open FormalRV.Audit.Gidney2025.WitnessTables (anfTab anfFoldN_anfTab tbarOf_bitN)
open FormalRV.Audit.Gidney2025.AnfFold (anfFuel lookupVal_value_at)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs pAt_app_value)
open FormalRV.Audit.Gidney2025.HoareLoop1Lookup (delta lookup1_app_value)
open FormalRV.Audit.Gidney2025.HoareLoop3Values (lookup3c_app_value lookup3a_app_value)
open FormalRV.Audit.Gidney2025.HoareContributionValues (lookup4_app_value)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Audit.Gidney2025.WitnessTablesAt
  (lv_withVar_ne natCast_sub_of_le sv sl eIPS eEll1 eF1 ePAt
  eW3x2 eP16 eT eB1 eB2 holds_allLt holds_and val_negmod val_subsubmod val_modsub val_compl cL1
  cL3c cL3a cL4a cL4t cL4b cT3c cL3bK cPle cRd cTb cL3bK2 cL58)
open FormalRV.Audit.Gidney2025.PointContext
  (GoodAt lookup3aInv_gval v3a v3inv f3c f3b1 v3a_lt f3b1_lt f3b1_lo f3b1_hi)
open FormalRV.Shor.Witness (RSA2048.N)

variable {s : Layout} {TB : Tables} {tanf : Nat → Nat} {c₀ : Ctx}

/-! ## §1  A context at the point -/

/-- The context `c` gives the program's variables the numbers of the point. -/
structure Vars (s : Layout) (c : Ctx) : Prop where
  P : c.lookupVar "P" = ((s.P : Nat) : ℂ)
  mx : c.lookupVar "mx" = ((s.mx : Nat) : ℂ)
  W1 : c.lookupVar "W1" = ((s.W1 : Nat) : ℂ)
  D : c.lookupVar "D" = ((s.D : Nat) : ℂ)
  ell : c.lookupVar "ell" = ((s.ell : Nat) : ℂ)
  f : c.lookupVar "f" = ((s.f : Nat) : ℂ)
  W4 : c.lookupVar "W4" = ((s.W4 : Nat) : ℂ)
  shT : c.lookupVar "shT" = ((s.shT : Nat) : ℂ)
  trunc : c.lookupVar "trunc" = ((s.trunc : Nat) : ℂ)
  stride : c.lookupVar "primeStride" = ((s.stride : Nat) : ℂ)
  offL1 : c.lookupVar "offL1" = ((0 : Nat) : ℂ)
  offL3c : c.lookupVar "offL3c" = ((s.offL3c : Nat) : ℂ)
  offL3b : c.lookupVar "offL3b" = ((s.offL3b : Nat) : ℂ)
  offL4 : c.lookupVar "offL4" = ((s.offL4 : Nat) : ℂ)
  w1 : c.lookupVar "w1" = ((6 : Nat) : ℂ)
  w3 : c.lookupVar "w3" = ((3 : Nat) : ℂ)
  W3a : c.lookupVar "W3a" = ((7 : Nat) : ℂ)
  W3b : c.lookupVar "W3b" = ((7 : Nat) : ℂ)
  w4 : c.lookupVar "w4" = ((5 : Nat) : ℂ)
  modN : c.lookupVar "modN" = ((RSA2048.N : Nat) : ℂ)

/-- The context `c` carries the point `s`, its residue system `TB` and tables `tanf` that hold its
blocks, and the fuel `F` reaches the bottom of every table read. -/
structure At (s : Layout) (TB : Tables) (tanf : Nat → Nat) (c : Ctx) (F : Nat) : Prop where
  fits : s.Fits
  vars : s.Vars c
  good : GoodAt tanf (s.tbar tanf) TB c
  holds : s.Holds TB tanf
  prime : ∀ i < s.P, 2 ≤ TB.pr i ∧ TB.pr i ≤ 2 ^ s.ell
  fuel1 : anfFuel 6 s.D (2 ^ 6) + 2 ≤ F
  fuel3 : anfFuel 6 (s.ell + 1) (2 ^ 6) + 2 ≤ F
  fuel4 : anfFuel 5 (s.f + 1) (2 ^ 5) + 2 ≤ F

namespace At
variable {F : Nat} (p : s.At TB tanf c₀ F)
include p

theorem small : 13 ≤ F := by
  have := p.fuel1
  unfold anfFuel at this
  omega

theorem one_lt {i : Nat} (hi : i < s.P) : 1 < TB.pr i := (p.prime i hi).1

theorem pos {i : Nat} (hi : i < s.P) : 0 < TB.pr i := Nat.zero_lt_of_lt (p.one_lt hi)

theorem le_word {i : Nat} (hi : i < s.P) : TB.pr i ≤ 2 ^ (s.ell + 1) :=
  (p.prime i hi).2.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem lo : s.offL3c < s.offL4 := by
  have := p.fits.l3a
  have := p.fits.l3b
  omega

end At

/-- Evaluate a fuel-free arithmetic `SExpr` in a context of the point (hypothesis
`p : s.At TB tanf c F`) to a natural number: every subtraction is discharged as a natural one by
`omega`, then the two sides compare in `ℕ`. The values of variables a program adds to the point's
are given in brackets. -/
scoped macro "at_point" " [" ts:Lean.Parser.Tactic.simpLemma,+ "]" : tactic => do
  let v ← `(At.vars $(Lean.mkIdent `p))
  `(tactic| (
    intros
    simp (disch := first | omega | decide) only [$ts,*,
      evalF_add_any, evalF_mul_any, evalF_sub_any, evalF_var_any, evalF_lit_any,
      evalF_pow_any, evalF_fdiv_any, lookupVar_withVar_shadows, lv_withVar_ne, sv, sl, ($v).P,
      ($v).mx, ($v).W1, ($v).D, ($v).ell, ($v).f, ($v).W4, ($v).shT, ($v).trunc, ($v).stride,
      ($v).offL1, ($v).offL3c, ($v).offL3b, ($v).offL4, ($v).w1, ($v).w3, ($v).W3a, ($v).W3b,
      ($v).w4, ($v).modN, toI_natCast, zpow_natCast, ← Nat.cast_add, ← Nat.cast_mul,
      ← Nat.cast_pow, natCast_sub_of_le, Nat.cast_inj, Nat.cast_eq_zero, ← Int.ofNat_fdiv,
      Int.cast_natCast, eIPS, eEll1, eF1, eW3x2, eP16, eT, eB1, eB2, Nat.reduceAdd,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv, Nat.reducePow, Nat.reduceEqDiff, reduceIte] <;>
        omega))

/-- `at_point [...]` with no further values. -/
scoped macro "at_point" : tactic => `(tactic| at_point [lookupVar_withVar_shadows])

/-! ## §2  The lookup functions at a context that carries the tables -/

/-- a `lookupVal` over a block holding `anfTab a W g` reads back `g addr % 2^W`. -/
theorem lv_read {F : Nat} (c : Ctx) (harr : ∀ j, c.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ))
    (a W tOff addr : Nat) (g : Nat → Nat) (hF : anfFuel a W (2 ^ a) + 2 ≤ F)
    (htab : ∀ s, s < 2 ^ a → tanf (tOff + s) = anfTab a W g s) (haddr : addr < 2 ^ a)
    (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = (a : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = (W : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = (tOff : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (addr : ℂ)) :
    SExpr.evalF gDefs F c (.app "lookupVal" [Ae, We, Te, ADe])
      = ((g addr % 2 ^ W : Nat) : ℂ) := by
  obtain ⟨G, hG⟩ : ∃ G, F = G + anfFuel a W (2 ^ a) + 2 :=
    ⟨F - (anfFuel a W (2 ^ a) + 2), by omega⟩
  rw [hG, lookupVal_value_at tanf a W tOff addr G c harr Ae We Te ADe hA hW hT hAD,
    anfFoldN_anfTab tanf a W tOff g htab addr haddr]

theorem pAt_K {F : Nat} (hF : 13 ≤ F) (c : Ctx) (hc : GoodAt tanf (s.tbar tanf) TB c) (iE : SExpr)
    (i : Nat) (hi : ∀ f, SExpr.evalF gDefs f c iE = (i : ℂ)) :
    SExpr.evalF gDefs F c (.app "pAt" [iE]) = ((TB.pr i : Nat) : ℂ) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 2 := ⟨F - 2, by omega⟩
  exact pAt_app_value G c iE i (hi _) TB.pr hc.tab.1

theorem lookup1_K {F : Nat} (hF : 13 ≤ F) (c : Ctx) (hc : GoodAt tanf (s.tbar tanf) TB c)
    (P M D W I J A : SExpr) (p mx W1 d i j a : Nat) (hW1 : c.lookupVar "W1" = (W1 : ℂ))
    (hP : ∀ f, SExpr.evalF gDefs f c P = (p : ℂ)) (hM : ∀ f, SExpr.evalF gDefs f c M = (mx : ℂ))
    (hD : ∀ f, SExpr.evalF gDefs f c D = (d : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((6 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs F c (.app "lookup1" [P, M, D, W, I, J, A])
      = ((delta TB p W1 d 6 i j a % 2 ^ d : Nat) : ℂ) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 13 := ⟨F - 13, by omega⟩
  exact lookup1_app_value G c P M D W I J A p mx d 6 i j a TB hc.tab W1
    hW1 (hP _) (hM _) (hD _) (hW _) (hI _) (hJ _) (hA _)

theorem lookup3c_K {F : Nat} (hF : 13 ≤ F) (c : Ctx) (hc : GoodAt tanf (s.tbar tanf) TB c)
    (I A : SExpr) (i a : Nat) (hp : 1 < TB.pr i)
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs F c (.app "lookup3cVal" [I, A]) = ((f3c TB i a : Nat) : ℂ) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 4 := ⟨F - 4, by omega⟩
  exact lookup3c_app_value G c I A i a (hI _) (hA _) TB hc.tab hp

theorem lookup3a_K {F : Nat} (hF : 13 ≤ F) (c : Ctx) (hc : GoodAt tanf (s.tbar tanf) TB c)
    (W I J K A : SExpr) (i j k a : Nat) (hp : 1 < TB.pr i)
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((3 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hK : ∀ f, SExpr.evalF gDefs f c K = (k : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs F c (.app "lookup3aVal" [W, I, J, K, A])
      = ((v3a TB i j k a : Nat) : ℂ) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 4 := ⟨F - 4, by omega⟩
  exact lookup3a_app_value G c W I J K A 3 i j k a (hW _) (hI _) (hJ _) (hK _)
    (hA _) TB hc.tab hp

theorem lookup3aInv_K {F : Nat} (hF : 13 ≤ F) (c : Ctx) (hc : GoodAt tanf (s.tbar tanf) TB c)
    (W I J K A : SExpr) (i j k a : Nat) (hp : 1 < TB.pr i)
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((3 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hK : ∀ f, SExpr.evalF gDefs f c K = (k : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs F c (.app "lookup3aInvVal" [W, I, J, K, A])
      = ((v3inv TB i j k a : Nat) : ℂ) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 6 := ⟨F - 6, by omega⟩
  exact lookup3aInv_gval TB G c hc.tab W I J K A 3 i j k a hp (hW _) (hI _) (hJ _)
    (hK _) (hA _)

theorem lookup4_K {F : Nat} (hF : 13 ≤ F) (c : Ctx) (hc : GoodAt tanf (s.tbar tanf) TB c)
    (W I J A : SExpr) (i j a : Nat) (hP : c.lookupVar "P" = ((s.P : Nat) : ℂ))
    (hN : c.lookupVar "modN" = ((RSA2048.N : Nat) : ℂ))
    (ht : c.lookupVar "shT" = ((s.shT : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((5 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs F c (.app "lookup4Val" [W, I, J, A])
      = ((s.wc4 TB i j a : Nat) : ℂ) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 10 := ⟨F - 10, by omega⟩
  exact lookup4_app_value G c W I J A 5 i j a TB hc.tab s.P
    RSA2048.N s.shT hP hN ht (hW _) (hI _) (hJ _) (hA _)

/-- the transposed-table bit law at a block `base` whose split multiplier is `m = 2^h`. -/
theorem bit_law {F : Nat} (hF : 13 ≤ F) (c : Ctx) (hc : GoodAt tanf (s.tbar tanf) TB c)
    (TbE TaE bE mHE : SExpr) (base b mL mH m : Nat) (hm : 2 ^ s.splitWidth base = m) (hmL : mL < m)
    (hr : b * m + mL < 4096) (hmH : mH < 8)
    (hTb : ∀ f, SExpr.evalF gDefs f c TbE = ((base * 4096 + b * m + mL : Nat) : ℂ))
    (hTa : ∀ f, SExpr.evalF gDefs f c TaE = ((base + mL + m * mH : Nat) : ℂ))
    (hb : ∀ f, SExpr.evalF gDefs f c bE = (b : ℂ))
    (hmHE : ∀ f, SExpr.evalF gDefs f c mHE = (mH : ℂ)) :
    SProp'.holds gDefs F c
      (.cmp .eq (.app "bit" [.idx "Tbar" TbE, mHE]) (.app "bit" [.idx "Tanf" TaE, bE])) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  have h1 : ∀ f, SExpr.evalF gDefs f c (.idx "Tbar" TbE)
      = ((s.tbar tanf (base * 4096 + b * m + mL) : Nat) : ℂ) := by
    intro f; rw [evalF_idx_any, hTb, toN_natCast]; exact hc.tbar _
  have h2 : ∀ f, SExpr.evalF gDefs f c (.idx "Tanf" TaE)
      = ((tanf (base + mL + m * mH) : Nat) : ℂ) := by
    intro f; rw [evalF_idx_any, hTa, toN_natCast]; exact hc.tanf _
  have hlaw := tbarOf_bitN s.splitWidth 8 tanf base b mL mH (by rw [hm]; exact hmL)
    (by rw [hm]; exact hr) hmH
  rw [hm] at hlaw
  apply holds_eq _ _ _ _ _ (bitN (s.tbar tanf (base * 4096 + b * m + mL)) mH)
    (bitN (tanf (base + mL + m * mH)) b)
  · exact bit_value_gen gDefs SubmaskPP.g_bit_lookup_at G c _ _ _ _ (h1 _) (hmHE _)
  · exact bit_value_gen gDefs SubmaskPP.g_bit_lookup_at G c _ _ _ _ (h2 _) (hb _)
  · exact hlaw

/-! ## §3  The clauses, one lemma each, and the two conjuncts -/

section laws
variable {F : Nat} (p : s.At TB tanf c₀ F)
include p


theorem cL1_holds (i : Nat) (hi : i ≤ s.P) : SProp'.holds gDefs F (c₀.withVar "i" (i : ℂ)) cL1 := by
  refine holds_allLt _ _ _ _ _ _ s.W1 (by at_point) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by at_point) (fun a ha => ?_)
  have hc : GoodAt tanf (s.tbar tanf) TB _ :=
    ((p.good.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (s.f1 TB i j a % 2 ^ s.D)
    (delta TB s.P s.W1 s.D 6 i j a % 2 ^ s.D)
  · exact lv_read _ hc.tanf 6 s.D (i * s.stride + j * 64) a (s.f1 TB i j) p.fuel1
      (tab_L1 p.fits p.holds i j hj hi)
      (by simpa using ha) _ _ _ _ (by at_point) (by at_point) (by at_point)
      (by at_point)
  · exact lookup1_K p.small _ hc _ _ _ _ _ _ _ s.P s.mx s.W1 s.D i j a (by at_point) (by at_point)
      (by at_point) (by at_point) (by at_point) (by at_point) (by at_point)
      (by at_point)
  · rfl

theorem cL58_holds : SProp'.holds gDefs F c₀ cL58 := by
  refine holds_allLt _ _ _ _ _ _ s.W1 (by at_point) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by at_point) (fun a ha => ?_)
  have hc : GoodAt tanf (s.tbar tanf) TB _ := (p.good.wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (s.f1 TB s.P j a % 2 ^ s.D)
    (delta TB s.P s.W1 s.D 6 s.P j a % 2 ^ s.D)
  · exact lv_read _ hc.tanf 6 s.D (s.P * s.stride + j * 64) a (s.f1 TB s.P j) p.fuel1
      (tab_L1 p.fits p.holds s.P j hj le_rfl) (by simpa using ha) _ _ _ _ (by at_point)
      (by at_point) (by at_point) (by at_point)
  · exact lookup1_K p.small _ hc _ _ _ _ _ _ _ s.P s.mx s.W1 s.D s.P j a (by at_point) (by at_point)
      (by at_point) (by at_point) (by at_point) (by at_point) (by at_point)
      (by at_point)
  · rfl

theorem cL3c_holds (i : Nat) (hi : i < s.P) :
    SProp'.holds gDefs F (c₀.withVar "i" (i : ℂ)) cL3c := by
  refine holds_allLt _ _ _ _ _ _ 64 (by at_point) (fun a ha => ?_)
  have hc : GoodAt tanf (s.tbar tanf) TB _ := (p.good.wv "i" (i : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f3c TB i a % 2 ^ (s.ell + 1)) (f3c TB i a)
  · exact lv_read _ hc.tanf 6 (s.ell + 1) (i * s.stride + s.offL3c) a (f3c TB i) p.fuel3
      (tab_L3c p.fits p.holds i hi.le)
      (by simpa using ha) _ _ _ _ (by at_point) (by at_point) (by at_point)
      (by at_point)
  · exact lookup3c_K p.small _ hc _ _ i a (p.one_lt hi) (by at_point) (by at_point)
  · exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (p.pos hi)).trans_le (p.le_word hi))

theorem cL3a_holds (i : Nat) (hi : i < s.P) :
    SProp'.holds gDefs F (c₀.withVar "i" (i : ℂ)) cL3a := by
  refine holds_allLt _ _ _ _ _ _ 5 (by at_point) (fun u hu => ?_)
  refine holds_allLt _ _ _ _ _ _ 7 (by at_point) (fun k hk => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by at_point) (fun a ha => ?_)
  have hc : GoodAt tanf (s.tbar tanf) TB _ :=
    (((p.good.wv "i" (i : ℂ)).wv "u" (u : ℂ)).wv "k" (k : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (s.f3a TB i ((u + 2) * 7 + k) a % 2 ^ (s.ell + 1))
    ((2 ^ (s.ell + 1) - (TB.pr i - v3a TB i (u + 2) k a) % TB.pr i) % 2 ^ (s.ell + 1))
  · exact lv_read _ hc.tanf 6 (s.ell + 1) (i * s.stride + (s.offL3c + 64) + ((u + 2) * 7 + k) * 64)
      a
      (s.f3a TB i ((u + 2) * 7 + k)) p.fuel3
      (tab_L3a p.fits p.holds i _ (by omega) (by omega) hi.le) (by simpa using ha)
      _ _ _ _ (by at_point) (by at_point) (by at_point) (by at_point)
  · exact val_negmod _ _ _ _ _ (s.ell + 1) (TB.pr i) (v3a TB i (u + 2) k a) (by at_point)
      (pAt_K p.small _ hc _ i (by at_point))
      (lookup3a_K p.small _ hc _ _ _ _ _ i (u + 2) k a (p.one_lt hi) (by at_point)
        (by at_point) (by at_point) (by at_point) (by at_point))
      (p.pos hi) (p.le_word hi) (v3a_lt TB (p.pos hi) _ _ _).le
  · unfold f3a
    rw [show ((u + 2) * 7 + k) / 7 = u + 2 by omega, show ((u + 2) * 7 + k) % 7 = k by omega,
      Nat.mod_mod]

theorem cL4a_holds (i : Nat) (hi : i ≤ s.P) :
    SProp'.holds gDefs F (c₀.withVar "i" (i : ℂ)) cL4a := by
  refine holds_allLt _ _ _ _ _ _ s.W4 (by at_point) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 32 (by at_point) (fun a ha => ?_)
  have hc : GoodAt tanf (s.tbar tanf) TB _ :=
    ((p.good.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  have hw := s.wc4_lt TB p.fits i j a
  apply holds_eq _ _ _ _ _ (s.f4 TB i (2 * j) a % 2 ^ (s.f + 1))
    ((2 ^ (s.f + 1) - (s.trunc - s.wc4 TB i j a) % s.trunc) % 2 ^ (s.f + 1))
  · exact lv_read _ hc.tanf 5 (s.f + 1) (i * s.stride + s.offL4 + (2 * j) * 32) a
      (s.f4 TB i (2 * j)) p.fuel4
      (tab_L4 p.fits p.holds i _ (by omega) hi) (by simpa using ha) _ _ _ _ (by at_point)
      (by at_point) (by at_point) (by at_point)
  · exact val_negmod _ _ _ _ _ (s.f + 1) s.trunc (s.wc4 TB i j a) (by at_point) (by at_point)
      (lookup4_K p.small _ hc _ _ _ _ i j a (by at_point) (by at_point) (by at_point) (by at_point)
      (by at_point) (by at_point) (by at_point))
      p.fits.trunc_pos p.fits.trunc_le (by omega)
  · unfold f4
    rw [ite_eq_left (show 2 * j % 2 = 0 by omega), show 2 * j / 2 = j by omega, Nat.mod_mod]

theorem cL4b_holds (i : Nat) (hi : i ≤ s.P) :
    SProp'.holds gDefs F (c₀.withVar "i" (i : ℂ)) cL4b := by
  refine holds_allLt _ _ _ _ _ _ s.W4 (by at_point) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 32 (by at_point) (fun a ha => ?_)
  have hc : GoodAt tanf (s.tbar tanf) TB _ :=
    ((p.good.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  have hw := s.wc4_lt TB p.fits i j a
  apply holds_eq _ _ _ _ _ (s.f4 TB i (2 * j + 1) a % 2 ^ (s.f + 1))
    (2 ^ (s.f + 1) - (s.trunc - (s.trunc - s.wc4 TB i j a) % s.trunc))
  · exact lv_read _ hc.tanf 5 (s.f + 1) (i * s.stride + s.offL4 + (2 * j + 1) * 32) a
      (s.f4 TB i (2 * j + 1))
      p.fuel4 (tab_L4 p.fits p.holds i _ (by omega) hi) (by simpa using ha) _ _ _ _ (by at_point)
      (by at_point) (by at_point) (by at_point)
  · exact val_subsubmod _ _ _ _ _ (s.f + 1) s.trunc (s.wc4 TB i j a) (by at_point) (by at_point)
      (lookup4_K p.small _ hc _ _ _ _ i j a (by at_point) (by at_point) (by at_point) (by at_point)
      (by at_point) (by at_point) (by at_point))
      p.fits.trunc_pos p.fits.trunc_le (by omega)
  · unfold f4
    rw [ite_eq_right (show ¬ ((2 * j + 1) % 2 = 0) by omega), show (2 * j + 1) / 2 = j by omega]
    have hm : (s.trunc - s.wc4 TB i j a) % s.trunc < s.trunc :=
      Nat.mod_lt _ p.fits.trunc_pos
    apply Nat.mod_eq_of_lt
    have := p.fits.trunc_le
    omega

theorem cL4t_holds (i : Nat) :
    SProp'.holds gDefs F (c₀.withVar "i" (i : ℂ)) cL4t := by
  refine holds_allLt _ _ _ _ _ _ s.W4 (by at_point) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 2 (by at_point) (fun cube hcube => ?_)
  refine holds_allLt _ _ _ _ _ _ (s.f + 1) (by at_point) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 4 (by at_point) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by at_point) (fun mH hmH => ?_)
  have hc : GoodAt tanf (s.tbar tanf) TB _ :=
    (((((p.good.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "cube" (cube : ℂ)).wv
    "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law p.small _ hc _ _ _ _ (i * s.stride + s.offL4 + j * 64 + cube * 32) b mL mH 4
    (by
      have := p.fits.l4
      rw [show i * s.stride + s.offL4 + j * 64 + cube * 32 =
        i * s.stride + (s.offL4 + j * 64 + cube * 32) by omega]
      exact splitWidth_hi i (by omega) (by omega)) hmL (by have := p.fits.f; omega) hmH (by at_point) (by at_point)
    (by at_point) (by at_point)

theorem cT3c_holds (i : Nat) :
    SProp'.holds gDefs F (c₀.withVar "i" (i : ℂ)) cT3c := by
  refine holds_allLt _ _ _ _ _ _ (s.ell + 1) (by at_point) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by at_point) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by at_point) (fun mH hmH => ?_)
  have hc : GoodAt tanf (s.tbar tanf) TB _ :=
    (((p.good.wv "i" (i : ℂ)).wv "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law p.small _ hc _ _ _ _ (i * s.stride + s.offL3c) b mL mH 8
    (splitWidth_lo p.fits i p.lo) hmL (by have := p.fits.ell; omega) hmH (by at_point) (by at_point)
    (by at_point) (by at_point)

/-- the coherent pair's cube-1 block at `idx` reads back `f3b1`. -/
theorem read3b1 (c : Ctx) (hc : GoodAt tanf (s.tbar tanf) TB c) (i idx a : Nat) (hi : i < s.P)
    (h1 : 28 ≤ idx) (h2 : idx < 98) (ha : a < 64) (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = ((6 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = ((s.ell + 1 : Nat) : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te =
    ((i * s.stride + s.offL3b + (2 * idx + 1) * 64 : Nat) : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (a : ℂ)) :
    SExpr.evalF gDefs F c (.app "lookupVal" [Ae, We, Te, ADe])
      = ((f3b1 TB i idx a : Nat) : ℂ) := by
  have h := lv_read c hc.tanf 6 (s.ell + 1) _ a (s.f3b TB i (2 * idx + 1)) p.fuel3
    (tab_L3b p.fits p.holds i _ (by omega) (by omega) hi.le) (by simpa using ha) Ae We Te ADe hA
    hW hT hAD
  rwa [s.f3b_c1 TB, Nat.mod_eq_of_lt ((f3b1_lt TB (p.pos hi) idx a).trans_le (p.le_word hi))] at h

/-- the coherent pair's cube-0 block at `idx` reads back the complement of `f3b1`. -/
theorem read3b0 (c : Ctx) (hc : GoodAt tanf (s.tbar tanf) TB c) (i idx a : Nat) (hi : i ≤ s.P)
    (h1 : 28 ≤ idx)
    (h2 : idx < 98) (ha : a < 64) (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = ((6 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = ((s.ell + 1 : Nat) : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = ((i * s.stride + s.offL3b + 2 * idx * 64 : Nat) : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (a : ℂ)) :
    SExpr.evalF gDefs F c (.app "lookupVal" [Ae, We, Te, ADe])
      = (((2 ^ (s.ell + 1) - (TB.pr i - f3b1 TB i idx a)) % 2 ^ (s.ell + 1) : Nat) : ℂ) := by
  have h := lv_read c hc.tanf 6 (s.ell + 1) _ a (s.f3b TB i (2 * idx)) p.fuel3
    (tab_L3b p.fits p.holds i _ (by omega) (by omega) hi) (by simpa using ha) Ae We Te ADe hA
    hW hT hAD
  rwa [s.f3b_c0 TB, Nat.mod_mod] at h

theorem cL3bK_holds (i u2 : Nat) (hi : i < s.P) (hu2 : u2 < 5) :
    SProp'.holds gDefs F ((c₀.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)) cL3bK := by
  refine holds_allLt _ _ _ _ _ _ 7 (by at_point) (fun k hk => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by at_point) (fun a ha => ?_)
  have hc : GoodAt tanf (s.tbar tanf) TB _ :=
    (((p.good.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k" (k : ℂ)).wv "addr" (a : ℂ)
  refine holds_and ?_ ?_
  · apply holds_eq _ _ _ _ _ (f3b1 TB i ((6 - u2) * 14 + k) a) (v3inv TB i (6 - u2) k a)
    · exact read3b1 p _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (by at_point)
        (by at_point) (by at_point) (by at_point)
    · exact lookup3aInv_K p.small _ hc _ _ _ _ _ i (6 - u2) k a (p.one_lt hi) (by at_point)
        (by at_point) (by at_point) (by at_point) (by at_point)
    · exact f3b1_lo TB i _ k a hk
  · apply holds_eq _ _ _ _ _ (f3b1 TB i ((6 - u2) * 14 + 7 + k) a)
      ((TB.pr i - v3a TB i (6 - u2) k a) % TB.pr i)
    · exact read3b1 p _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (by at_point)
        (by at_point) (by at_point) (by at_point)
    · exact val_modsub _ _ _ _ (TB.pr i) (v3a TB i (6 - u2) k a)
        (pAt_K p.small _ hc _ i (by at_point))
        (lookup3a_K p.small _ hc _ _ _ _ _ i (6 - u2) k a (p.one_lt hi) (by at_point)
          (by at_point) (by at_point) (by at_point) (by at_point))
        (p.pos hi) (v3a_lt TB (p.pos hi) _ _ _).le
    · exact f3b1_hi TB i _ k a hk

theorem cRd_holds (i u2 k2 r : Nat) (hi : i < s.P) (hu2 : u2 < 5) (hr : r < 14)
    (eB : SExpr)
    (hB : ∀ a f : Nat, SExpr.evalF gDefs f
      ((((c₀.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "addr" (a : ℂ)) eB = ((i * s.stride + s.offL3b + 2 * ((6 - u2) * 14 + r) * 64 : Nat) : ℂ)) :
    SProp'.holds gDefs F
      (((c₀.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) (cRd eB) := by
  refine holds_allLt _ _ _ _ _ _ 64 (by at_point) (fun a ha => ?_)
  have hc : GoodAt tanf (s.tbar tanf) TB _ :=
    (((p.good.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)).wv "addr" (a : ℂ)
  have hB64 : ∀ f, SExpr.evalF gDefs f
      ((((c₀.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "addr" (a : ℂ)) (.add eB eP16)
      = ((i * s.stride + s.offL3b + (2 * ((6 - u2) * 14 + r) + 1) * 64 : Nat) : ℂ) := by
    intro f; rw [evalF_add_any, hB]; at_point
  refine holds_and ?_ ?_
  · exact holds_lt _ _ _ _ _ _ _
      (read3b1 p _ hc i ((6 - u2) * 14 + r) a hi (by omega) (by omega) ha _ _ _ _
        (by at_point) (by at_point) hB64 (by at_point))
      (pAt_K p.small _ hc _ i (by at_point)) (f3b1_lt TB (p.pos hi) _ a)
  · exact holds_eq _ _ _ _ _ _ _
      (read3b0 p _ hc i _ a hi.le (by omega) (by omega) ha _ _ _ _ (by at_point)
        (by at_point) (hB a) (by at_point))
      (val_compl _ _ _ _ _ (s.ell + 1) (TB.pr i) (f3b1 TB i ((6 - u2) * 14 + r) a) (by at_point)
        (pAt_K p.small _ hc _ i (by at_point))
        (read3b1 p _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (by at_point)
          (by at_point) hB64 (by at_point))
        (p.le_word hi) (f3b1_lt TB (p.pos hi) _ a).le) rfl

theorem cTb_holds (i u2 k2 r : Nat) (hu2 : u2 < 5) (hr : r < 14) (eB : SExpr)
    (hB : ∀ cube b mL mH f : Nat, SExpr.evalF gDefs f
      (((((((c₀.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "cube" (cube : ℂ)).withVar "b" (b : ℂ)).withVar "mL" (mL : ℂ)).withVar "mH" (mH : ℂ))
        eB = ((i * s.stride + s.offL3b + 2 * ((6 - u2) * 14 + r) * 64 : Nat) : ℂ)) :
    SProp'.holds gDefs F
      (((c₀.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) (cTb eB) := by
  refine holds_allLt _ _ _ _ _ _ 2 (by at_point) (fun cube hcube => ?_)
  refine holds_allLt _ _ _ _ _ _ (s.ell + 1) (by at_point) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by at_point) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by at_point) (fun mH hmH => ?_)
  have hc : GoodAt tanf (s.tbar tanf) TB _ :=
    ((((((p.good.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)).wv
    "cube" (cube : ℂ)).wv "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law p.small _ hc _ _ _ _
    (i * s.stride + s.offL3b + 2 * ((6 - u2) * 14 + r) * 64 + cube * 64)
    b mL mH 8 (by
      have := p.fits.l3b
      rw [show i * s.stride + s.offL3b + 2 * ((6 - u2) * 14 + r) * 64 + cube * 64 =
        i * s.stride + (s.offL3b + 2 * ((6 - u2) * 14 + r) * 64 + cube * 64) by omega]
      exact splitWidth_lo p.fits i (by omega)) hmL (by have := p.fits.ell; omega) hmH
    (fun f => by simp only [evalF_add_any, evalF_mul_any, hB]; at_point)
    (fun f => by simp only [evalF_add_any, evalF_mul_any, hB]; at_point)
    (by at_point) (by at_point)

theorem cL3bK2_holds (i u2 : Nat) (hi : i < s.P) (hu2 : u2 < 5) :
    SProp'.holds gDefs F ((c₀.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ))
      cL3bK2 := by
  refine holds_allLt _ _ _ _ _ _ 7 (by at_point) (fun k2 hk2 => ?_)
  have hle : SProp'.holds gDefs F
      (((c₀.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) cPle :=
    holds_le _ _ _ _ _ _ _
      (pAt_K p.small _ (((p.good.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)) _ i
        (by at_point)) (by at_point) (p.prime i hi).2
  exact holds_and hle (holds_and
    (cRd_holds p i u2 k2 (6 - k2) hi hu2 (by omega) eB1 (by at_point))
    (holds_and (cTb_holds p i u2 k2 (6 - k2) hu2 (by omega) eB1 (by at_point))
      (holds_and hle (holds_and
        (cRd_holds p i u2 k2 (13 - k2) hi hu2 (by omega) eB2 (by at_point))
        (cTb_holds p i u2 k2 (13 - k2) hu2 (by omega) eB2 (by at_point))))))

/-- **The per-prime table laws** (conjunct 57 of the program's `requires`) hold at the point: loop
1, loop 3 forward, negated and as a coherent pair, the loop-4 blocks, and the transposed phase
tables, for every prime. -/
theorem prime_laws : SProp'.holds gDefs F c₀ (.allLt "i" (sv "P") (.and cL1 (.and cL3c (.and cL3a
    (.and (.and cL4a (.and cL4t cL4b)) (.and cT3c (.allLt "u2" (.sub (sv "W3a") (sl 2))
      (.and cL3bK cL3bK2)))))))) := by
  refine holds_allLt _ _ _ _ _ _ s.P (by at_point) (fun i hi => ?_)
  exact holds_and (cL1_holds p i hi.le)
    (holds_and (cL3c_holds p i hi) (holds_and (cL3a_holds p i hi)
    (holds_and (holds_and (cL4a_holds p i hi.le)
    (holds_and (cL4t_holds p i) (cL4b_holds p i hi.le)))
      (holds_and (cT3c_holds p i) (holds_allLt _ _ _ _ _ _ 5 (by at_point)
        (fun u2 hu2 => holds_and (cL3bK_holds p i u2 hi hu2) (cL3bK2_holds p i u2 hi hu2)))))))

/-- **The law of the top table** (conjunct 58): block `P` reads back
`lookup1(P, mx, D, w1, P, j, addr)`. -/
theorem top_law : SProp'.holds gDefs F c₀ cL58 := cL58_holds p

end laws

#verify_clean prime_laws
#verify_clean top_law

end FormalRV.Audit.Gidney2025.BlockTables.Layout
