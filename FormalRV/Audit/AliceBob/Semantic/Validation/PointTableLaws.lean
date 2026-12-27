import FormalRV.Audit.AliceBob.Semantic.Validation.PointTables
import FormalRV.Audit.AliceBob.Semantic.Top.TopRow

/-!
# The two table-law clauses at the RSA-2048 point of `AliceBob.prog`

This module proves the two table-law clauses (clauses 57 and 58) of the parsed top `requires` of
`alicebob` at the RSA-2048 point `pctx` of `PointTables` (same namespace), as
`Gidney2025/Semantic/Validation/PaperPointTableLaws` proves them at that audit's paper point:
`clause57_holds` gives every per-prime table law and `clause58_holds` the top table.

## Section map

- §1 the two clauses as parsed (`conj57_eq`, `conj58_eq`: Gidney2025's leaves 57 and 58), the evaluator
  `evab` and the value lemmas at fuel `F + 3000`;
- §2 one lemma per clause of clause 57, symbolic in every bound variable, and the two clauses.

## Conventions

The clause shapes (`cL1`, …, `cL58`) are the parsed syntax, shared with Gidney2025's `WitnessTablesAt`:
the two programs state the same table laws, in the widths `D`, `ell + 1` and `f + 1`, which are `31`, `21`
and `34` here. Every per-prime fact (`2 ≤ p`, `p ≤ 2^20`) is the certificate theorem
`RSA2048ResidueAB.primes_bounds` at the bound index `i < 22658`; nothing is enumerated. `decide` only
discharges string-literal name disequalities inside `evab`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.AliceBob.Semantic.Validation

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail (bitN valN_mod valN_sub valN_pow valN_shr holds_eq holds_lt holds_le bit_value_gen)
open FormalRV.Audit.Gidney2025.WitnessTables (anfTab anfFoldN_anfTab tbarOf tbarOf_bitN)
open FormalRV.Audit.Gidney2025.AnfFold (anfFuel lookupVal_value_at)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs pAt_app_value)
open FormalRV.Audit.Gidney2025.HoareLoop1Lookup (delta lookup1_app_value)
open FormalRV.Audit.Gidney2025.HoareLoop3Values (lookup3c_app_value lookup3a_app_value)
open FormalRV.Audit.Gidney2025.HoareContributionValues (lookup4_app_value)
open FormalRV.Audit.Gidney2025.WitnessTablesAt (lv_withVar_ne natCast_sub_of_le sv sl eIPS eEll1 eF1 ePAt eW3x2 eP16 eT eB1 eB2 holds_allLt holds_and val_negmod val_subsubmod val_modsub val_compl cL1 cL3c cL3a cL4a cL4t cL4b cT3c cL3bK cPle cRd cTb cL3bK2 cL58)
open FormalRV.Audit.Gidney2025.PointContext (GoodAt GoodAt.wv goodAt_pointCtx lookup3aInv_gval
  v3a v3inv f3c f3b1 v3a_lt f3b1_lt f3b1_lo f3b1_hi)
open FormalRV.Audit.Gidney2025.OnePrimeFramed (conj)
open FormalRV.Audit.AliceBob.Semantic.Top (abtrow)
open FormalRV.Audit.Gidney2025

/-! ## §1  The clauses, the evaluator and the value lemmas at fuel `F + 3000` -/

/-- clause 57 of the row's `requires`, spelled out: the per-prime table laws, in the clause shapes of
Gidney2025's leaf 57 -/
theorem conj57_eq : conj 57 abtrow.requires =
    .allLt "i" (sv "P") (.and cL1 (.and cL3c (.and cL3a (.and (.and cL4a (.and cL4t cL4b))
      (.and cT3c (.allLt "u2" (.sub (sv "W3a") (sl 2)) (.and cL3bK cL3bK2))))))) := rfl

/-- clause 58 of the row's `requires`, spelled out: the top table -/
theorem conj58_eq : conj 58 abtrow.requires = cL58 := rfl

/-- evaluate a fuel-free arithmetic `SExpr` in a context of the point to a natural number: every
subtraction is discharged as a natural one by `omega`, then the two sides compare in `ℕ`. -/
macro "evab" : tactic => `(tactic| (simp (disch := first | omega | decide) only [evalF_add_any,
    evalF_mul_any, evalF_sub_any, evalF_var_any, evalF_lit_any, evalF_pow_any, evalF_fdiv_any,
    lookupVar_withVar_shadows, lv_withVar_ne, sv, sl,
    pv_P, pv_W1, pv_w1, pv_D, pv_w3, pv_W3a, pv_W3b, pv_ell, pv_w4, pv_W4, pv_f,
    pv_trunc, pv_primeStride, pv_offL1, pv_offL3b, pv_offL3c, pv_offL4, pv_mx, pv_my, pv_cl,
    toI_natCast, zpow_natCast, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_pow, natCast_sub_of_le,
    Nat.cast_inj, Nat.cast_eq_zero, ← Int.ofNat_fdiv, Int.cast_natCast, eIPS, eEll1, eF1, eW3x2,
    eP16, eT, eB1, eB2, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv,
    Nat.reducePow, Nat.reduceEqDiff, reduceIte] <;> omega))

/-- the point's context carries the point's tables (`PointContext.goodAt_pointCtx` here) -/
theorem pctx_good : GoodAt tanfR tbarR TR pctx := goodAt_pointCtx params tanfR tbarR TR 1686

theorem fuelL1 : anfFuel 6 31 (2 ^ 6) + 2 ≤ 3000 := by unfold anfFuel; norm_num
theorem fuelL3 : anfFuel 6 21 (2 ^ 6) + 2 ≤ 3000 := by unfold anfFuel; norm_num
theorem fuelL4 : anfFuel 5 34 (2 ^ 5) + 2 ≤ 3000 := by unfold anfFuel; norm_num

/-- a `lookupVal` over a block holding `anfTab a W g` reads back `g addr % 2^W`. -/
theorem lv_read (F : Nat) (c : Ctx) (harr : ∀ j, c.lookupArr "Tanf" j = ((tanfR j : Nat) : ℂ))
    (a W tOff addr : Nat) (g : Nat → Nat) (hF : anfFuel a W (2 ^ a) + 2 ≤ 3000)
    (htab : ∀ s, s < 2 ^ a → tanfR (tOff + s) = anfTab a W g s) (haddr : addr < 2 ^ a)
    (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = (a : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = (W : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = (tOff : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (addr : ℂ)) :
    SExpr.evalF gDefs (F + 3000) c (.app "lookupVal" [Ae, We, Te, ADe])
      = ((g addr % 2 ^ W : Nat) : ℂ) := by
  obtain ⟨G, hG⟩ : ∃ G, F + 3000 = G + anfFuel a W (2 ^ a) + 2 :=
    ⟨F + 3000 - (anfFuel a W (2 ^ a) + 2), by omega⟩
  rw [hG, lookupVal_value_at tanfR a W tOff addr G c harr Ae We Te ADe hA hW hT hAD,
    anfFoldN_anfTab tanfR a W tOff g htab addr haddr]

theorem pAt_K (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (iE : SExpr) (i : Nat)
    (hi : ∀ f, SExpr.evalF gDefs f c iE = (i : ℂ)) :
    SExpr.evalF gDefs (F + 3000) c (.app "pAt" [iE]) = ((TR.pr i : Nat) : ℂ) := by
  have h := pAt_app_value (F + 2998) c iE i (hi _) TR.pr hc.tab.1
  rwa [show F + 2998 + 2 = F + 3000 by omega] at h

theorem lookup1_K (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (P M D W I J A : SExpr)
    (p mx W1 d i j a : Nat) (hW1 : c.lookupVar "W1" = (W1 : ℂ))
    (hP : ∀ f, SExpr.evalF gDefs f c P = (p : ℂ)) (hM : ∀ f, SExpr.evalF gDefs f c M = (mx : ℂ))
    (hD : ∀ f, SExpr.evalF gDefs f c D = (d : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((6 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 3000) c (.app "lookup1" [P, M, D, W, I, J, A])
      = ((delta TR p W1 d 6 i j a % 2 ^ d : Nat) : ℂ) := by
  have h := lookup1_app_value (F + 2987) c P M D W I J A p mx d 6 i j a TR hc.tab W1
    hW1 (hP _) (hM _) (hD _) (hW _) (hI _) (hJ _) (hA _)
  rwa [show F + 2987 + 6 + 7 = F + 3000 by omega] at h

theorem lookup3c_K (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (I A : SExpr) (i a : Nat)
    (hp : 1 < TR.pr i)
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 3000) c (.app "lookup3cVal" [I, A]) = ((f3c TR i a : Nat) : ℂ) := by
  have h := lookup3c_app_value (F + 2996) c I A i a (hI _) (hA _) TR hc.tab hp
  rw [show F + 2996 + 4 = F + 3000 by omega] at h
  exact h

theorem lookup3a_K (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (W I J K A : SExpr) (i j k a : Nat)
    (hp : 1 < TR.pr i)
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((3 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hK : ∀ f, SExpr.evalF gDefs f c K = (k : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 3000) c (.app "lookup3aVal" [W, I, J, K, A])
      = ((v3a TR i j k a : Nat) : ℂ) := by
  have h := lookup3a_app_value (F + 2996) c W I J K A 3 i j k a (hW _) (hI _) (hJ _) (hK _)
    (hA _) TR hc.tab hp
  rw [show F + 2996 + 4 = F + 3000 by omega] at h
  exact h

theorem lookup3aInv_K (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (W I J K A : SExpr) (i j k a : Nat)
    (hp : 1 < TR.pr i)
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((3 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hK : ∀ f, SExpr.evalF gDefs f c K = (k : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 3000) c (.app "lookup3aInvVal" [W, I, J, K, A])
      = ((v3inv TR i j k a : Nat) : ℂ) := by
  have h := lookup3aInv_gval TR (F + 2994) c hc.tab W I J K A 3 i j k a hp (hW _) (hI _) (hJ _)
    (hK _) (hA _)
  rw [show F + 2994 + 6 = F + 3000 by omega] at h
  exact h

theorem lookup4_K (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (W I J A : SExpr) (i j a : Nat)
    (hP : c.lookupVar "P" = ((22658 : Nat) : ℂ))
    (hN : c.lookupVar "modN" = ((FormalRV.Shor.Witness.RSA2048.N : Nat) : ℂ))
    (ht : c.lookupVar "shT" = ((2015 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((5 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 3000) c (.app "lookup4Val" [W, I, J, A])
      = ((wc4 i j a : Nat) : ℂ) := by
  have h := lookup4_app_value (F + 2990) c W I J A 5 i j a TR hc.tab 22658
    FormalRV.Shor.Witness.RSA2048.N 2015 hP hN ht (hW _) (hI _) (hJ _) (hA _)
  rwa [show F + 2990 + 5 + 5 = F + 3000 by omega] at h

/-- the transposed-table bit law at a block `base` whose split multiplier is `m = 2^h`. -/
theorem bit_law (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (TbE TaE bE mHE : SExpr)
    (base b mL mH m : Nat) (hm : 2 ^ hOfR base = m) (hmL : mL < m)
    (hr : b * m + mL < 4096) (hmH : mH < 8)
    (hTb : ∀ f, SExpr.evalF gDefs f c TbE = ((base * 4096 + b * m + mL : Nat) : ℂ))
    (hTa : ∀ f, SExpr.evalF gDefs f c TaE = ((base + mL + m * mH : Nat) : ℂ))
    (hb : ∀ f, SExpr.evalF gDefs f c bE = (b : ℂ))
    (hmHE : ∀ f, SExpr.evalF gDefs f c mHE = (mH : ℂ)) :
    SProp'.holds gDefs (F + 3000) c
      (.cmp .eq (.app "bit" [.idx "Tbar" TbE, mHE]) (.app "bit" [.idx "Tanf" TaE, bE])) := by
  have h1 : ∀ f, SExpr.evalF gDefs f c (.idx "Tbar" TbE)
      = ((tbarR (base * 4096 + b * m + mL) : Nat) : ℂ) := by
    intro f; rw [evalF_idx_any, hTb, toN_natCast]; exact hc.tbar _
  have h2 : ∀ f, SExpr.evalF gDefs f c (.idx "Tanf" TaE)
      = ((tanfR (base + mL + m * mH) : Nat) : ℂ) := by
    intro f; rw [evalF_idx_any, hTa, toN_natCast]; exact hc.tanf _
  have hlaw := tbarOf_bitN hOfR 8 tanfR base b mL mH (by rw [hm]; exact hmL)
    (by rw [hm]; exact hr) hmH
  rw [hm] at hlaw
  apply holds_eq _ _ _ _ _ (bitN (tbarR (base * 4096 + b * m + mL)) mH)
    (bitN (tanfR (base + mL + m * mH)) b)
  · rw [show F + 3000 = F + 2999 + 1 by omega]
    exact bit_value_gen gDefs SubmaskPP.g_bit_lookup_at (F + 2999) c _ _ _ _ (h1 _) (hmHE _)
  · rw [show F + 3000 = F + 2999 + 1 by omega]
    exact bit_value_gen gDefs SubmaskPP.g_bit_lookup_at (F + 2999) c _ _ _ _ (h2 _) (hb _)
  · exact hlaw

/-! ## §2  The clauses, one lemma each, and the two table clauses -/

theorem cL1_holds (F i : Nat) :
    SProp'.holds gDefs (F + 3000) (pctx.withVar "i" (i : ℂ)) cL1 := by
  refine holds_allLt _ _ _ _ _ _ 214 (by evab) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evab) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ := ((pctx_good.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f1 i j a % 2 ^ 31)
    (delta TR 22658 214 31 6 i j a % 2 ^ 31)
  · exact lv_read F _ hc.tanf 6 31 (i * 32768 + j * 64) a (f1 i j) fuelL1 (tab_L1 i j hj)
      (by simpa using! ha) _ _ _ _ (fun f => by evab) (fun f => by evab) (fun f => by evab)
      (fun f => by evab)
  · exact lookup1_K F _ hc _ _ _ _ _ _ _ 22658 1152 214 31 i j a rfl (fun f => by evab)
      (fun f => by evab) (fun f => by evab) (fun f => by evab) (fun f => by evab) (fun f => by evab)
      (fun f => by evab)
  · rfl

theorem cL58_holds (F : Nat) : SProp'.holds gDefs (F + 3000) pctx cL58 := by
  refine holds_allLt _ _ _ _ _ _ 214 (by evab) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evab) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ := (pctx_good.wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f1 22658 j a % 2 ^ 31)
    (delta TR 22658 214 31 6 22658 j a % 2 ^ 31)
  · exact lv_read F _ hc.tanf 6 31 (22658 * 32768 + j * 64) a (f1 22658 j) fuelL1
      (tab_L1 22658 j hj) (by simpa using! ha) _ _ _ _ (fun f => by evab) (fun f => by evab)
      (fun f => by evab) (fun f => by evab)
  · exact lookup1_K F _ hc _ _ _ _ _ _ _ 22658 1152 214 31 22658 j a rfl (fun f => by evab)
      (fun f => by evab) (fun f => by evab) (fun f => by evab) (fun f => by evab) (fun f => by evab)
      (fun f => by evab)
  · rfl

theorem cL3c_holds (F i : Nat) (hi : i < 22658) :
    SProp'.holds gDefs (F + 3000) (pctx.withVar "i" (i : ℂ)) cL3c := by
  refine holds_allLt _ _ _ _ _ _ 64 (by evab) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ := (pctx_good.wv "i" (i : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f3c TR i a % 2 ^ 21) (f3c TR i a)
  · exact lv_read F _ hc.tanf 6 21 (i * 32768 + 13696) a (f3c TR i) fuelL3 (tab_L3c i)
      (by simpa using! ha) _ _ _ _ (fun f => by evab) (fun f => by evab) (fun f => by evab)
      (fun f => by evab)
  · exact lookup3c_K F _ hc _ _ i a (pr_one_lt hi) (fun f => by evab) (fun f => by evab)
  · exact Nat.mod_eq_of_lt (lt21 hi (Nat.mod_lt _ (pr_pos hi)))

theorem cL3a_holds (F i : Nat) (hi : i < 22658) :
    SProp'.holds gDefs (F + 3000) (pctx.withVar "i" (i : ℂ)) cL3a := by
  refine holds_allLt _ _ _ _ _ _ 5 (by evab) (fun u hu => ?_)
  refine holds_allLt _ _ _ _ _ _ 7 (by evab) (fun k hk => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evab) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ :=
    (((pctx_good.wv "i" (i : ℂ)).wv "u" (u : ℂ)).wv "k" (k : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f3a i ((u + 2) * 7 + k) a % 2 ^ 21)
    ((2 ^ 21 - (TR.pr i - v3a TR i (u + 2) k a) % TR.pr i) % 2 ^ 21)
  · exact lv_read F _ hc.tanf 6 21 (i * 32768 + 13760 + ((u + 2) * 7 + k) * 64) a
      (f3a i ((u + 2) * 7 + k)) fuelL3 (tab_L3a i _ (by omega) (by omega)) (by simpa using! ha)
      _ _ _ _ (fun f => by evab) (fun f => by evab) (fun f => by evab) (fun f => by evab)
  · exact val_negmod _ _ _ _ _ 21 (TR.pr i) (v3a TR i (u + 2) k a) (by evab)
      (pAt_K F _ hc _ i (fun f => by evab))
      (lookup3a_K F _ hc _ _ _ _ _ i (u + 2) k a (pr_one_lt hi) (fun f => by evab)
        (fun f => by evab) (fun f => by evab) (fun f => by evab) (fun f => by evab))
      (pr_pos hi) (pr_le21 hi) (v3a_lt TR (pr_pos hi) _ _ _).le
  · unfold f3a
    rw [show ((u + 2) * 7 + k) / 7 = u + 2 by omega, show ((u + 2) * 7 + k) % 7 = k by omega,
      Nat.mod_mod]

theorem cL4a_holds (F i : Nat) :
    SProp'.holds gDefs (F + 3000) (pctx.withVar "i" (i : ℂ)) cL4a := by
  refine holds_allLt _ _ _ _ _ _ 4 (by evab) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 32 (by evab) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ := ((pctx_good.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  have hw : wc4 i j a ≤ 4753864464 := wc4_bound i j a
  apply holds_eq _ _ _ _ _ (f4 i (2 * j) a % 2 ^ 34)
    ((2 ^ 34 - (4753864465 - wc4 i j a) % 4753864465) % 2 ^ 34)
  · exact lv_read F _ hc.tanf 5 34 (i * 32768 + 29568 + (2 * j) * 32) a (f4 i (2 * j)) fuelL4
      (tab_L4 i _ (by omega)) (by simpa using! ha) _ _ _ _ (fun f => by evab) (fun f => by evab)
      (fun f => by evab) (fun f => by evab)
  · exact val_negmod _ _ _ _ _ 34 4753864465 (wc4 i j a) (by evab) (by evab)
      (lookup4_K F _ hc _ _ _ _ i j a rfl rfl rfl (fun f => by evab) (fun f => by evab)
        (fun f => by evab) (fun f => by evab))
      (by norm_num) (by norm_num) (by omega)
  · unfold f4
    rw [ite_eq_left (show 2 * j % 2 = 0 by omega), show 2 * j / 2 = j by omega, Nat.mod_mod]

theorem cL4b_holds (F i : Nat) :
    SProp'.holds gDefs (F + 3000) (pctx.withVar "i" (i : ℂ)) cL4b := by
  refine holds_allLt _ _ _ _ _ _ 4 (by evab) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 32 (by evab) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ := ((pctx_good.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  have hw : wc4 i j a ≤ 4753864464 := wc4_bound i j a
  apply holds_eq _ _ _ _ _ (f4 i (2 * j + 1) a % 2 ^ 34)
    (2 ^ 34 - (4753864465 - (4753864465 - wc4 i j a) % 4753864465))
  · exact lv_read F _ hc.tanf 5 34 (i * 32768 + 29568 + (2 * j + 1) * 32) a (f4 i (2 * j + 1))
      fuelL4 (tab_L4 i _ (by omega)) (by simpa using! ha) _ _ _ _ (fun f => by evab)
      (fun f => by evab) (fun f => by evab) (fun f => by evab)
  · exact val_subsubmod _ _ _ _ _ 34 4753864465 (wc4 i j a) (by evab) (by evab)
      (lookup4_K F _ hc _ _ _ _ i j a rfl rfl rfl (fun f => by evab) (fun f => by evab)
        (fun f => by evab) (fun f => by evab))
      (by norm_num) (by norm_num) (by omega)
  · unfold f4
    rw [ite_eq_right (show ¬ ((2 * j + 1) % 2 = 0) by omega), show (2 * j + 1) / 2 = j by omega]
    have hm : (4753864465 - wc4 i j a) % 4753864465 < 4753864465 :=
      Nat.mod_lt _ (by norm_num)
    apply Nat.mod_eq_of_lt
    rw [show (2 : Nat) ^ 34 = 17179869184 by norm_num]
    omega

theorem cL4t_holds (F i : Nat) :
    SProp'.holds gDefs (F + 3000) (pctx.withVar "i" (i : ℂ)) cL4t := by
  refine holds_allLt _ _ _ _ _ _ 4 (by evab) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 2 (by evab) (fun cube hcube => ?_)
  refine holds_allLt _ _ _ _ _ _ 34 (by evab) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 4 (by evab) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evab) (fun mH hmH => ?_)
  have hc : GoodAt tanfR tbarR TR _ := (((((pctx_good.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "cube" (cube : ℂ)).wv
    "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 32768 + 29568 + j * 64 + cube * 32) b mL mH 4
    (hOfR_hi _ (by omega)) hmL (by omega) hmH (fun f => by evab) (fun f => by evab)
    (fun f => by evab) (fun f => by evab)

theorem cT3c_holds (F i : Nat) :
    SProp'.holds gDefs (F + 3000) (pctx.withVar "i" (i : ℂ)) cT3c := by
  refine holds_allLt _ _ _ _ _ _ 21 (by evab) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evab) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evab) (fun mH hmH => ?_)
  have hc : GoodAt tanfR tbarR TR _ :=
    (((pctx_good.wv "i" (i : ℂ)).wv "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 32768 + 13696) b mL mH 8 (hOfR_lo _ (by omega)) hmL
    (by omega) hmH (fun f => by evab) (fun f => by evab) (fun f => by evab) (fun f => by evab)

/-- the coherent pair's cube-1 block at `idx` reads back `f3b1`. -/
theorem read3b1 (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (i idx a : Nat) (hi : i < 22658)
    (h1 : 28 ≤ idx) (h2 : idx < 98) (ha : a < 64) (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = ((6 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = ((21 : Nat) : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = ((i * 32768 + 16960 + (2 * idx + 1) * 64 : Nat) : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (a : ℂ)) :
    SExpr.evalF gDefs (F + 3000) c (.app "lookupVal" [Ae, We, Te, ADe])
      = ((f3b1 TR i idx a : Nat) : ℂ) := by
  have h := lv_read F c hc.tanf 6 21 _ a (f3b i (2 * idx + 1)) fuelL3
    (tab_L3b i _ (by omega) (by omega)) (by simpa using! ha) Ae We Te ADe hA hW hT hAD
  rwa [f3b_c1, Nat.mod_eq_of_lt (lt21 hi (f3b1_lt TR (pr_pos hi) idx a))] at h

/-- the coherent pair's cube-0 block at `idx` reads back the complement of `f3b1`. -/
theorem read3b0 (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (i idx a : Nat)
    (h1 : 28 ≤ idx)
    (h2 : idx < 98) (ha : a < 64) (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = ((6 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = ((21 : Nat) : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = ((i * 32768 + 16960 + 2 * idx * 64 : Nat) : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (a : ℂ)) :
    SExpr.evalF gDefs (F + 3000) c (.app "lookupVal" [Ae, We, Te, ADe])
      = (((2 ^ 21 - (TR.pr i - f3b1 TR i idx a)) % 2 ^ 21 : Nat) : ℂ) := by
  have h := lv_read F c hc.tanf 6 21 _ a (f3b i (2 * idx)) fuelL3
    (tab_L3b i _ (by omega) (by omega)) (by simpa using! ha) Ae We Te ADe hA hW hT hAD
  rwa [f3b_c0, Nat.mod_mod] at h

theorem cL3bK_holds (F i u2 : Nat) (hi : i < 22658) (hu2 : u2 < 5) :
    SProp'.holds gDefs (F + 3000) ((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)) cL3bK := by
  refine holds_allLt _ _ _ _ _ _ 7 (by evab) (fun k hk => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evab) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ :=
    (((pctx_good.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k" (k : ℂ)).wv "addr" (a : ℂ)
  refine holds_and ?_ ?_
  · apply holds_eq _ _ _ _ _ (f3b1 TR i ((6 - u2) * 14 + k) a) (v3inv TR i (6 - u2) k a)
    · exact read3b1 F _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (fun f => by evab)
        (fun f => by evab) (fun f => by evab) (fun f => by evab)
    · exact lookup3aInv_K F _ hc _ _ _ _ _ i (6 - u2) k a (pr_one_lt hi) (fun f => by evab)
        (fun f => by evab) (fun f => by evab) (fun f => by evab) (fun f => by evab)
    · exact f3b1_lo TR i _ k a hk
  · apply holds_eq _ _ _ _ _ (f3b1 TR i ((6 - u2) * 14 + 7 + k) a)
      ((TR.pr i - v3a TR i (6 - u2) k a) % TR.pr i)
    · exact read3b1 F _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (fun f => by evab)
        (fun f => by evab) (fun f => by evab) (fun f => by evab)
    · exact val_modsub _ _ _ _ (TR.pr i) (v3a TR i (6 - u2) k a)
        (pAt_K F _ hc _ i (fun f => by evab))
        (lookup3a_K F _ hc _ _ _ _ _ i (6 - u2) k a (pr_one_lt hi) (fun f => by evab)
          (fun f => by evab) (fun f => by evab) (fun f => by evab) (fun f => by evab))
        (pr_pos hi) (v3a_lt TR (pr_pos hi) _ _ _).le
    · exact f3b1_hi TR i _ k a hk

theorem cRd_holds (F i u2 k2 r : Nat) (hi : i < 22658) (hu2 : u2 < 5) (hr : r < 14)
    (eB : SExpr)
    (hB : ∀ a f : Nat, SExpr.evalF gDefs f
      ((((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "addr" (a : ℂ)) eB = ((i * 32768 + 16960 + 2 * ((6 - u2) * 14 + r) * 64 : Nat) : ℂ)) :
    SProp'.holds gDefs (F + 3000)
      (((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) (cRd eB) := by
  refine holds_allLt _ _ _ _ _ _ 64 (by evab) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ :=
    (((pctx_good.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)).wv "addr" (a : ℂ)
  have hB64 : ∀ f, SExpr.evalF gDefs f
      ((((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "addr" (a : ℂ)) (.add eB eP16)
      = ((i * 32768 + 16960 + (2 * ((6 - u2) * 14 + r) + 1) * 64 : Nat) : ℂ) := by
    intro f; rw [evalF_add_any, hB]; evab
  refine holds_and ?_ ?_
  · exact holds_lt _ _ _ _ _ _ _
      (read3b1 F _ hc i ((6 - u2) * 14 + r) a hi (by omega) (by omega) ha _ _ _ _
        (fun f => by evab) (fun f => by evab) hB64 (fun f => by evab))
      (pAt_K F _ hc _ i (fun f => by evab)) (f3b1_lt TR (pr_pos hi) _ a)
  · exact holds_eq _ _ _ _ _ _ _
      (read3b0 F _ hc i _ a (by omega) (by omega) ha _ _ _ _ (fun f => by evab)
        (fun f => by evab) (hB a) (fun f => by evab))
      (val_compl _ _ _ _ _ 21 (TR.pr i) (f3b1 TR i ((6 - u2) * 14 + r) a) (by evab)
        (pAt_K F _ hc _ i (fun f => by evab))
        (read3b1 F _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (fun f => by evab)
          (fun f => by evab) hB64 (fun f => by evab))
        (pr_le21 hi) (f3b1_lt TR (pr_pos hi) _ a).le) rfl

theorem cTb_holds (F i u2 k2 r : Nat) (hu2 : u2 < 5) (hr : r < 14) (eB : SExpr)
    (hB : ∀ cube b mL mH f : Nat, SExpr.evalF gDefs f
      (((((((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "cube" (cube : ℂ)).withVar "b" (b : ℂ)).withVar "mL" (mL : ℂ)).withVar "mH" (mH : ℂ))
        eB = ((i * 32768 + 16960 + 2 * ((6 - u2) * 14 + r) * 64 : Nat) : ℂ)) :
    SProp'.holds gDefs (F + 3000)
      (((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) (cTb eB) := by
  refine holds_allLt _ _ _ _ _ _ 2 (by evab) (fun cube hcube => ?_)
  refine holds_allLt _ _ _ _ _ _ 21 (by evab) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evab) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evab) (fun mH hmH => ?_)
  have hc : GoodAt tanfR tbarR TR _ := ((((((pctx_good.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)).wv
    "cube" (cube : ℂ)).wv "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 32768 + 16960 + 2 * ((6 - u2) * 14 + r) * 64 + cube * 64)
    b mL mH 8 (hOfR_lo _ (by omega)) hmL (by omega) hmH
    (fun f => by simp only [evalF_add_any, evalF_mul_any, hB]; evab)
    (fun f => by simp only [evalF_add_any, evalF_mul_any, hB]; evab)
    (fun f => by evab) (fun f => by evab)

theorem cL3bK2_holds (F i u2 : Nat) (hi : i < 22658) (hu2 : u2 < 5) :
    SProp'.holds gDefs (F + 3000) ((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ))
      cL3bK2 := by
  refine holds_allLt _ _ _ _ _ _ 7 (by evab) (fun k2 hk2 => ?_)
  have hle : SProp'.holds gDefs (F + 3000)
      (((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) cPle :=
    holds_le _ _ _ _ _ _ _
      (pAt_K F _ (((pctx_good.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)) _ i
        (fun f => by evab)) (by evab) (pr_bounds i hi).2.2
  exact holds_and hle (holds_and
    (cRd_holds F i u2 k2 (6 - k2) hi hu2 (by omega) eB1 (fun a f => by evab))
    (holds_and (cTb_holds F i u2 k2 (6 - k2) hu2 (by omega) eB1 (fun _ _ _ _ f => by evab))
      (holds_and hle (holds_and
        (cRd_holds F i u2 k2 (13 - k2) hi hu2 (by omega) eB2 (fun a f => by evab))
        (cTb_holds F i u2 k2 (13 - k2) hu2 (by omega) eB2 (fun _ _ _ _ f => by evab))))))

/-- **CLAUSE 57 HOLDS AT THE POINT**: every per-prime table law of the parsed top `requires` of
`alicebob` (loop-1, loop-3 forward/negated/coherent-pair, loop-4 blocks, and the transposed phase
tables), for all `22658` primes, at every fuel above `3000`. -/
theorem clause57_holds (F : Nat) :
    SProp'.holds gDefs (F + 3000) pctx (conj 57 abtrow.requires) := by
  rw [conj57_eq]
  refine holds_allLt _ _ _ _ _ _ 22658 (by evab) (fun i hi => ?_)
  exact holds_and (cL1_holds F i) (holds_and (cL3c_holds F i hi) (holds_and (cL3a_holds F i hi)
    (holds_and (holds_and (cL4a_holds F i) (holds_and (cL4t_holds F i) (cL4b_holds F i)))
      (holds_and (cT3c_holds F i) (holds_allLt _ _ _ _ _ _ 5 (by evab)
        (fun u2 hu2 => holds_and (cL3bK_holds F i u2 hi hu2) (cL3bK2_holds F i u2 hi hu2)))))))

/-- **CLAUSE 58 HOLDS AT THE POINT**: the top table (`i := P = 22658`) reads back
`lookup1(P, mx, D, w1, P, j, addr)`. -/
theorem clause58_holds (F : Nat) :
    SProp'.holds gDefs (F + 3000) pctx (conj 58 abtrow.requires) := by
  rw [conj58_eq]
  exact cL58_holds F

#verify_clean clause57_holds
#verify_clean clause58_holds

end FormalRV.Audit.AliceBob.Semantic.Validation
