import FormalRV.Audit.Gidney2025Fixed.Semantic.Validation.PointTables

/-!
# The two table-law conjuncts at the Gidney2025Fixed `s = 1` point

This module proves the two table-law conjuncts (leaves 57 and 58) of the parsed top `requires` at the
`s = 1` RSA-2048 point `pctx` of `PointTables` (same namespace), as
`Gidney2025/Semantic/Validation/PaperPointTableLaws` proves them at the paper point: `leaf57_holds` gives
every per-prime table law and `leaf58_holds` the top table.

## Section map

- §1 the evaluator `evp` and the value lemmas at fuel `F + 101014`;
- §2 one lemma per clause of leaf 57, symbolic in every bound variable, and the two leaves.

## Conventions

The clause shapes (`cL1`, …, `cL58`, `leaf57_eq`, `leaf58_eq`) are the parsed syntax, shared with
`WitnessTablesAt`. Every per-prime fact (`2 ≤ p`, `p ≤ 2^21`) is the certificate theorem
`RSA2048ResidueL16.primes_bounds` at the bound index `i < 50064`; nothing is enumerated. `decide` only
discharges string-literal name disequalities inside `evp`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025Fixed.PointTables

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Binding (natEnv)
open FormalRV.QParamSpec.BasisRail (bitN toN_cast valN_mod valN_sub valN_mul valN_pow valN_lit
  valN_shr holds_eq holds_lt holds_le bit_value_gen)
open FormalRV.Audit.Gidney2025.WitnessPoint (leaf gAdmDefs gAdmDefs_is_gDefs)
open FormalRV.Audit.Gidney2025.WitnessTables (anfTab anfFoldN_anfTab tbarOf tbarOf_bitN)
open FormalRV.Audit.Gidney2025.AnfFold (anfFuel lookupVal_value_at)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs pAt_app_value)
open FormalRV.Audit.Gidney2025.HoarePrimeArithmetic (gpAt_app_value powMod_app_value)
open FormalRV.Audit.Gidney2025.HoareLoop1Lookup (delta lookup1_app_value)
open FormalRV.Audit.Gidney2025.HoareLoop3Values (lookup3c_app_value lookup3a_app_value)
open FormalRV.Audit.Gidney2025.HoareContributionValues
  (windowContribution windowContribution_le lookup4_app_value modInv_app_value)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Audit.Gidney2025.WitnessTablesAt (lv_withVar_self lv_withVar_ne ev_pow
  natCast_sub_of_le sv sl eIPS eEll1 eF1 ePAt eW3x2 eP16 eT eB1 eB2 holds_allLt holds_and
  val_negmod val_subsubmod val_modsub val_compl g_inv_lookup cL1 cL3c cL3a cL4a cL4t cL4b cT3c
  cL3bK cPle cRd cTb cL3bK2 cL58 leaf57_eq leaf58_eq)
open FormalRV.Shor.Witness.RSA2048ResidueL16 (primes gens dwT primes_bounds)
open FormalRV.Audit.Gidney2025.PointContext (GoodAt GoodAt.wv goodAt_pointCtx lookup3aInv_gval
  v3a v3inv f3c f3a f3b1 f3b v3a_lt f3b1_lt f3b_c0 f3b_c1 f3b1_lo f3b1_hi)
open FormalRV.Audit.Gidney2025

/-! ## §1  The evaluator and the value lemmas at fuel `F + 101014` -/

/-- evaluate a fuel-free arithmetic `SExpr` in a context of the point to a natural number: every
subtraction is discharged as a natural one by `omega`, then the two sides compare in `ℕ`. -/
macro "evp" : tactic => `(tactic| (simp (disch := first | omega | decide) only [evalF_add_any,
    evalF_mul_any, evalF_sub_any, evalF_var_any, evalF_lit_any, ev_pow, evalF_fdiv_any,
    lv_withVar_self, lv_withVar_ne, sv, sl,
    pv_P, pv_W1, pv_w1, pv_D, pv_w3, pv_W3a, pv_W3b, pv_ell, pv_w4, pv_W4, pv_f,
    pv_trunc, pv_primeStride, pv_offL1, pv_offL3b, pv_offL3c, pv_offL4, pv_mx, pv_my, pv_cl,
    toI_natCast, zpow_natCast, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_pow, natCast_sub_of_le,
    Nat.cast_inj, Nat.cast_eq_zero, ← Int.ofNat_fdiv, Int.cast_natCast, eIPS, eEll1, eF1, eW3x2,
    eP16, eT, eB1, eB2, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv,
    Nat.reducePow, Nat.reduceEqDiff, reduceIte] <;> omega))

/-- the point's context carries the point's tables (`PointContext.goodAt_pointCtx` here) -/
theorem point_good : GoodAt tanfR tbarR TR pctx := goodAt_pointCtx params tanfR tbarR TR 3457

theorem fuelL1 : anfFuel 6 33 (2 ^ 6) + 2 ≤ 101014 := by unfold anfFuel; norm_num
theorem fuelL3 : anfFuel 6 22 (2 ^ 6) + 2 ≤ 101014 := by unfold anfFuel; norm_num
theorem fuelL4 : anfFuel 5 36 (2 ^ 5) + 2 ≤ 101014 := by unfold anfFuel; norm_num

/-- a `lookupVal` over a block holding `anfTab a W g` reads back `g addr % 2^W`. -/
theorem lv_read (F : Nat) (c : Ctx) (harr : ∀ j, c.lookupArr "Tanf" j = ((tanfR j : Nat) : ℂ))
    (a W tOff addr : Nat) (g : Nat → Nat) (hF : anfFuel a W (2 ^ a) + 2 ≤ 101014)
    (htab : ∀ s, s < 2 ^ a → tanfR (tOff + s) = anfTab a W g s) (haddr : addr < 2 ^ a)
    (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = (a : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = (W : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = (tOff : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (addr : ℂ)) :
    SExpr.evalF gDefs (F + 101014) c (.app "lookupVal" [Ae, We, Te, ADe])
      = ((g addr % 2 ^ W : Nat) : ℂ) := by
  obtain ⟨G, hG⟩ : ∃ G, F + 101014 = G + anfFuel a W (2 ^ a) + 2 :=
    ⟨F + 101014 - (anfFuel a W (2 ^ a) + 2), by omega⟩
  rw [hG, lookupVal_value_at tanfR a W tOff addr G c harr Ae We Te ADe hA hW hT hAD,
    anfFoldN_anfTab tanfR a W tOff g htab addr haddr]

theorem pAt_K (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (iE : SExpr) (i : Nat)
    (hi : ∀ f, SExpr.evalF gDefs f c iE = (i : ℂ)) :
    SExpr.evalF gDefs (F + 101014) c (.app "pAt" [iE]) = ((TR.pr i : Nat) : ℂ) := by
  have h := pAt_app_value (F + 101012) c iE i (hi _) TR.pr hc.tab.1
  rwa [show F + 101012 + 2 = F + 101014 by omega] at h

theorem lookup1_K (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (P M D W I J A : SExpr)
    (p mx W1 d i j a : Nat) (hW1 : c.lookupVar "W1" = (W1 : ℂ))
    (hP : ∀ f, SExpr.evalF gDefs f c P = (p : ℂ)) (hM : ∀ f, SExpr.evalF gDefs f c M = (mx : ℂ))
    (hD : ∀ f, SExpr.evalF gDefs f c D = (d : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((6 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 101014) c (.app "lookup1" [P, M, D, W, I, J, A])
      = ((delta TR p W1 d 6 i j a % 2 ^ d : Nat) : ℂ) := by
  have h := lookup1_app_value (F + 101001) c P M D W I J A p mx d 6 i j a TR hc.tab W1
    hW1 (hP _) (hM _) (hD _) (hW _) (hI _) (hJ _) (hA _)
  rwa [show F + 101001 + 6 + 7 = F + 101014 by omega] at h

theorem lookup3c_K (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (I A : SExpr) (i a : Nat)
    (hp : 1 < TR.pr i)
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 101014) c (.app "lookup3cVal" [I, A]) = ((f3c TR i a : Nat) : ℂ) := by
  have h := lookup3c_app_value (F + 101010) c I A i a (hI _) (hA _) TR hc.tab hp
  rw [show F + 101010 + 4 = F + 101014 by omega] at h
  exact h

theorem lookup3a_K (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (W I J K A : SExpr) (i j k a : Nat)
    (hp : 1 < TR.pr i)
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((3 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hK : ∀ f, SExpr.evalF gDefs f c K = (k : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 101014) c (.app "lookup3aVal" [W, I, J, K, A])
      = ((v3a TR i j k a : Nat) : ℂ) := by
  have h := lookup3a_app_value (F + 101010) c W I J K A 3 i j k a (hW _) (hI _) (hJ _) (hK _)
    (hA _) TR hc.tab hp
  rw [show F + 101010 + 4 = F + 101014 by omega] at h
  exact h

theorem lookup3aInv_K (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (W I J K A : SExpr) (i j k a : Nat)
    (hp : 1 < TR.pr i)
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((3 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hK : ∀ f, SExpr.evalF gDefs f c K = (k : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 101014) c (.app "lookup3aInvVal" [W, I, J, K, A])
      = ((v3inv TR i j k a : Nat) : ℂ) := by
  have h := lookup3aInv_gval TR (F + 101008) c hc.tab W I J K A 3 i j k a hp (hW _) (hI _) (hJ _)
    (hK _) (hA _)
  rw [show F + 101008 + 6 = F + 101014 by omega] at h
  exact h

theorem lookup4_K (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (W I J A : SExpr) (i j a : Nat)
    (hP : c.lookupVar "P" = ((50064 : Nat) : ℂ))
    (hN : c.lookupVar "modN" = ((FormalRV.Shor.Witness.RSA2048.N : Nat) : ℂ))
    (ht : c.lookupVar "shT" = ((2013 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((5 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 101014) c (.app "lookup4Val" [W, I, J, A])
      = ((wc4 i j a : Nat) : ℂ) := by
  have h := lookup4_app_value (F + 101004) c W I J A 5 i j a TR hc.tab 50064
    FormalRV.Shor.Witness.RSA2048.N 2013 hP hN ht (hW _) (hI _) (hJ _) (hA _)
  rwa [show F + 101004 + 5 + 5 = F + 101014 by omega] at h

/-- the transposed-table bit law at a block `base` whose split multiplier is `m = 2^h`. -/
theorem bit_law (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (TbE TaE bE mHE : SExpr)
    (base b mL mH m : Nat) (hm : 2 ^ hOfR base = m) (hmL : mL < m)
    (hr : b * m + mL < 4096) (hmH : mH < 8)
    (hTb : ∀ f, SExpr.evalF gDefs f c TbE = ((base * 4096 + b * m + mL : Nat) : ℂ))
    (hTa : ∀ f, SExpr.evalF gDefs f c TaE = ((base + mL + m * mH : Nat) : ℂ))
    (hb : ∀ f, SExpr.evalF gDefs f c bE = (b : ℂ))
    (hmHE : ∀ f, SExpr.evalF gDefs f c mHE = (mH : ℂ)) :
    SProp'.holds gDefs (F + 101014) c
      (.cmp .eq (.app "bit" [.idx "Tbar" TbE, mHE]) (.app "bit" [.idx "Tanf" TaE, bE])) := by
  have h1 : ∀ f, SExpr.evalF gDefs f c (.idx "Tbar" TbE)
      = ((tbarR (base * 4096 + b * m + mL) : Nat) : ℂ) := by
    intro f; rw [evalF_idx_any, hTb, toN_cast]; exact hc.tbar _
  have h2 : ∀ f, SExpr.evalF gDefs f c (.idx "Tanf" TaE)
      = ((tanfR (base + mL + m * mH) : Nat) : ℂ) := by
    intro f; rw [evalF_idx_any, hTa, toN_cast]; exact hc.tanf _
  have hlaw := tbarOf_bitN hOfR 8 tanfR base b mL mH (by rw [hm]; exact hmL)
    (by rw [hm]; exact hr) hmH
  rw [hm] at hlaw
  apply holds_eq _ _ _ _ _ (bitN (tbarR (base * 4096 + b * m + mL)) mH)
    (bitN (tanfR (base + mL + m * mH)) b)
  · rw [show F + 101014 = F + 101013 + 1 by omega]
    exact bit_value_gen gDefs SubmaskPP.g_bit_lookup_at (F + 101013) c _ _ _ _ (h1 _) (hmHE _)
  · rw [show F + 101014 = F + 101013 + 1 by omega]
    exact bit_value_gen gDefs SubmaskPP.g_bit_lookup_at (F + 101013) c _ _ _ _ (h2 _) (hb _)
  · exact hlaw

/-! ## §2  The clauses, one lemma each, and the two leaves -/

theorem cL1_holds (F i : Nat) (hi : i ≤ 50064) : SProp'.holds gDefs (F + 101014) (pctx.withVar "i" (i : ℂ)) cL1 := by
  refine holds_allLt _ _ _ _ _ _ 506 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ := ((point_good.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f1 i j a % 2 ^ 33)
    (delta TR 50064 506 33 6 i j a % 2 ^ 33)
  · exact lv_read F _ hc.tanf 6 33 (i * 65536 + j * 64) a (f1 i j) fuelL1 (tab_L1 i j hj hi)
      (by simpa using ha) _ _ _ _ (fun f => by evp) (fun f => by evp) (fun f => by evp)
      (fun f => by evp)
  · exact lookup1_K F _ hc _ _ _ _ _ _ _ 50064 2028 506 33 i j a rfl (fun f => by evp)
      (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)
      (fun f => by evp)
  · rfl

theorem cL58_holds (F : Nat) : SProp'.holds gDefs (F + 101014) pctx cL58 := by
  refine holds_allLt _ _ _ _ _ _ 506 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ := (point_good.wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f1 50064 j a % 2 ^ 33)
    (delta TR 50064 506 33 6 50064 j a % 2 ^ 33)
  · exact lv_read F _ hc.tanf 6 33 (50064 * 65536 + j * 64) a (f1 50064 j) fuelL1
      (tab_L1 50064 j hj le_rfl) (by simpa using ha) _ _ _ _ (fun f => by evp) (fun f => by evp)
      (fun f => by evp) (fun f => by evp)
  · exact lookup1_K F _ hc _ _ _ _ _ _ _ 50064 2028 506 33 50064 j a rfl (fun f => by evp)
      (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)
      (fun f => by evp)
  · rfl

theorem cL3c_holds (F i : Nat) (hi : i < 50064) :
    SProp'.holds gDefs (F + 101014) (pctx.withVar "i" (i : ℂ)) cL3c := by
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ := (point_good.wv "i" (i : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f3c TR i a % 2 ^ 22) (f3c TR i a)
  · exact lv_read F _ hc.tanf 6 22 (i * 65536 + 32384) a (f3c TR i) fuelL3 (tab_L3c i hi.le)
      (by simpa using ha) _ _ _ _ (fun f => by evp) (fun f => by evp) (fun f => by evp)
      (fun f => by evp)
  · exact lookup3c_K F _ hc _ _ i a (pr_one_lt hi) (fun f => by evp) (fun f => by evp)
  · exact Nat.mod_eq_of_lt (lt22 hi (Nat.mod_lt _ (pr_pos hi)))

theorem cL3a_holds (F i : Nat) (hi : i < 50064) :
    SProp'.holds gDefs (F + 101014) (pctx.withVar "i" (i : ℂ)) cL3a := by
  refine holds_allLt _ _ _ _ _ _ 5 (by evp) (fun u hu => ?_)
  refine holds_allLt _ _ _ _ _ _ 7 (by evp) (fun k hk => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ :=
    (((point_good.wv "i" (i : ℂ)).wv "u" (u : ℂ)).wv "k" (k : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f3a TR i ((u + 2) * 7 + k) a % 2 ^ 22)
    ((2 ^ 22 - (TR.pr i - v3a TR i (u + 2) k a) % TR.pr i) % 2 ^ 22)
  · exact lv_read F _ hc.tanf 6 22 (i * 65536 + 32448 + ((u + 2) * 7 + k) * 64) a
      (f3a TR i ((u + 2) * 7 + k)) fuelL3 (tab_L3a i _ (by omega) (by omega) hi.le) (by simpa using ha)
      _ _ _ _ (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)
  · exact val_negmod _ _ _ _ _ 22 (TR.pr i) (v3a TR i (u + 2) k a) (by evp)
      (pAt_K F _ hc _ i (fun f => by evp))
      (lookup3a_K F _ hc _ _ _ _ _ i (u + 2) k a (pr_one_lt hi) (fun f => by evp)
        (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp))
      (pr_pos hi) (pr_le22 hi) (v3a_lt TR (pr_pos hi) _ _ _).le
  · unfold f3a
    rw [show ((u + 2) * 7 + k) / 7 = u + 2 by omega, show ((u + 2) * 7 + k) % 7 = k by omega,
      Nat.mod_mod]

theorem cL4a_holds (F i : Nat) (hi : i ≤ 50064) :
    SProp'.holds gDefs (F + 101014) (pctx.withVar "i" (i : ℂ)) cL4a := by
  refine holds_allLt _ _ _ _ _ _ 5 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 32 (by evp) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ := ((point_good.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  have hw : wc4 i j a ≤ 19015457860 := wc4_le i j a
  apply holds_eq _ _ _ _ _ (f4 i (2 * j) a % 2 ^ 36)
    ((2 ^ 36 - (19015457861 - wc4 i j a) % 19015457861) % 2 ^ 36)
  · exact lv_read F _ hc.tanf 5 36 (i * 65536 + 50112 + (2 * j) * 32) a (f4 i (2 * j)) fuelL4
      (tab_L4 i _ (by omega) hi) (by simpa using ha) _ _ _ _ (fun f => by evp) (fun f => by evp)
      (fun f => by evp) (fun f => by evp)
  · exact val_negmod _ _ _ _ _ 36 19015457861 (wc4 i j a) (by evp) (by evp)
      (lookup4_K F _ hc _ _ _ _ i j a rfl rfl rfl (fun f => by evp) (fun f => by evp)
        (fun f => by evp) (fun f => by evp))
      (by norm_num) (by norm_num) (by omega)
  · unfold f4
    rw [if_pos (show 2 * j % 2 = 0 by omega), show 2 * j / 2 = j by omega, Nat.mod_mod]

theorem cL4b_holds (F i : Nat) (hi : i ≤ 50064) :
    SProp'.holds gDefs (F + 101014) (pctx.withVar "i" (i : ℂ)) cL4b := by
  refine holds_allLt _ _ _ _ _ _ 5 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 32 (by evp) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ := ((point_good.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  have hw : wc4 i j a ≤ 19015457860 := wc4_le i j a
  apply holds_eq _ _ _ _ _ (f4 i (2 * j + 1) a % 2 ^ 36)
    (2 ^ 36 - (19015457861 - (19015457861 - wc4 i j a) % 19015457861))
  · exact lv_read F _ hc.tanf 5 36 (i * 65536 + 50112 + (2 * j + 1) * 32) a (f4 i (2 * j + 1))
      fuelL4 (tab_L4 i _ (by omega) hi) (by simpa using ha) _ _ _ _ (fun f => by evp)
      (fun f => by evp) (fun f => by evp) (fun f => by evp)
  · exact val_subsubmod _ _ _ _ _ 36 19015457861 (wc4 i j a) (by evp) (by evp)
      (lookup4_K F _ hc _ _ _ _ i j a rfl rfl rfl (fun f => by evp) (fun f => by evp)
        (fun f => by evp) (fun f => by evp))
      (by norm_num) (by norm_num) (by omega)
  · unfold f4
    rw [if_neg (show ¬ ((2 * j + 1) % 2 = 0) by omega), show (2 * j + 1) / 2 = j by omega]
    have hm : (19015457861 - wc4 i j a) % 19015457861 < 19015457861 :=
      Nat.mod_lt _ (by norm_num)
    apply Nat.mod_eq_of_lt
    rw [show (2 : Nat) ^ 36 = 68719476736 by norm_num]
    omega

theorem cL4t_holds (F i : Nat) :
    SProp'.holds gDefs (F + 101014) (pctx.withVar "i" (i : ℂ)) cL4t := by
  refine holds_allLt _ _ _ _ _ _ 5 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 2 (by evp) (fun cube hcube => ?_)
  refine holds_allLt _ _ _ _ _ _ 36 (by evp) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 4 (by evp) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mH hmH => ?_)
  have hc : GoodAt tanfR tbarR TR _ := (((((point_good.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "cube" (cube : ℂ)).wv
    "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 65536 + 50112 + j * 64 + cube * 32) b mL mH 4
    (hOfR_hi _ (by omega)) hmL (by omega) hmH (fun f => by evp) (fun f => by evp)
    (fun f => by evp) (fun f => by evp)

theorem cT3c_holds (F i : Nat) :
    SProp'.holds gDefs (F + 101014) (pctx.withVar "i" (i : ℂ)) cT3c := by
  refine holds_allLt _ _ _ _ _ _ 22 (by evp) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mH hmH => ?_)
  have hc : GoodAt tanfR tbarR TR _ :=
    (((point_good.wv "i" (i : ℂ)).wv "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 65536 + 32384) b mL mH 8 (hOfR_lo _ (by omega)) hmL
    (by omega) hmH (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)

/-- the coherent pair's cube-1 block at `idx` reads back `f3b1`. -/
theorem read3b1 (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (i idx a : Nat) (hi : i < 50064)
    (h1 : 28 ≤ idx) (h2 : idx < 98) (ha : a < 64) (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = ((6 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = ((22 : Nat) : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = ((i * 65536 + 35648 + (2 * idx + 1) * 64 : Nat) : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (a : ℂ)) :
    SExpr.evalF gDefs (F + 101014) c (.app "lookupVal" [Ae, We, Te, ADe])
      = ((f3b1 TR i idx a : Nat) : ℂ) := by
  have h := lv_read F c hc.tanf 6 22 _ a (f3b TR i (2 * idx + 1)) fuelL3
    (tab_L3b i _ (by omega) (by omega) hi.le) (by simpa using ha) Ae We Te ADe hA hW hT hAD
  rwa [f3b_c1, Nat.mod_eq_of_lt (lt22 hi (f3b1_lt TR (pr_pos hi) idx a))] at h

/-- the coherent pair's cube-0 block at `idx` reads back the complement of `f3b1`. -/
theorem read3b0 (F : Nat) (c : Ctx) (hc : GoodAt tanfR tbarR TR c) (i idx a : Nat) (hi : i ≤ 50064)
    (h1 : 28 ≤ idx)
    (h2 : idx < 98) (ha : a < 64) (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = ((6 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = ((22 : Nat) : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = ((i * 65536 + 35648 + 2 * idx * 64 : Nat) : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (a : ℂ)) :
    SExpr.evalF gDefs (F + 101014) c (.app "lookupVal" [Ae, We, Te, ADe])
      = (((2 ^ 22 - (TR.pr i - f3b1 TR i idx a)) % 2 ^ 22 : Nat) : ℂ) := by
  have h := lv_read F c hc.tanf 6 22 _ a (f3b TR i (2 * idx)) fuelL3
    (tab_L3b i _ (by omega) (by omega) hi) (by simpa using ha) Ae We Te ADe hA hW hT hAD
  rwa [f3b_c0, Nat.mod_mod] at h

theorem cL3bK_holds (F i u2 : Nat) (hi : i < 50064) (hu2 : u2 < 5) :
    SProp'.holds gDefs (F + 101014) ((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)) cL3bK := by
  refine holds_allLt _ _ _ _ _ _ 7 (by evp) (fun k hk => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ :=
    (((point_good.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k" (k : ℂ)).wv "addr" (a : ℂ)
  refine holds_and ?_ ?_
  · apply holds_eq _ _ _ _ _ (f3b1 TR i ((6 - u2) * 14 + k) a) (v3inv TR i (6 - u2) k a)
    · exact read3b1 F _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (fun f => by evp)
        (fun f => by evp) (fun f => by evp) (fun f => by evp)
    · exact lookup3aInv_K F _ hc _ _ _ _ _ i (6 - u2) k a (pr_one_lt hi) (fun f => by evp)
        (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)
    · exact f3b1_lo TR i _ k a hk
  · apply holds_eq _ _ _ _ _ (f3b1 TR i ((6 - u2) * 14 + 7 + k) a)
      ((TR.pr i - v3a TR i (6 - u2) k a) % TR.pr i)
    · exact read3b1 F _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (fun f => by evp)
        (fun f => by evp) (fun f => by evp) (fun f => by evp)
    · exact val_modsub _ _ _ _ (TR.pr i) (v3a TR i (6 - u2) k a)
        (pAt_K F _ hc _ i (fun f => by evp))
        (lookup3a_K F _ hc _ _ _ _ _ i (6 - u2) k a (pr_one_lt hi) (fun f => by evp)
          (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp))
        (pr_pos hi) (v3a_lt TR (pr_pos hi) _ _ _).le
    · exact f3b1_hi TR i _ k a hk

theorem cRd_holds (F i u2 k2 r : Nat) (hi : i < 50064) (hu2 : u2 < 5) (hr : r < 14)
    (eB : SExpr)
    (hB : ∀ a f : Nat, SExpr.evalF gDefs f
      ((((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "addr" (a : ℂ)) eB = ((i * 65536 + 35648 + 2 * ((6 - u2) * 14 + r) * 64 : Nat) : ℂ)) :
    SProp'.holds gDefs (F + 101014)
      (((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) (cRd eB) := by
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ :=
    (((point_good.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)).wv "addr" (a : ℂ)
  have hB64 : ∀ f, SExpr.evalF gDefs f
      ((((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "addr" (a : ℂ)) (.add eB eP16)
      = ((i * 65536 + 35648 + (2 * ((6 - u2) * 14 + r) + 1) * 64 : Nat) : ℂ) := by
    intro f; rw [evalF_add_any, hB]; evp
  refine holds_and ?_ ?_
  · exact holds_lt _ _ _ _ _ _ _
      (read3b1 F _ hc i ((6 - u2) * 14 + r) a hi (by omega) (by omega) ha _ _ _ _
        (fun f => by evp) (fun f => by evp) hB64 (fun f => by evp))
      (pAt_K F _ hc _ i (fun f => by evp)) (f3b1_lt TR (pr_pos hi) _ a)
  · exact holds_eq _ _ _ _ _ _ _
      (read3b0 F _ hc i _ a hi.le (by omega) (by omega) ha _ _ _ _ (fun f => by evp)
        (fun f => by evp) (hB a) (fun f => by evp))
      (val_compl _ _ _ _ _ 22 (TR.pr i) (f3b1 TR i ((6 - u2) * 14 + r) a) (by evp)
        (pAt_K F _ hc _ i (fun f => by evp))
        (read3b1 F _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (fun f => by evp)
          (fun f => by evp) hB64 (fun f => by evp))
        (pr_le22 hi) (f3b1_lt TR (pr_pos hi) _ a).le) rfl

theorem cTb_holds (F i u2 k2 r : Nat) (hu2 : u2 < 5) (hr : r < 14) (eB : SExpr)
    (hB : ∀ cube b mL mH f : Nat, SExpr.evalF gDefs f
      (((((((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "cube" (cube : ℂ)).withVar "b" (b : ℂ)).withVar "mL" (mL : ℂ)).withVar "mH" (mH : ℂ))
        eB = ((i * 65536 + 35648 + 2 * ((6 - u2) * 14 + r) * 64 : Nat) : ℂ)) :
    SProp'.holds gDefs (F + 101014)
      (((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) (cTb eB) := by
  refine holds_allLt _ _ _ _ _ _ 2 (by evp) (fun cube hcube => ?_)
  refine holds_allLt _ _ _ _ _ _ 22 (by evp) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mH hmH => ?_)
  have hc : GoodAt tanfR tbarR TR _ := ((((((point_good.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)).wv
    "cube" (cube : ℂ)).wv "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 65536 + 35648 + 2 * ((6 - u2) * 14 + r) * 64 + cube * 64)
    b mL mH 8 (hOfR_lo _ (by omega)) hmL (by omega) hmH
    (fun f => by simp only [evalF_add_any, evalF_mul_any, hB]; evp)
    (fun f => by simp only [evalF_add_any, evalF_mul_any, hB]; evp)
    (fun f => by evp) (fun f => by evp)

theorem cL3bK2_holds (F i u2 : Nat) (hi : i < 50064) (hu2 : u2 < 5) :
    SProp'.holds gDefs (F + 101014) ((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ))
      cL3bK2 := by
  refine holds_allLt _ _ _ _ _ _ 7 (by evp) (fun k2 hk2 => ?_)
  have hle : SProp'.holds gDefs (F + 101014)
      (((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) cPle :=
    holds_le _ _ _ _ _ _ _
      (pAt_K F _ (((point_good.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)) _ i
        (fun f => by evp)) (by evp) (pr_bounds i hi).2.2
  exact holds_and hle (holds_and
    (cRd_holds F i u2 k2 (6 - k2) hi hu2 (by omega) eB1 (fun a f => by evp))
    (holds_and (cTb_holds F i u2 k2 (6 - k2) hu2 (by omega) eB1 (fun _ _ _ _ f => by evp))
      (holds_and hle (holds_and
        (cRd_holds F i u2 k2 (13 - k2) hi hu2 (by omega) eB2 (fun a f => by evp))
        (cTb_holds F i u2 k2 (13 - k2) hu2 (by omega) eB2 (fun _ _ _ _ f => by evp))))))

/-- **LEAF 57 HOLDS AT THE POINT**: every per-prime table law of the parsed top
`requires` (loop-1, loop-3 forward/negated/coherent-pair, loop-4 blocks, and the transposed phase
tables), for all `50064` primes, at every fuel above `101014`. -/
theorem leaf57_holds (F : Nat) :
    SProp'.holds gAdmDefs (F + 101014) pctx (leaf 57) := by
  rw [leaf57_eq, gAdmDefs_is_gDefs]
  refine holds_allLt _ _ _ _ _ _ 50064 (by evp) (fun i hi => ?_)
  exact holds_and (cL1_holds F i hi.le) (holds_and (cL3c_holds F i hi) (holds_and (cL3a_holds F i hi)
    (holds_and (holds_and (cL4a_holds F i hi.le) (holds_and (cL4t_holds F i)
      (cL4b_holds F i hi.le)))
      (holds_and (cT3c_holds F i) (holds_allLt _ _ _ _ _ _ 5 (by evp)
        (fun u2 hu2 => holds_and (cL3bK_holds F i u2 hi hu2) (cL3bK2_holds F i u2 hi hu2)))))))

/-- **LEAF 58 HOLDS AT THE POINT**: the top table (`i := P = 50064`) reads back
`lookup1(P, mx, D, w1, P, j, addr)`. -/
theorem leaf58_holds (F : Nat) :
    SProp'.holds gAdmDefs (F + 101014) pctx (leaf 58) := by
  rw [leaf58_eq, gAdmDefs_is_gDefs]
  exact cL58_holds F

#verify_clean leaf57_holds
#verify_clean leaf58_holds

end FormalRV.Audit.Gidney2025Fixed.PointTables
