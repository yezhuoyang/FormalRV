/-
  FormalRV.Audit.Gidney2025.PaperPointTables, the table laws — the two table-law conjuncts
  (leaves 57 and 58) of the parsed top `requires` at the RSA-2048 paper point `pctx` of
  `PaperPointTables`.

  §1  the evaluator `evp` and the value lemmas at fuel `F + 44000`.
  §2  one lemma per clause of leaf 57, symbolic in every bound variable; the two leaves.

  The clause shapes (`cL1`, …, `cL58`, `leaf57_eq`, `leaf58_eq`) are the parsed syntax, shared with
  `WitnessTablesAt`.  Every per-prime fact (`2 ≤ p`, `p ≤ 2^21`) is the certificate theorem
  `RSA2048Residue.primes_bounds` at the bound index `i < 21696`; nothing is enumerated.  No `sorry`,
  no `axiom`, no `native_decide`; `decide` only discharges string-literal name disequalities inside
  `evp`.
-/
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.PaperPointTables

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
open FormalRV.Shor.Witness.RSA2048Residue (primes gens dwT primes_bounds)

/-! ## §1  The evaluator and the value lemmas at fuel `F + 44000` -/

/-- ★ evaluate a fuel-free arithmetic `SExpr` in a paper-point context to a natural number: every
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

/-- the paper-point contexts carry the paper-point tables -/
structure Good (c : Ctx) : Prop where
  tanf : ∀ j, c.lookupArr "Tanf" j = ((tanfR j : Nat) : ℂ)
  tbar : ∀ j, c.lookupArr "Tbar" j = ((tbarR j : Nat) : ℂ)
  tab : TR.At c

theorem good0 : Good pctx := ⟨pa_Tanf, pa_Tbar, tables_at⟩

theorem Good.wv {c : Ctx} (h : Good c) (s : String) (x : ℂ) : Good (c.withVar s x) :=
  ⟨h.tanf, h.tbar, h.tab⟩

theorem fuelL1 : anfFuel 6 32 (2 ^ 6) + 2 ≤ 44000 := by unfold anfFuel; norm_num
theorem fuelL3 : anfFuel 6 22 (2 ^ 6) + 2 ≤ 44000 := by unfold anfFuel; norm_num
theorem fuelL4 : anfFuel 5 34 (2 ^ 5) + 2 ≤ 44000 := by unfold anfFuel; norm_num

/-- ★ a `lookupVal` over a block holding `anfTab a W g` reads back `g addr % 2^W`. -/
theorem lv_read (F : Nat) (c : Ctx) (harr : ∀ j, c.lookupArr "Tanf" j = ((tanfR j : Nat) : ℂ))
    (a W tOff addr : Nat) (g : Nat → Nat) (hF : anfFuel a W (2 ^ a) + 2 ≤ 44000)
    (htab : ∀ s, s < 2 ^ a → tanfR (tOff + s) = anfTab a W g s) (haddr : addr < 2 ^ a)
    (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = (a : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = (W : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = (tOff : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (addr : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookupVal" [Ae, We, Te, ADe])
      = ((g addr % 2 ^ W : Nat) : ℂ) := by
  obtain ⟨G, hG⟩ : ∃ G, F + 44000 = G + anfFuel a W (2 ^ a) + 2 :=
    ⟨F + 44000 - (anfFuel a W (2 ^ a) + 2), by omega⟩
  rw [hG, lookupVal_value_at tanfR a W tOff addr G c harr Ae We Te ADe hA hW hT hAD,
    anfFoldN_anfTab tanfR a W tOff g htab addr haddr]

theorem pAt_K (F : Nat) (c : Ctx) (hc : Good c) (iE : SExpr) (i : Nat)
    (hi : ∀ f, SExpr.evalF gDefs f c iE = (i : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "pAt" [iE]) = ((TR.pr i : Nat) : ℂ) := by
  have h := pAt_app_value (F + 43998) c iE i (hi _) TR.pr hc.tab.1
  rwa [show F + 43998 + 2 = F + 44000 by omega] at h

theorem lookup1_K (F : Nat) (c : Ctx) (hc : Good c) (P M D W I J A : SExpr)
    (p mx W1 d i j a : Nat) (hW1 : c.lookupVar "W1" = (W1 : ℂ))
    (hP : ∀ f, SExpr.evalF gDefs f c P = (p : ℂ)) (hM : ∀ f, SExpr.evalF gDefs f c M = (mx : ℂ))
    (hD : ∀ f, SExpr.evalF gDefs f c D = (d : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((6 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookup1" [P, M, D, W, I, J, A])
      = ((delta TR p W1 d 6 i j a % 2 ^ d : Nat) : ℂ) := by
  have h := lookup1_app_value (F + 43987) c P M D W I J A p mx d 6 i j a TR hc.tab W1
    hW1 (hP _) (hM _) (hD _) (hW _) (hI _) (hJ _) (hA _)
  rwa [show F + 43987 + 6 + 7 = F + 44000 by omega] at h

theorem lookup3c_K (F : Nat) (c : Ctx) (hc : Good c) (I A : SExpr) (i a : Nat)
    (hp : 1 < TR.pr i)
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookup3cVal" [I, A]) = ((f3c i a : Nat) : ℂ) := by
  have h := lookup3c_app_value (F + 43996) c I A i a (hI _) (hA _) TR hc.tab hp
  rw [show F + 43996 + 4 = F + 44000 by omega] at h
  exact h

theorem lookup3a_K (F : Nat) (c : Ctx) (hc : Good c) (W I J K A : SExpr) (i j k a : Nat)
    (hp : 1 < TR.pr i)
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((3 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hK : ∀ f, SExpr.evalF gDefs f c K = (k : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookup3aVal" [W, I, J, K, A])
      = ((v3a i j k a : Nat) : ℂ) := by
  have h := lookup3a_app_value (F + 43996) c W I J K A 3 i j k a (hW _) (hI _) (hJ _) (hK _)
    (hA _) TR hc.tab hp
  rw [show F + 43996 + 4 = F + 44000 by omega] at h
  exact h

/-- `lookup3aInvVal` over `gDefs` (as `WitnessTablesAt.lookup3aInv_gval`, at the paper tables). -/
theorem lookup3aInv_gval (F : Nat) (c : Ctx) (hc : Good c) (W I J K A : SExpr) (w i j k a : Nat)
    (hp : 1 < TR.pr i)
    (hw : SExpr.evalF gDefs (F + 5) c W = (w : ℂ))
    (hi : SExpr.evalF gDefs (F + 5) c I = (i : ℂ))
    (hj : SExpr.evalF gDefs (F + 5) c J = (j : ℂ))
    (hk : SExpr.evalF gDefs (F + 5) c K = (k : ℂ))
    (ha : SExpr.evalF gDefs (F + 5) c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 6) c (.app "lookup3aInvVal" [W, I, J, K, A]) =
      (((a % 2 ^ w * 2 ^ (k * w)) % TR.pr i *
        (((TR.gr i) ^ (TR.pr i - 2) % TR.pr i) ^ ((a / 2 ^ w) * 2 ^ (j * w)) % TR.pr i)) %
          TR.pr i : Nat) := by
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
  have vp (f : Nat) : SExpr.evalF gDefs (f + 2) cc (.app "pAt" [.var "i"]) =
      ((TR.pr i : Nat) : ℂ) := pAt_app_value f cc (.var "i") i (vi _) TR.pr hc.tab.1
  have vg (f : Nat) : SExpr.evalF gDefs (f + 2) cc (.app "gpAt" [.var "i"]) =
      ((TR.gr i : Nat) : ℂ) := gpAt_app_value f cc (.var "i") i (vi _) TR.gr hc.tab.2.1
  have vtw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.var "wW") 2 w
    (valN_lit _ _ _ _) (vw f)
  have vkw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.mul (.var "k") (.var "wW"))
    2 (k * w) (valN_lit _ _ _ _) (valN_mul _ _ _ _ _ _ _ (vk f) (vw f))
  have vjw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.mul (.var "j") (.var "wW"))
    2 (j * w) (valN_lit _ _ _ _) (valN_mul _ _ _ _ _ _ _ (vj f) (vw f))
  have vinv := modInv_app_value (F + 2) cc _ _ (TR.gr i) (TR.pr i) (vg (F + 1)) (vp (F + 1)) hp
  have vsh : SExpr.evalF gDefs (F + 4) cc (.shr (.var "addr") (.var "wW")) =
      ((a / 2 ^ w : Nat) : ℂ) :=
    valN_shr gDefs (F + 4) cc _ _ _ _ (va _) (vw _)
  have vpow := powMod_app_value (F + 4) cc _ _ _ ((TR.gr i) ^ (TR.pr i - 2) % TR.pr i)
    ((a / 2 ^ w) * 2 ^ (j * w)) (TR.pr i) vinv
    (valN_mul _ _ _ _ _ _ _ vsh (vjw _)) (vp (F + 2)) hp
  exact valN_mod _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _
    (valN_mul _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (va _) (vtw _) (Nat.two_pow_pos _))
      (vkw _)) (vp (F + 3)) (by omega)) vpow) (vp (F + 3)) (by omega)

theorem lookup3aInv_K (F : Nat) (c : Ctx) (hc : Good c) (W I J K A : SExpr) (i j k a : Nat)
    (hp : 1 < TR.pr i)
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((3 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hK : ∀ f, SExpr.evalF gDefs f c K = (k : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookup3aInvVal" [W, I, J, K, A])
      = ((v3inv i j k a : Nat) : ℂ) := by
  have h := lookup3aInv_gval (F + 43994) c hc W I J K A 3 i j k a hp (hW _) (hI _) (hJ _)
    (hK _) (hA _)
  rw [show F + 43994 + 6 = F + 44000 by omega] at h
  exact h

theorem lookup4_K (F : Nat) (c : Ctx) (hc : Good c) (W I J A : SExpr) (i j a : Nat)
    (hP : c.lookupVar "P" = ((21696 : Nat) : ℂ))
    (hN : c.lookupVar "modN" = ((FormalRV.Shor.Witness.RSA2048.N : Nat) : ℂ))
    (ht : c.lookupVar "shT" = ((2015 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((5 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookup4Val" [W, I, J, A])
      = ((wc4 i j a : Nat) : ℂ) := by
  have h := lookup4_app_value (F + 43990) c W I J A 5 i j a TR hc.tab 21696
    FormalRV.Shor.Witness.RSA2048.N 2015 hP hN ht (hW _) (hI _) (hJ _) (hA _)
  rwa [show F + 43990 + 5 + 5 = F + 44000 by omega] at h

/-- ★ the transposed-table bit law at a block `base` whose split multiplier is `m = 2^h`. -/
theorem bit_law (F : Nat) (c : Ctx) (hc : Good c) (TbE TaE bE mHE : SExpr)
    (base b mL mH m : Nat) (hm : 2 ^ hOfR base = m) (hmL : mL < m)
    (hr : b * m + mL < 4096) (hmH : mH < 8)
    (hTb : ∀ f, SExpr.evalF gDefs f c TbE = ((base * 4096 + b * m + mL : Nat) : ℂ))
    (hTa : ∀ f, SExpr.evalF gDefs f c TaE = ((base + mL + m * mH : Nat) : ℂ))
    (hb : ∀ f, SExpr.evalF gDefs f c bE = (b : ℂ))
    (hmHE : ∀ f, SExpr.evalF gDefs f c mHE = (mH : ℂ)) :
    SProp'.holds gDefs (F + 44000) c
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
  · rw [show F + 44000 = F + 43999 + 1 by omega]
    exact bit_value_gen gDefs SubmaskPP.g_bit_lookup_at (F + 43999) c _ _ _ _ (h1 _) (hmHE _)
  · rw [show F + 44000 = F + 43999 + 1 by omega]
    exact bit_value_gen gDefs SubmaskPP.g_bit_lookup_at (F + 43999) c _ _ _ _ (h2 _) (hb _)
  · exact hlaw

/-! ## §2  The clauses, one lemma each, and the two leaves -/

theorem cL1_holds (F i : Nat) : SProp'.holds gDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) cL1 := by
  refine holds_allLt _ _ _ _ _ _ 214 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : Good _ := ((good0.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f1 i j a % 2 ^ 32)
    (delta TR 21696 214 32 6 i j a % 2 ^ 32)
  · exact lv_read F _ hc.tanf 6 32 (i * 32768 + j * 64) a (f1 i j) fuelL1 (tab_L1 i j hj)
      (by simpa using ha) _ _ _ _ (fun f => by evp) (fun f => by evp) (fun f => by evp)
      (fun f => by evp)
  · exact lookup1_K F _ hc _ _ _ _ _ _ _ 21696 1152 214 32 i j a rfl (fun f => by evp)
      (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)
      (fun f => by evp)
  · rfl

theorem cL58_holds (F : Nat) : SProp'.holds gDefs (F + 44000) pctx cL58 := by
  refine holds_allLt _ _ _ _ _ _ 214 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : Good _ := (good0.wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f1 21696 j a % 2 ^ 32)
    (delta TR 21696 214 32 6 21696 j a % 2 ^ 32)
  · exact lv_read F _ hc.tanf 6 32 (21696 * 32768 + j * 64) a (f1 21696 j) fuelL1
      (tab_L1 21696 j hj) (by simpa using ha) _ _ _ _ (fun f => by evp) (fun f => by evp)
      (fun f => by evp) (fun f => by evp)
  · exact lookup1_K F _ hc _ _ _ _ _ _ _ 21696 1152 214 32 21696 j a rfl (fun f => by evp)
      (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)
      (fun f => by evp)
  · rfl

theorem cL3c_holds (F i : Nat) (hi : i < 21696) :
    SProp'.holds gDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) cL3c := by
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : Good _ := (good0.wv "i" (i : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f3c i a % 2 ^ 22) (f3c i a)
  · exact lv_read F _ hc.tanf 6 22 (i * 32768 + 13696) a (f3c i) fuelL3 (tab_L3c i)
      (by simpa using ha) _ _ _ _ (fun f => by evp) (fun f => by evp) (fun f => by evp)
      (fun f => by evp)
  · exact lookup3c_K F _ hc _ _ i a (pr_one_lt hi) (fun f => by evp) (fun f => by evp)
  · exact Nat.mod_eq_of_lt (lt22 hi (Nat.mod_lt _ (pr_pos hi)))

theorem cL3a_holds (F i : Nat) (hi : i < 21696) :
    SProp'.holds gDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) cL3a := by
  refine holds_allLt _ _ _ _ _ _ 5 (by evp) (fun u hu => ?_)
  refine holds_allLt _ _ _ _ _ _ 7 (by evp) (fun k hk => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : Good _ :=
    (((good0.wv "i" (i : ℂ)).wv "u" (u : ℂ)).wv "k" (k : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f3a i ((u + 2) * 7 + k) a % 2 ^ 22)
    ((2 ^ 22 - (TR.pr i - v3a i (u + 2) k a) % TR.pr i) % 2 ^ 22)
  · exact lv_read F _ hc.tanf 6 22 (i * 32768 + 13760 + ((u + 2) * 7 + k) * 64) a
      (f3a i ((u + 2) * 7 + k)) fuelL3 (tab_L3a i _ (by omega) (by omega)) (by simpa using ha)
      _ _ _ _ (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)
  · exact val_negmod _ _ _ _ _ 22 (TR.pr i) (v3a i (u + 2) k a) (by evp)
      (pAt_K F _ hc _ i (fun f => by evp))
      (lookup3a_K F _ hc _ _ _ _ _ i (u + 2) k a (pr_one_lt hi) (fun f => by evp)
        (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp))
      (pr_pos hi) (pr_le22 hi) (v3a_lt hi _ _ _).le
  · unfold f3a
    rw [show ((u + 2) * 7 + k) / 7 = u + 2 by omega, show ((u + 2) * 7 + k) % 7 = k by omega,
      Nat.mod_mod]

theorem cL4a_holds (F i : Nat) :
    SProp'.holds gDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) cL4a := by
  refine holds_allLt _ _ _ _ _ _ 5 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 32 (by evp) (fun a ha => ?_)
  have hc : Good _ := ((good0.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  have hw : wc4 i j a ≤ 4753864464 := wc4_le i j a
  apply holds_eq _ _ _ _ _ (f4 i (2 * j) a % 2 ^ 34)
    ((2 ^ 34 - (4753864465 - wc4 i j a) % 4753864465) % 2 ^ 34)
  · exact lv_read F _ hc.tanf 5 34 (i * 32768 + 31424 + (2 * j) * 32) a (f4 i (2 * j)) fuelL4
      (tab_L4 i _ (by omega)) (by simpa using ha) _ _ _ _ (fun f => by evp) (fun f => by evp)
      (fun f => by evp) (fun f => by evp)
  · exact val_negmod _ _ _ _ _ 34 4753864465 (wc4 i j a) (by evp) (by evp)
      (lookup4_K F _ hc _ _ _ _ i j a rfl rfl rfl (fun f => by evp) (fun f => by evp)
        (fun f => by evp) (fun f => by evp))
      (by norm_num) (by norm_num) (by omega)
  · unfold f4
    rw [if_pos (show 2 * j % 2 = 0 by omega), show 2 * j / 2 = j by omega, Nat.mod_mod]

theorem cL4b_holds (F i : Nat) :
    SProp'.holds gDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) cL4b := by
  refine holds_allLt _ _ _ _ _ _ 5 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 32 (by evp) (fun a ha => ?_)
  have hc : Good _ := ((good0.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  have hw : wc4 i j a ≤ 4753864464 := wc4_le i j a
  apply holds_eq _ _ _ _ _ (f4 i (2 * j + 1) a % 2 ^ 34)
    (2 ^ 34 - (4753864465 - (4753864465 - wc4 i j a) % 4753864465))
  · exact lv_read F _ hc.tanf 5 34 (i * 32768 + 31424 + (2 * j + 1) * 32) a (f4 i (2 * j + 1))
      fuelL4 (tab_L4 i _ (by omega)) (by simpa using ha) _ _ _ _ (fun f => by evp)
      (fun f => by evp) (fun f => by evp) (fun f => by evp)
  · exact val_subsubmod _ _ _ _ _ 34 4753864465 (wc4 i j a) (by evp) (by evp)
      (lookup4_K F _ hc _ _ _ _ i j a rfl rfl rfl (fun f => by evp) (fun f => by evp)
        (fun f => by evp) (fun f => by evp))
      (by norm_num) (by norm_num) (by omega)
  · unfold f4
    rw [if_neg (show ¬ ((2 * j + 1) % 2 = 0) by omega), show (2 * j + 1) / 2 = j by omega]
    have hm : (4753864465 - wc4 i j a) % 4753864465 < 4753864465 :=
      Nat.mod_lt _ (by norm_num)
    apply Nat.mod_eq_of_lt
    rw [show (2 : Nat) ^ 34 = 17179869184 by norm_num]
    omega

theorem cL4t_holds (F i : Nat) :
    SProp'.holds gDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) cL4t := by
  refine holds_allLt _ _ _ _ _ _ 5 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 2 (by evp) (fun cube hcube => ?_)
  refine holds_allLt _ _ _ _ _ _ 34 (by evp) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 4 (by evp) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mH hmH => ?_)
  have hc : Good _ := (((((good0.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "cube" (cube : ℂ)).wv
    "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 32768 + 31424 + j * 64 + cube * 32) b mL mH 4
    (hOfR_hi _ (by omega)) hmL (by omega) hmH (fun f => by evp) (fun f => by evp)
    (fun f => by evp) (fun f => by evp)

theorem cT3c_holds (F i : Nat) :
    SProp'.holds gDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) cT3c := by
  refine holds_allLt _ _ _ _ _ _ 22 (by evp) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mH hmH => ?_)
  have hc : Good _ :=
    (((good0.wv "i" (i : ℂ)).wv "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 32768 + 13696) b mL mH 8 (hOfR_lo _ (by omega)) hmL
    (by omega) hmH (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)

/-- the coherent pair's cube-1 block at `idx` reads back `f3b1`. -/
theorem read3b1 (F : Nat) (c : Ctx) (hc : Good c) (i idx a : Nat) (hi : i < 21696)
    (h1 : 28 ≤ idx) (h2 : idx < 98) (ha : a < 64) (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = ((6 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = ((22 : Nat) : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = ((i * 32768 + 16960 + (2 * idx + 1) * 64 : Nat) : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (a : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookupVal" [Ae, We, Te, ADe])
      = ((f3b1 i idx a : Nat) : ℂ) := by
  have h := lv_read F c hc.tanf 6 22 _ a (f3b i (2 * idx + 1)) fuelL3
    (tab_L3b i _ (by omega) (by omega)) (by simpa using ha) Ae We Te ADe hA hW hT hAD
  rwa [f3b_c1, Nat.mod_eq_of_lt (lt22 hi (f3b1_lt hi idx a))] at h

/-- the coherent pair's cube-0 block at `idx` reads back the complement of `f3b1`. -/
theorem read3b0 (F : Nat) (c : Ctx) (hc : Good c) (i idx a : Nat) (h1 : 28 ≤ idx)
    (h2 : idx < 98) (ha : a < 64) (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = ((6 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = ((22 : Nat) : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = ((i * 32768 + 16960 + 2 * idx * 64 : Nat) : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (a : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookupVal" [Ae, We, Te, ADe])
      = (((2 ^ 22 - (TR.pr i - f3b1 i idx a)) % 2 ^ 22 : Nat) : ℂ) := by
  have h := lv_read F c hc.tanf 6 22 _ a (f3b i (2 * idx)) fuelL3
    (tab_L3b i _ (by omega) (by omega)) (by simpa using ha) Ae We Te ADe hA hW hT hAD
  rwa [f3b_c0, Nat.mod_mod] at h

theorem cL3bK_holds (F i u2 : Nat) (hi : i < 21696) (hu2 : u2 < 5) :
    SProp'.holds gDefs (F + 44000) ((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)) cL3bK := by
  refine holds_allLt _ _ _ _ _ _ 7 (by evp) (fun k hk => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : Good _ :=
    (((good0.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k" (k : ℂ)).wv "addr" (a : ℂ)
  refine holds_and ?_ ?_
  · apply holds_eq _ _ _ _ _ (f3b1 i ((6 - u2) * 14 + k) a) (v3inv i (6 - u2) k a)
    · exact read3b1 F _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (fun f => by evp)
        (fun f => by evp) (fun f => by evp) (fun f => by evp)
    · exact lookup3aInv_K F _ hc _ _ _ _ _ i (6 - u2) k a (pr_one_lt hi) (fun f => by evp)
        (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)
    · exact f3b1_lo i _ k a hk
  · apply holds_eq _ _ _ _ _ (f3b1 i ((6 - u2) * 14 + 7 + k) a)
      ((TR.pr i - v3a i (6 - u2) k a) % TR.pr i)
    · exact read3b1 F _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (fun f => by evp)
        (fun f => by evp) (fun f => by evp) (fun f => by evp)
    · exact val_modsub _ _ _ _ (TR.pr i) (v3a i (6 - u2) k a)
        (pAt_K F _ hc _ i (fun f => by evp))
        (lookup3a_K F _ hc _ _ _ _ _ i (6 - u2) k a (pr_one_lt hi) (fun f => by evp)
          (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp))
        (pr_pos hi) (v3a_lt hi _ _ _).le
    · exact f3b1_hi i _ k a hk

theorem cRd_holds (F i u2 k2 r : Nat) (hi : i < 21696) (hu2 : u2 < 5) (hr : r < 14)
    (eB : SExpr)
    (hB : ∀ a f : Nat, SExpr.evalF gDefs f
      ((((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "addr" (a : ℂ)) eB = ((i * 32768 + 16960 + 2 * ((6 - u2) * 14 + r) * 64 : Nat) : ℂ)) :
    SProp'.holds gDefs (F + 44000)
      (((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) (cRd eB) := by
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : Good _ :=
    (((good0.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)).wv "addr" (a : ℂ)
  have hB64 : ∀ f, SExpr.evalF gDefs f
      ((((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "addr" (a : ℂ)) (.add eB eP16)
      = ((i * 32768 + 16960 + (2 * ((6 - u2) * 14 + r) + 1) * 64 : Nat) : ℂ) := by
    intro f; rw [evalF_add_any, hB]; evp
  refine holds_and ?_ ?_
  · exact holds_lt _ _ _ _ _ _ _
      (read3b1 F _ hc i ((6 - u2) * 14 + r) a hi (by omega) (by omega) ha _ _ _ _
        (fun f => by evp) (fun f => by evp) hB64 (fun f => by evp))
      (pAt_K F _ hc _ i (fun f => by evp)) (f3b1_lt hi _ a)
  · exact holds_eq _ _ _ _ _ _ _
      (read3b0 F _ hc i _ a (by omega) (by omega) ha _ _ _ _ (fun f => by evp)
        (fun f => by evp) (hB a) (fun f => by evp))
      (val_compl _ _ _ _ _ 22 (TR.pr i) (f3b1 i ((6 - u2) * 14 + r) a) (by evp)
        (pAt_K F _ hc _ i (fun f => by evp))
        (read3b1 F _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (fun f => by evp)
          (fun f => by evp) hB64 (fun f => by evp))
        (pr_le22 hi) (f3b1_lt hi _ a).le) rfl

theorem cTb_holds (F i u2 k2 r : Nat) (hu2 : u2 < 5) (hr : r < 14) (eB : SExpr)
    (hB : ∀ cube b mL mH f : Nat, SExpr.evalF gDefs f
      (((((((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "cube" (cube : ℂ)).withVar "b" (b : ℂ)).withVar "mL" (mL : ℂ)).withVar "mH" (mH : ℂ))
        eB = ((i * 32768 + 16960 + 2 * ((6 - u2) * 14 + r) * 64 : Nat) : ℂ)) :
    SProp'.holds gDefs (F + 44000)
      (((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) (cTb eB) := by
  refine holds_allLt _ _ _ _ _ _ 2 (by evp) (fun cube hcube => ?_)
  refine holds_allLt _ _ _ _ _ _ 22 (by evp) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mH hmH => ?_)
  have hc : Good _ := ((((((good0.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)).wv
    "cube" (cube : ℂ)).wv "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 32768 + 16960 + 2 * ((6 - u2) * 14 + r) * 64 + cube * 64)
    b mL mH 8 (hOfR_lo _ (by omega)) hmL (by omega) hmH
    (fun f => by simp only [evalF_add_any, evalF_mul_any, hB]; evp)
    (fun f => by simp only [evalF_add_any, evalF_mul_any, hB]; evp)
    (fun f => by evp) (fun f => by evp)

theorem cL3bK2_holds (F i u2 : Nat) (hi : i < 21696) (hu2 : u2 < 5) :
    SProp'.holds gDefs (F + 44000) ((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ))
      cL3bK2 := by
  refine holds_allLt _ _ _ _ _ _ 7 (by evp) (fun k2 hk2 => ?_)
  have hle : SProp'.holds gDefs (F + 44000)
      (((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) cPle :=
    holds_le _ _ _ _ _ _ _
      (pAt_K F _ (((good0.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)) _ i
        (fun f => by evp)) (by evp) (pr_bounds i hi).2.2
  exact holds_and hle (holds_and
    (cRd_holds F i u2 k2 (6 - k2) hi hu2 (by omega) eB1 (fun a f => by evp))
    (holds_and (cTb_holds F i u2 k2 (6 - k2) hu2 (by omega) eB1 (fun _ _ _ _ f => by evp))
      (holds_and hle (holds_and
        (cRd_holds F i u2 k2 (13 - k2) hi hu2 (by omega) eB2 (fun a f => by evp))
        (cTb_holds F i u2 k2 (13 - k2) hu2 (by omega) eB2 (fun _ _ _ _ f => by evp))))))

/-- ★★★ **LEAF 57 HOLDS AT THE PAPER POINT**: every per-prime table law of the parsed top
`requires` (loop-1, loop-3 forward/negated/coherent-pair, loop-4 blocks, and the transposed phase
tables), for all `21696` primes, at every fuel above `44000`. -/
theorem leaf57_holds (F : Nat) :
    SProp'.holds gAdmDefs (F + 44000) pctx (leaf 57) := by
  rw [leaf57_eq, gAdmDefs_is_gDefs]
  refine holds_allLt _ _ _ _ _ _ 21696 (by evp) (fun i hi => ?_)
  exact holds_and (cL1_holds F i) (holds_and (cL3c_holds F i hi) (holds_and (cL3a_holds F i hi)
    (holds_and (holds_and (cL4a_holds F i) (holds_and (cL4t_holds F i) (cL4b_holds F i)))
      (holds_and (cT3c_holds F i) (holds_allLt _ _ _ _ _ _ 5 (by evp)
        (fun u2 hu2 => holds_and (cL3bK_holds F i u2 hi hu2) (cL3bK2_holds F i u2 hi hu2)))))))

/-- ★★★ **LEAF 58 HOLDS AT THE PAPER POINT**: the top table (`i := P = 21696`) reads back
`lookup1(P, mx, D, w1, P, j, addr)`. -/
theorem leaf58_holds (F : Nat) :
    SProp'.holds gAdmDefs (F + 44000) pctx (leaf 58) := by
  rw [leaf58_eq, gAdmDefs_is_gDefs]
  exact cL58_holds F

#verify_clean leaf57_holds
#verify_clean leaf58_holds

end FormalRV.Audit.Gidney2025.PaperPointTables
