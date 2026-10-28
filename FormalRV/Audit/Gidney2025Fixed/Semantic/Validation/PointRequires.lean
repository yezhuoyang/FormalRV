import FormalRV.Audit.Gidney2025Fixed.Semantic.Validation.PointTableLaws
import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.ResourceWitnessConjuncts
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTables
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeLoopCompatibility
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogAfter
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogBounds
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareResidueReconstruction
import FormalRV.Shor.EkeraHastad.SourceEvent
import FormalRV.Shor.Witness.RSA2048ResidueL16.Logs
import FormalRV.Shor.Witness.RSA2048ResidueL16.Distinct

/-!
# The parsed top `requires` holds at the Gidney2025Fixed `s = 1` point

This module proves `point_satisfies_parsed_requires`: at the Ekerå–Håstad `s = 1` RSA-2048 point of the
generalized `Gidney2025.prog` (`Gidney2025Fixed`) the parsed top `requires` of `spec gidney2025` (65
conjuncts) holds: `N = RSA2048.N`, `baseG = g = 5`, `baseH = 5^(-ehD) mod N`, `ehLogD = ehD`,
`m = 3033 = mx + my` with `mx = 2028`, `my = 1005` (`mx - my = 1023`), the residue system of `P = 50064`
primes below `2^21` (`FormalRV.Shor.Witness.RSA2048ResidueL16`), `D = 33`, `f = 35`,
`trunc = N // 2^2013 = 19015457861` and `maskBits = 30`
(`Gidney2025Fixed/Resource/Inputs/Gidney2025Fixed.inputs`). `point_tables` shows that the point's context
carries the certified instance tables.

The proof is the paper point's (`Gidney2025/Semantic/Validation/PaperPointRequires`) at this point's values:
every clause quantified over `i < P` is discharged by a certificate theorem at the bound index together with
the general lemmas; the two conditions on the residue-system modulus are `prod_bound` (`N^506 ≤ ∏ primes`)
and `deviation_bound` (`2^35 * |∏ primes bmod N| < N`); the last conjunct is the reconstruction law
`point_crtUnits`.

The statement is at every fuel `F + 101028`: `dlogAfter(P+1, y)` unfolds `P + 1 = 50065` times.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

namespace FormalRV.Audit.Gidney2025Fixed.PointRequires

open FormalRV.Audit.Gidney2025

/-- **The point's prime table satisfies the reconstruction law**: its 50064 entries are primes
(`prime_and_order`, the Lucas certificates) and pairwise distinct (`primes_getD_inj`). It
discharges the 65th conjunct of `point_satisfies_parsed_requires` (finding S12). -/
theorem point_crtUnits :
    HoareResidueReconstruction.CrtUnits PointTables.TR 50064 :=
  HoareResidueReconstruction.crtUnits_of_distinct_primes PointTables.TR 50064
    (fun i hi => (FormalRV.Shor.Witness.RSA2048ResidueL16.prime_and_order i hi).1)
    FormalRV.Shor.Witness.RSA2048ResidueL16.primes_getD_inj

end FormalRV.Audit.Gidney2025Fixed.PointRequires

namespace FormalRV.Audit.Gidney2025Fixed.PointRequires

open FormalRV.Audit.Gidney2025

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs pAt_app_value)
open FormalRV.Audit.Gidney2025.WitnessPoint (gAdmTopReq gAdmDefs gAdmDefs_is_gDefs)
open FormalRV.Audit.Gidney2025.WitnessTablesAt (lv_withVar_ne)
open FormalRV.Audit.Gidney2025.ResourceWitnessAdmissible (valNapp2 mtruncDefn)
open FormalRV.Audit.Gidney2025.HoarePrimeArithmetic (gpAt_app_value powMod_app_value)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables EntryCtx entryBound entryLaw
  entryBound_iff entryLaw_iff)
open FormalRV.Audit.Gidney2025.HoareContributionValues (resProdN resProd_app_value
  resProdN_eq_list_prod)
open FormalRV.Audit.Gidney2025.PointContext (pointCtx_tables lookup_Pmod lookup_Pm1)
open FormalRV.Audit.Gidney2025Fixed.PointTables (TR prR grR pctx pr_bounds pr_one_lt
  mtrunc_value leaf57_holds leaf58_holds pv_P pv_m pv_mx pv_my pv_ell pv_f pv_w1 pv_W1 pv_w3
  pv_W3a pv_W3b pv_w4 pv_W4 pv_D pv_cl pv_modN pv_baseG pv_baseH pv_ehLogD pv_shT pv_trunc)
open FormalRV.Shor.Witness (winProd)
open FormalRV.Shor.EkeraHastad.SourceEvent (bmodAbsBody evalF_bmodAbs bmodAbs_nat_eq_abs_cresid)

/-! ## §1 The instance: the witness's constants -/

theorem ehD_lt_s1 : FormalRV.Shor.Witness.RSA2048.ehD < 2 ^ (2028 - 1005) :=
  lt_of_lt_of_le FormalRV.Shor.Witness.RSA2048.size_clauses.1
    (Nat.pow_le_pow_right (by norm_num) (by norm_num [FormalRV.Shor.Witness.RSA2048.ehM]))

theorem N_gt_one_s1 : 1 < FormalRV.Shor.Witness.RSA2048.N :=
  lt_of_lt_of_le (by norm_num) FormalRV.Shor.Witness.RSA2048.size_clauses.2.2.1

/-! ## §2 The certificate facts, in the instance tables `TR` -/

theorem fermat_at (i : Nat) (hi : i < 50064) : TR.gr i ^ (TR.pr i - 1) % TR.pr i = 1 := by
  show grR i ^ (prR i - 1) % prR i = 1
  exact FormalRV.Shor.Witness.RSA2048ResidueL16.gens_fermat i hi

/-- the window table law (`RSA2048Residue.dwT_law`) at `DLW[(i*W1 + j)*2^w1 + a]`: the entry is
below `p_i - 1` and is a logarithm of the window product to the base `g_i` modulo `p_i` -/
theorem dw_law (i j a : Nat) (hi : i < 50064) (hj : j < 506) (ha : a < 64) :
    TR.dw ((i * 506 + j) * 2 ^ 6 + a) < TR.pr i - 1 ∧
      TR.gr i ^ TR.dw ((i * 506 + j) * 2 ^ 6 + a) % TR.pr i =
        winProd 5 FormalRV.Shor.Witness.RSA2048Residue.baseH FormalRV.Shor.Witness.RSA2048.N
          6 2028 3033 j a % TR.pr i := by
  rw [show (2 : Nat) ^ 6 = 64 by norm_num]
  exact FormalRV.Shor.Witness.RSA2048ResidueL16.dwT_law i hi j hj a ha

/-- the residue-system modulus `resProd(P)` at the point is the product of the certified primes,
the number `prod_bound` and `deviation_bound` are stated about -/
theorem resProd_point :
    resProdN TR 50064 = FormalRV.Shor.Witness.RSA2048ResidueL16.primes.prod := by
  have h := resProdN_eq_list_prod TR FormalRV.Shor.Witness.RSA2048ResidueL16.primes
    (fun _ _ => rfl)
  rwa [FormalRV.Shor.Witness.RSA2048ResidueL16.primes_length] at h

/-- the context of one window-table entry at the paper point -/
theorem point_entry (i j a : Nat) :
    EntryCtx (((pctx.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).withVar "a" (a : ℂ)) TR i j a
      506 6 2028 3033 5 FormalRV.Shor.Witness.RSA2048Residue.baseH
      FormalRV.Shor.Witness.RSA2048.N where
  tab := (pointCtx_tables : TR.At pctx)
  i := (lv_withVar_ne _ "i" "a" _ (by decide)).trans
    ((lv_withVar_ne _ "i" "j" _ (by decide)).trans (lookupVar_withVar_shadows _ _ _))
  j := (lv_withVar_ne _ "j" "a" _ (by decide)).trans (lookupVar_withVar_shadows _ _ _)
  a := lookupVar_withVar_shadows _ _ _
  W1 := rfl
  w1 := rfl
  mx := rfl
  m := rfl
  baseG := rfl
  baseH := rfl
  modN := rfl

/-- the binders of a window-table clause at the paper point: `i < P`, `j < W1`, `a < 2^w1` -/
theorem point_entry_range (F i j a : Nat)
    (hi : i < toN (SExpr.evalF gAdmDefs (F + 101028) pctx (.var "P")))
    (hj : j < toN (SExpr.evalF gAdmDefs (F + 101028) (pctx.withVar "i" (i : ℂ)) (.var "W1")))
    (ha : a < toN (SExpr.evalF gAdmDefs (F + 101028)
      ((pctx.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)) (.pow (.lit 2) (.var "w1")))) :
    i < 50064 ∧ j < 506 ∧ a < 64 := by
  have hW1 : (pctx.withVar "i" (i : ℂ)).lookupVar "W1" = ((506 : Nat) : ℂ) := rfl
  have hw1 : ((pctx.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).lookupVar "w1" =
      ((6 : Nat) : ℂ) := rfl
  rw [valN_toN (valN_pow _ _ _ _ _ 2 6 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw1))] at ha
  exact ⟨by simpa only [evalF_var_any, pv_P, toN_natCast] using hi,
    by simpa only [evalF_var_any, hW1, toN_natCast] using hj, by simpa using ha⟩

/-! ## §3 `Mtrunc(modN, shT)` at the point -/

theorem mtruncVal (F : Nat) :
    SExpr.evalF gAdmDefs (F + 101028) pctx
      (SExpr.app "Mtrunc" [SExpr.var "modN", SExpr.var "shT"]) = ((19015457861 : Nat) : ℂ) := by
  refine valNapp2 gAdmDefs (F + 101027) _ "Mtrunc" "nMod" "tSh" _ _ _
    FormalRV.Shor.Witness.RSA2048.N 2013 19015457861 mtruncDefn (valN_var _ _ _ _ _ pv_modN)
    (valN_var _ _ _ _ _ pv_shT) ?_
  have h := valN_fdiv gAdmDefs (F + 101027)
    { pctx with vars := [("nMod", ((FormalRV.Shor.Witness.RSA2048.N : Nat) : ℂ)),
      ("tSh", ((2013 : Nat) : ℂ))] ++ pctx.vars } (SExpr.var "nMod")
    (SExpr.pow (SExpr.lit 2) (SExpr.var "tSh")) FormalRV.Shor.Witness.RSA2048.N (2 ^ 2013)
    (valN_var _ _ _ _ _ rfl)
    (valN_pow _ _ _ _ _ 2 2013 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl))
    (Nat.two_pow_pos _)
  rw [h, mtrunc_value]


/-! ## §4 Every conjunct of the parsed `requires` at the paper point -/

/-- **EVERY CONJUNCT OF THE ACTUAL PARSED `requires` OF `spec gidney2025` HOLDS AT THE
`s = 1` RSA-2048 POINT**, with the certified residue-system tables, at every fuel above `101028`. -/
theorem point_satisfies_parsed_requires (F : Nat) :
    SProp'.holds gAdmDefs (F + 101028) pctx gAdmTopReq.requires := by
  refine ⟨
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?primeArrays, ?dlogB, ?dlogZ,
    ?_, ?_, ?_, ?_, ?_, ?ehpos, ?ehlt, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?dwBound, ?dwLaw, ?t57, ?t58, ?mpos, ?tpin, ?lbound, ?delta, ?hrel, ?crt⟩
  case t57 =>
    rw [show F + 101028 = (F + 14) + 101014 by omega]
    exact leaf57_holds (F + 14)
  case t58 =>
    rw [show F + 101028 = (F + 14) + 101014 by omega]
    exact leaf58_holds (F + 14)
  case mpos =>
    exact holds_le gAdmDefs (F + 101028) pctx _ _ 1 19015457861 (evalF_lit_any _ _ _ _)
      (mtruncVal F) (by norm_num)
  case tpin =>
    exact holds_eq gAdmDefs (F + 101028) pctx _ _ 19015457861 19015457861
      (valN_var _ _ _ _ _ pv_trunc) (mtruncVal F) rfl
  case lbound =>
    rw [gAdmDefs_is_gDefs]
    refine holds_le gDefs (F + 101028) pctx _ _ (FormalRV.Shor.Witness.RSA2048.N ^ 506) _
      (valN_pow _ _ _ _ _ _ _ (valN_var _ _ _ _ _ pv_modN) (valN_var _ _ _ _ _ pv_W1))
      (resProd_app_value (F + 101025) _ (.var "P") 50064 TR (pointCtx_tables : TR.At pctx)
        (valN_var _ _ _ _ _ pv_P)) ?_
    rw [resProd_point]
    exact FormalRV.Shor.Witness.RSA2048ResidueL16.prod_bound
  case delta =>
    rw [gAdmDefs_is_gDefs]
    have hd : gDefs.find? (fun p => p.1 == "bmodAbs") =
        some ("bmodAbs", ⟨["u", "nMod"], [], bmodAbsBody "u" "nMod"⟩) := rfl
    have hres := resProd_app_value (F + 101024) pctx (.var "P") 50064 TR (pointCtx_tables : TR.At pctx)
      (valN_var _ _ _ _ _ pv_P)
    rw [resProd_point] at hres
    have hb : SExpr.evalF gDefs (F + 101028) pctx
        (.app "bmodAbs" [.app "resProd" [.var "P"], .var "modN"]) =
        (((if FormalRV.Shor.Witness.RSA2048ResidueL16.primes.prod % FormalRV.Shor.Witness.RSA2048.N <
              (FormalRV.Shor.Witness.RSA2048.N + 1) / 2
            then FormalRV.Shor.Witness.RSA2048ResidueL16.primes.prod % FormalRV.Shor.Witness.RSA2048.N
            else FormalRV.Shor.Witness.RSA2048.N -
              FormalRV.Shor.Witness.RSA2048ResidueL16.primes.prod % FormalRV.Shor.Witness.RSA2048.N :
            Nat)) : ℂ) := by
      rw [evalF_bmodAbs gDefs (F + 101027) pctx "u" "nMod" (by decide) _ _
        FormalRV.Shor.Witness.RSA2048ResidueL16.primes.prod FormalRV.Shor.Witness.RSA2048.N
        (Nat.zero_lt_of_lt N_gt_one_s1) hd hres (valN_var _ _ _ _ _ pv_modN),
        ← bmodAbs_nat_eq_abs_cresid _ _ (Nat.zero_lt_of_lt N_gt_one_s1)]
      exact Int.cast_natCast _
    exact holds_lt gDefs (F + 101028) pctx _ _ _ FormalRV.Shor.Witness.RSA2048.N
      (evalF_mul_nat _ _ _ _ _ _ _
        (valN_pow _ _ _ _ _ 2 35 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ pv_f)) hb)
      (valN_var _ _ _ _ _ pv_modN) FormalRV.Shor.Witness.RSA2048ResidueL16.deviation_bound
  case hrel =>
    rw [gAdmDefs_is_gDefs]
    exact holds_eq gDefs (F + 101028) pctx _ _
      (FormalRV.Shor.Witness.RSA2048.g ^ FormalRV.Shor.Witness.RSA2048.ehD %
        FormalRV.Shor.Witness.RSA2048.N * FormalRV.Shor.Witness.RSA2048Residue.baseH %
          FormalRV.Shor.Witness.RSA2048.N) 1
      (valN_mod _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _
          (powMod_app_value (F + 101027) pctx _ _ _ FormalRV.Shor.Witness.RSA2048.g
            FormalRV.Shor.Witness.RSA2048.ehD FormalRV.Shor.Witness.RSA2048.N
            (valN_var _ _ _ _ _ pv_baseG) (valN_var _ _ _ _ _ pv_ehLogD)
            (valN_var _ _ _ _ _ pv_modN) N_gt_one_s1)
          (valN_var _ _ _ _ _ pv_baseH))
        (valN_var _ _ _ _ _ pv_modN) (Nat.zero_lt_of_lt N_gt_one_s1))
      (evalF_lit_any _ _ _ _) FormalRV.Shor.Witness.RSA2048Residue.baseH_rel
  case crt =>
    rw [gAdmDefs_is_gDefs]
    change SProp'.holds gDefs ((F + 101024) + 4) pctx HoareResidueReconstruction.crtClause
    exact (HoareResidueReconstruction.holds_crtClause_iff (F + 101024) pctx TR (pointCtx_tables : TR.At pctx) 50064 pv_P
      (fun i hi => (pr_bounds i hi).1)).mpr point_crtUnits
  case ehpos =>
    exact holds_lt gAdmDefs (F + 101028) pctx _ _ 0 FormalRV.Shor.Witness.RSA2048.ehD
      (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ pv_ehLogD) (by decide +kernel)
  case ehlt =>
    exact holds_lt gAdmDefs (F + 101028) pctx _ _ FormalRV.Shor.Witness.RSA2048.ehD
      (2 ^ (2028 - 1005)) (valN_var _ _ _ _ _ pv_ehLogD)
      (valN_pow _ _ _ _ _ 2 (2028 - 1005) (evalF_lit_any _ _ _ _)
        (valN_sub _ _ _ _ _ 2028 1005 (valN_var _ _ _ _ _ pv_mx) (valN_var _ _ _ _ _ pv_my)
          (by norm_num)))
      ehD_lt_s1
  case primeArrays =>
    intro i hi
    have hi' : i < 50064 := by
      simpa only [evalF_var_any, pv_P, toN_natCast] using hi
    obtain ⟨h2, hlt, hle⟩ := pr_bounds i hi'
    have hp1 : 1 < TR.pr i := pr_one_lt hi'
    set c := pctx.withVar "i" (i : ℂ) with hc
    have lv (s : String) (hs : s ≠ "i") : c.lookupVar s = pctx.lookupVar s :=
      lv_withVar_ne pctx s "i" _ hs
    have vi (f : Nat) : SExpr.evalF gDefs f c (.var "i") = (i : ℂ) := by
      rw [evalF_var_any]; exact lookupVar_withVar_shadows _ _ _
    have hTc : TR.At c := (pointCtx_tables : TR.At pctx)
    have hpi : SExpr.evalF gDefs (F + 101028) c (.app "pAt" [.var "i"]) = ((TR.pr i : Nat) : ℂ) :=
      pAt_app_value (F + 101026) c (.var "i") i (vi _) TR.pr hTc.1
    have hgi : SExpr.evalF gDefs (F + 101027) c (.app "gpAt" [.var "i"]) =
        ((TR.gr i : Nat) : ℂ) :=
      gpAt_app_value (F + 101025) c (.var "i") i (vi _) TR.gr hTc.2.1
    have hpi' : SExpr.evalF gDefs (F + 101027) c (.app "pAt" [.var "i"]) =
        ((TR.pr i : Nat) : ℂ) :=
      pAt_app_value (F + 101025) c (.var "i") i (vi _) TR.pr hTc.1
    have vD (f : Nat) : SExpr.evalF gDefs f c (.var "D") = ((33 : Nat) : ℂ) :=
      valN_var _ _ _ _ _ ((lv "D" (by decide)).trans pv_D)
    have vcl (f : Nat) : SExpr.evalF gDefs f c (.var "cl") = ((21 : Nat) : ℂ) :=
      valN_var _ _ _ _ _ ((lv "cl" (by decide)).trans pv_cl)
    have vell (f : Nat) : SExpr.evalF gDefs f c (.var "ell") = ((21 : Nat) : ℂ) :=
      valN_var _ _ _ _ _ ((lv "ell" (by decide)).trans pv_ell)
    have vbound : SExpr.evalF gDefs (F + 101028) c
        (.mul (.sub (.app "pAt" [.var "i"]) (.lit 1))
          (.pow (.lit 2) (.sub (.var "D") (.var "cl"))))
        = (((TR.pr i - 1) * 2 ^ (33 - 21) : Nat) : ℂ) :=
      evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ 1 hpi (evalF_lit_any _ _ _ _) (by omega))
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
          (valN_sub _ _ _ _ _ 33 21 (vD _) (vcl _) (by norm_num)))
    have hidx (s : String) :
        SExpr.evalF gDefs (F + 101028) c (.idx s (.var "i")) = c.lookupArr s i := by
      rw [evalF_idx_any, vi, toN_natCast]
    rw [gAdmDefs_is_gDefs]
    refine ⟨?two, ?width, ?cap, ?pmod, ?pm1, ?fermat, ?window, ?compat⟩
    case two =>
      exact holds_le gDefs (F + 101028) c _ _ 2 (TR.pr i) (evalF_lit_any _ _ _ _) hpi h2
    case width =>
      exact holds_lt gDefs (F + 101028) c _ _ (TR.pr i - 1) (2 ^ 21)
        (valN_sub _ _ _ _ _ _ 1 hpi (evalF_lit_any _ _ _ _) (by omega))
        (valN_pow _ _ _ _ _ 2 21 (evalF_lit_any _ _ _ _) (vcl _)) hlt
    case cap =>
      exact holds_le gDefs (F + 101028) c _ _ (TR.pr i) (2 ^ 21) hpi
        (valN_pow _ _ _ _ _ 2 21 (evalF_lit_any _ _ _ _) (vell _)) hle
    case pmod =>
      refine holds_eq gDefs (F + 101028) c _ _ (TR.pr i) (TR.pr i) ?_ hpi rfl
      rw [hidx "Pmod"]; exact lookup_Pmod (params := PointTables.params) (rb := 3457) i
    case pm1 =>
      refine holds_eq gDefs (F + 101028) c _ _ (TR.pr i - 1) (TR.pr i - 1) ?_
        (valN_sub _ _ _ _ _ _ 1 hpi (evalF_lit_any _ _ _ _) (by omega)) rfl
      rw [hidx "Pm1"]; exact lookup_Pm1 (params := PointTables.params) (rb := 3457) i
    case fermat =>
      apply holds_eq gDefs (F + 101028) c _ _ (TR.gr i ^ (TR.pr i - 1) % TR.pr i) 1 ?_
        (evalF_lit_any _ _ _ _) (fermat_at i hi')
      exact powMod_app_value (F + 101027) c _ _ _ (TR.gr i) (TR.pr i - 1) (TR.pr i) hgi
        (valN_sub _ _ _ _ _ _ 1 hpi' (evalF_lit_any _ _ _ _) (by omega)) hpi' hp1
    case window =>
      intro x0 hx0
      rw [vbound, toN_natCast] at hx0
      set c' := c.withVar "x0" (x0 : ℂ) with hc'
      have lv' (s : String) (hs : s ≠ "x0") : c'.lookupVar s = c.lookupVar s :=
        lv_withVar_ne c s "x0" _ hs
      have vi' (f : Nat) : SExpr.evalF gDefs f c' (.var "i") = (i : ℂ) := by
        rw [evalF_var_any, lv' "i" (by decide)]; rw [← evalF_var_any gDefs f]; exact vi f
      have vx (f : Nat) : SExpr.evalF gDefs f c' (.var "x0") = (x0 : ℂ) := by
        rw [evalF_var_any]; exact lookupVar_withVar_shadows _ _ _
      have vD' (f : Nat) : SExpr.evalF gDefs f c' (.var "D") = ((33 : Nat) : ℂ) :=
        valN_var _ _ _ _ _ ((lv' "D" (by decide)).trans ((lv "D" (by decide)).trans pv_D))
      have vcl' (f : Nat) : SExpr.evalF gDefs f c' (.var "cl") = ((21 : Nat) : ℂ) :=
        valN_var _ _ _ _ _ ((lv' "cl" (by decide)).trans ((lv "cl" (by decide)).trans pv_cl))
      have hp' : SExpr.evalF gDefs (2 * (33 - 21) + (F + 100998) + 5) c'
          (.sub (.app "pAt" [.var "i"]) (.lit 1)) = ((TR.pr i - 1 : Nat) : ℂ) := by
        have h := pAt_app_value (F + 101025) c' (.var "i") i (vi' _) TR.pr hTc.1
        rw [show F + 101025 + 2 = 2 * (33 - 21) + (F + 100998) + 5 by omega] at h
        exact valN_sub _ _ _ _ _ _ 1 h (evalF_lit_any _ _ _ _) (by omega)
      have hloop := Loop2LoopValue.gPyLoop2_value (F + 100998) c' (.var "D") (.var "cl")
        (.sub (.app "pAt" [.var "i"]) (.lit 1)) (.var "x0") 33 21 (TR.pr i - 1) x0
        (vD' _) (vcl' _) hp' (vx _) (by norm_num)
      rw [show 2 * (33 - 21) + (F + 100998) + 6 = F + 101028 by omega] at hloop
      apply holds_lt gDefs (F + 101028) c' _ _ _ (2 ^ 21) (valN_mod _ _ _ _ _ _ (2 ^ 21) hloop
        (valN_pow _ _ _ _ _ 2 21 (evalF_lit_any _ _ _ _) (vcl' _)) (by positivity))
      · exact valN_pow _ _ _ _ _ 2 21 (evalF_lit_any _ _ _ _)
          (evalF_mul_nat _ _ _ _ _ 7 3
            (valN_var _ _ _ _ _ ((lv' "W3a" (by decide)).trans
              ((lv "W3a" (by decide)).trans pv_W3a)))
            (valN_var _ _ _ _ _ ((lv' "w3" (by decide)).trans
              ((lv "w3" (by decide)).trans pv_w3))))
      · exact Nat.mod_lt _ (by positivity)
    case compat =>
      intro x0 hx0
      rw [vbound, toN_natCast] at hx0
      set c' := c.withVar "x0" (x0 : ℂ) with hc'
      have lv' (s : String) (hs : s ≠ "x0") (hs' : s ≠ "i") :
          c'.lookupVar s = pctx.lookupVar s :=
        (lv_withVar_ne c s "x0" _ hs).trans (lv s hs')
      have h := HoarePrimeLoopCompatibility.source_compatibility (F + 100967) c' 33 21 3 7 7 i x0
        ((lv' "D" (by decide) (by decide)).trans pv_D)
        ((lv' "cl" (by decide) (by decide)).trans pv_cl)
        ((lv' "w3" (by decide) (by decide)).trans pv_w3)
        ((lv' "W3a" (by decide) (by decide)).trans pv_W3a)
        ((lv' "W3b" (by decide) (by decide)).trans pv_W3b)
        ((lv_withVar_ne c "i" "x0" _ (by decide)).trans (lookupVar_withVar_shadows _ _ _))
        (lookupVar_withVar_shadows _ _ _)
        TR hTc hp1 (fermat_at i hi')
        (by norm_num) (by norm_num) (by norm_num) hlt
        (show TR.pr i ≤ 2 ^ (7 * 3) from hle) hx0
      exact h
  case dlogB =>
    intro i hi y _
    have hi' : i < 50064 := by simpa only [evalF_var_any, pv_P, toN_natCast] using hi
    set c := (pctx.withVar "i" (i : ℂ)).withVar "y" (y : ℂ) with hc
    have lv (s : String) (h1 : s ≠ "i") (h2 : s ≠ "y") : c.lookupVar s = pctx.lookupVar s :=
      (lv_withVar_ne _ s "y" _ h2).trans (lv_withVar_ne pctx s "i" _ h1)
    have vi (f : Nat) : SExpr.evalF gDefs f c (.var "i") = (i : ℂ) := by
      rw [evalF_var_any]
      exact (lv_withVar_ne _ "i" "y" _ (by decide)).trans (lookupVar_withVar_shadows _ _ _)
    have vy (f : Nat) : SExpr.evalF gDefs f c (.var "y") = (y : ℂ) := by
      rw [evalF_var_any]; exact lookupVar_withVar_shadows _ _ _
    rw [gAdmDefs_is_gDefs]
    obtain ⟨G, hG⟩ : ∃ G, F + 101028 = G + 2 * (i + 1) + 506 + 6 + 10 :=
      ⟨F + 101028 - (2 * (i + 1) + 522), by omega⟩
    rw [hG]
    have hTc : TR.At c := (pointCtx_tables : TR.At pctx)
    have hl := HoareDlogAfter.dlogAfter_app_value (i + 1) G c
      (.add (.var "i") (.lit 1)) (.var "y") 50064 2028 33 6 506 y TR hTc
      ((lv "P" (by decide) (by decide)).trans pv_P)
      ((lv "mx" (by decide) (by decide)).trans pv_mx)
      ((lv "D" (by decide) (by decide)).trans pv_D)
      ((lv "w1" (by decide) (by decide)).trans pv_w1)
      ((lv "W1" (by decide) (by decide)).trans pv_W1)
      (evalF_add_nat _ _ _ _ _ i 1 (vi _) (evalF_lit_any _ _ _ _)) (vy _)
    have hbound := HoareDlogBounds.current_sum_lt TR 506 6 y 50064 506 i 33 21
      (by norm_num) (pr_one_lt hi')
      (fun k hk a ha => (dw_law i k a hi' hk (by simpa using ha)).1)
    have hpi : SExpr.evalF gDefs (G + 2 * (i + 1) + 506 + 6 + 10) c
        (.app "pAt" [.var "i"]) = ((TR.pr i : Nat) : ℂ) := by
      rw [show G + 2 * (i + 1) + 506 + 6 + 10 = (G + 2 * i + 522) + 2 by omega]
      exact pAt_app_value (G + 2 * i + 522) c (.var "i") i (vi _) TR.pr hTc.1
    have hr : SExpr.evalF gDefs (G + 2 * (i + 1) + 506 + 6 + 10) c
        (.mul (.sub (.app "pAt" [.var "i"]) (.lit 1))
          (.pow (.lit 2) (.sub (.var "D") (.var "cl"))))
        = (((TR.pr i - 1) * 2 ^ (33 - 21) : Nat) : ℂ) :=
      evalF_mul_nat _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ 1 hpi (evalF_lit_any _ _ _ _) (by have := pr_one_lt hi'; omega))
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
          (valN_sub _ _ _ _ _ 33 21
            (valN_var _ _ _ _ _ ((lv "D" (by decide) (by decide)).trans pv_D))
            (valN_var _ _ _ _ _ ((lv "cl" (by decide) (by decide)).trans pv_cl))
            (by norm_num)))
    apply holds_lt gDefs _ c _ _ _ _ hl hr
    calc _ ≤ HoareDlogTelescoping.weightedWindows 506 6 y
            (HoareDlogValues.dPrevN TR 50064 506 6 (i + 1)) :=
          Nat.mod_le _ _
      _ = _ := HoareDlogTelescoping.previous_succ TR 506 50064 506 6 i y
      _ < _ := hbound
  case dlogZ =>
    intro y hy
    set c := pctx.withVar "y" (y : ℂ) with hc
    have lv (s : String) (h2 : s ≠ "y") : c.lookupVar s = pctx.lookupVar s :=
      lv_withVar_ne pctx s "y" _ h2
    have vy (f : Nat) : SExpr.evalF gDefs f c (.var "y") = (y : ℂ) := by
      rw [evalF_var_any]; exact lookupVar_withVar_shadows _ _ _
    rw [gAdmDefs_is_gDefs]
    rw [show F + 101028 = (F + 376) + 2 * (50064 + 1) + 506 + 6 + 10 by omega]
    have hz := HoareDlogAfter.dlogAfter_tail_zero (F + 376) c
      (.add (.var "P") (.lit 1)) (.var "y") 50064 2028 33 6 506 y TR (pointCtx_tables : TR.At pctx)
      ((lv "P" (by decide)).trans pv_P)
      ((lv "mx" (by decide)).trans pv_mx)
      ((lv "D" (by decide)).trans pv_D)
      ((lv "w1" (by decide)).trans pv_w1)
      ((lv "W1" (by decide)).trans pv_W1)
      (evalF_add_nat _ _ _ _ _ 50064 1
        (valN_var _ _ _ _ _ ((lv "P" (by decide)).trans pv_P)) (evalF_lit_any _ _ _ _))
      (vy _)
    exact holds_eq gDefs _ c _ _ 0 0 (by rw [hz]; simp) (evalF_lit_any _ _ _ _) rfl
  case dwBound =>
    intro i hi j hj a ha
    obtain ⟨hi', hj', ha'⟩ := point_entry_range F i j a hi hj ha
    change SProp'.holds gDefs ((F + 101025) + 3) _ entryBound
    exact (entryBound_iff (F + 101025) _ TR i j a _ _ _ _ _ _ _ (point_entry i j a)
      (pr_one_lt hi')).mpr (dw_law i j a hi' hj' ha').1
  case dwLaw =>
    intro i hi j hj a ha
    obtain ⟨hi', hj', ha'⟩ := point_entry_range F i j a hi hj ha
    change SProp'.holds gDefs ((F + 101024) + 4) _ entryLaw
    exact (entryLaw_iff (F + 101024) _ TR i j a _ _ _ _ _ _ _ (point_entry i j a)
      (pr_one_lt hi') N_gt_one_s1).mpr (dw_law i j a hi' hj' ha').2
  all_goals norm_num [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any, evalF_add_any,
    evalF_sub_any, evalF_mul_any, evalF_pow_any, evalF_fdiv_any, toI, (by decide : Int.fdiv 5 2 = 2), (by decide : Int.fdiv 6 2 = 3)]

/-- the point's context carries the certified instance tables
(`HoareDlogTables.Tables`, `⟨primes, gens, dwT⟩`), as `EndToEnd`/`PrintedSpec` consume. -/
theorem point_tables : TR.At pctx := pointCtx_tables

/-- the tables are the certificates' lists and the window logarithm table, entry by entry -/
theorem point_tables_are_the_certificates :
    TR = ⟨fun n => FormalRV.Shor.Witness.RSA2048ResidueL16.primes.getD n 0,
      fun n => FormalRV.Shor.Witness.RSA2048ResidueL16.gens.getD n 0,
      FormalRV.Shor.Witness.RSA2048ResidueL16.dwT⟩ := rfl

#verify_clean point_crtUnits
#verify_clean dw_law
#verify_clean resProd_point
#verify_clean point_satisfies_parsed_requires
#verify_clean point_tables
#verify_clean point_tables_are_the_certificates

end FormalRV.Audit.Gidney2025Fixed.PointRequires
