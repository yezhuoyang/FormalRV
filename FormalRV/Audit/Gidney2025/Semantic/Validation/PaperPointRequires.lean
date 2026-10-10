import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointTables
import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.ResourceWitnessAdmissible
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTables
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeLoopCompatibility
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogAfter
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogBounds
import FormalRV.Shor.Witness.RSA2048Residue.Logs

/-!
The RSA-2048 paper point of the generalized `Gidney2025.prog`, at which the parsed top
`requires` of `spec gidney2025` (60 conjuncts) holds, so the top row is not vacuous at the paper's
instance: `N = RSA2048.N` (2048 bits), `baseG = g = 5`, `baseH = 5^ehD mod N`, `ehLogD = ehD`
(Ekerå's offset reduction at `ehM = 1023`), `m = 1280 = mx + my` with `mx = 1152`, `my = 128`, and
the residue system of `P = 21640` primes below `2^21` (`compiler/_scratch/g25-generalize-20261001/
instance/point.json`).

The arrays are the kernel-checked certificates of `FormalRV.Shor.Witness.RSA2048Residue`:
`Pmod[i] = primes[i]`, `Pm1[i] = primes[i] - 1`, `Gpr[i] = gens[i]` (Lucas certificates),
`DLG[n] = dgT n`, `DLH[n] = dhT n` (discrete logarithms, `Classical.choose` of the existence
theorem), and `Tanf`/`Tbar` the constructed lookup tables of `PaperPointTables`.  Every clause
quantified over `i < P` is discharged by a certificate theorem at the bound index
(`primes_bounds`, `gens_fermat`, `dgT_law`, `dhT_law`) together with the general lemmas
(`dlogAfter_app_value`, `current_sum_lt`, `gPyLoop2_value`, `source_compatibility`); no index range
is enumerated.  The kernel evaluates `N / 2^2032 = 36269` and the three instance literals once.

The statement is at every fuel `F + 44000`: `dlogAfter(P+1, y)` unfolds `P + 1 = 21641` times.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

namespace FormalRV.Audit.Gidney2025.PaperPointRequires

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs pAt_app_value)
open FormalRV.Audit.Gidney2025.WitnessPoint (gAdmTopReq gAdmDefs gAdmDefs_is_gDefs)
open FormalRV.Audit.Gidney2025.WitnessTablesAt (lv_withVar_self lv_withVar_ne)
open FormalRV.Audit.Gidney2025.ResourceWitnessAdmissible (valNapp2 mtruncDefn)
open FormalRV.Audit.Gidney2025.HoarePrimeArithmetic (gpAt_app_value powMod_app_value)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables entryTable entryTable_iff dgAt_app_value
  dhAt_app_value)
open FormalRV.Audit.Gidney2025.PaperPointTables (TR prR grR pctx tables_at pr_bounds pr_one_lt
  mtrunc_value leaf57_holds leaf58_holds pv_P pv_m pv_mx pv_my pv_ell pv_f pv_w1 pv_W1 pv_w3
  pv_W3a pv_W3b pv_w4 pv_W4 pv_D pv_cl pv_modN pv_baseG pv_baseH pv_ehLogD pv_shT pv_trunc
  pv_maskBits pa_Pmod pa_Pm1)

/-! ## §1 The instance: the point's literals are the certified witness -/

/-- `modN` is `RSA2048.N`, the point's 2048-bit modulus. -/
theorem modN_value : FormalRV.Shor.Witness.RSA2048.N =
    17884963516453489776892683308551813641984976685621380647898074534801768754316529975240499320312287088254544268937802391263443030190745156023115842049887636296960011191169952902940357321983867615671818679517521152759059606924231024708302276966694282530839044582325313511358958544615375499445701449763195427124446478932528745626338095662777325704613165600511459383667892429732138186524916044931900561174532987421467625392424099880703846750965651293797613344238435216976485547895392220006688281013146034497504637238972431642650420112552201247745753738194629155089136492299918032736600930494482869778501990713203511425329 := by
  decide +kernel

/-- `baseH` is the point's literal, and `baseH = g^ehD mod N` (`RSA2048Residue.baseH_eq`). -/
theorem baseH_value : FormalRV.Shor.Witness.RSA2048Residue.baseH =
    7008167931962952278210309433517698526569066410731901219180281092994951965462152376658659093564101785932444672544086291751275946497023126391005398382861118936982329607000815581231230260859162161166776107303637950827422974219747192994548574781905043630704219920183083586148547718775605176106278195154801505980284353116421183019165592744607678661553754512096445621227663332002263456354496596804398135688598467694720759482167155840373354976905905193260560883409447874775214254744852471645458606825943503924890278719446463853428157771122110648123057529489205625459201382748969928723956500919367703912543322885690879248354
    ∧ FormalRV.Shor.Witness.RSA2048Residue.baseH =
      FormalRV.Shor.Witness.RSA2048.g ^ FormalRV.Shor.Witness.RSA2048.ehD %
        FormalRV.Shor.Witness.RSA2048.N :=
  ⟨rfl, FormalRV.Shor.Witness.RSA2048Residue.baseH_eq⟩

/-- `ehLogD` is the point's literal, which is Ekerå's offset logarithm `RSA2048.ehD`
(`2(ehD + 2^ehM + 1) = p + q`, `RSA2048.size_clauses`). -/
theorem ehLogD_value : FormalRV.Shor.Witness.RSA2048.ehD =
    43859130013211444400857729670441072194087397598118595118104636986570764995557735962071820461380752703874089387027877128675906917247614908191414792037129773357732334285826517400128128074067517588165387088797265297476494554294986515005275786684552289205225489287151090207527680806125593498827027904901204384614 := by
  decide +kernel

/-- `baseG` is the generator `g = 5` of the witness. -/
theorem baseG_value : FormalRV.Shor.Witness.RSA2048.g = 5 := rfl

theorem ehD_pos : 0 < FormalRV.Shor.Witness.RSA2048.ehD := by
  rw [ehLogD_value]; norm_num

theorem ehD_lt : FormalRV.Shor.Witness.RSA2048.ehD < 2 ^ (1152 - 128) :=
  lt_of_lt_of_le FormalRV.Shor.Witness.RSA2048.size_clauses.1
    (Nat.pow_le_pow_right (by norm_num) (by norm_num [FormalRV.Shor.Witness.RSA2048.ehM]))

theorem N_gt_one : 1 < FormalRV.Shor.Witness.RSA2048.N :=
  lt_of_lt_of_le (by norm_num) FormalRV.Shor.Witness.RSA2048.size_clauses.2.2.1

/-! ## §2 The certificate facts, in the instance tables `TR` -/

theorem fermat_at (i : Nat) (hi : i < 21640) : TR.gr i ^ (TR.pr i - 1) % TR.pr i = 1 := by
  show grR i ^ (prR i - 1) % prR i = 1
  exact FormalRV.Shor.Witness.RSA2048Residue.gens_fermat i hi

theorem dg_law (i k : Nat) (hi : i < 21640) (hk : k < 1152) :
    TR.dg (i * 1152 + k) < TR.pr i - 1 ∧
      TR.gr i ^ TR.dg (i * 1152 + k) % TR.pr i =
        (5 ^ (2 ^ k) % FormalRV.Shor.Witness.RSA2048.N) % TR.pr i := by
  show FormalRV.Shor.Witness.RSA2048Residue.dgT (i * 1152 + k) < prR i - 1 ∧
      grR i ^ FormalRV.Shor.Witness.RSA2048Residue.dgT (i * 1152 + k) % prR i =
        (5 ^ (2 ^ k) % FormalRV.Shor.Witness.RSA2048.N) % prR i
  exact FormalRV.Shor.Witness.RSA2048Residue.dgT_law i hi k hk

theorem dh_law (i k : Nat) (hi : i < 21640) (hk : k < 128) :
    TR.dh (i * 128 + k) < TR.pr i - 1 ∧
      TR.gr i ^ TR.dh (i * 128 + k) % TR.pr i =
        (FormalRV.Shor.Witness.RSA2048Residue.baseH ^ (2 ^ k) %
          FormalRV.Shor.Witness.RSA2048.N) % TR.pr i := by
  show FormalRV.Shor.Witness.RSA2048Residue.dhT (i * 128 + k) < prR i - 1 ∧
      grR i ^ FormalRV.Shor.Witness.RSA2048Residue.dhT (i * 128 + k) % prR i =
        (FormalRV.Shor.Witness.RSA2048Residue.baseH ^ (2 ^ k) %
          FormalRV.Shor.Witness.RSA2048.N) % prR i
  exact FormalRV.Shor.Witness.RSA2048Residue.dhT_law i hi k hk

/-! ## §3 `Mtrunc(modN, shT)` at the point -/

theorem mtruncVal (F : Nat) :
    SExpr.evalF gAdmDefs (F + 44000) pctx
      (SExpr.app "Mtrunc" [SExpr.var "modN", SExpr.var "shT"]) = ((36269 : Nat) : ℂ) := by
  refine valNapp2 gAdmDefs (F + 43999) _ "Mtrunc" "nMod" "tSh" _ _ _
    FormalRV.Shor.Witness.RSA2048.N 2032 36269 mtruncDefn (valN_var _ _ _ _ _ pv_modN)
    (valN_var _ _ _ _ _ pv_shT) ?_
  have h := valN_fdiv gAdmDefs (F + 43999)
    { pctx with vars := [("nMod", ((FormalRV.Shor.Witness.RSA2048.N : Nat) : ℂ)),
      ("tSh", ((2032 : Nat) : ℂ))] ++ pctx.vars } (SExpr.var "nMod")
    (SExpr.pow (SExpr.lit 2) (SExpr.var "tSh")) FormalRV.Shor.Witness.RSA2048.N (2 ^ 2032)
    (valN_var _ _ _ _ _ rfl)
    (valN_pow _ _ _ _ _ 2 2032 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))
    (Nat.two_pow_pos _)
  rw [h, mtrunc_value]

theorem fdiv52 : Int.fdiv 5 2 = 2 := by decide
theorem fdiv62 : Int.fdiv 6 2 = 3 := by decide

/-! ## §4 Every conjunct of the parsed `requires` at the paper point -/

/-- ★★★ **EVERY CONJUNCT OF THE ACTUAL PARSED `requires` OF `spec gidney2025` HOLDS AT THE
RSA-2048 PAPER POINT**, with the certified residue-system tables, at every fuel above `44000`. -/
theorem paper_point_satisfies_parsed_requires (F : Nat) :
    SProp'.holds gAdmDefs (F + 44000) pctx gAdmTopReq.requires := by
  refine ⟨
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?mtrunc, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?primeArrays, ?dlogB, ?dlogZ,
    ?_, ?_, ?_, ?_, ?_, ?ehpos, ?ehlt, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?dgTable, ?dhTable, ?t57, ?t58, ?mpos⟩
  case t57 => exact leaf57_holds F
  case t58 => exact leaf58_holds F
  case mpos =>
    exact holds_le gAdmDefs (F + 44000) pctx _ _ 1 36269 (valN_lit _ _ _ _)
      (mtruncVal F) (by norm_num)
  case mtrunc =>
    apply holds_le gAdmDefs (F + 44000) pctx _ _ (2 ^ 26 + 21640 * 5 * 36268) 8589934592
      ?_ (valN_var _ _ _ _ _ pv_trunc) (by norm_num)
    apply valN_add _ _ _ _ _ (2 ^ 26) (21640 * 5 * 36268)
      (valN_pow _ _ _ _ _ 2 26 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ pv_maskBits))
    exact valN_mul _ _ _ _ _ (21640 * 5) 36268
      (valN_mul _ _ _ _ _ 21640 5 (valN_var _ _ _ _ _ pv_P) (valN_var _ _ _ _ _ pv_W4))
      (valN_sub _ _ _ _ _ 36269 1 (mtruncVal F) (valN_lit _ _ _ _) (by norm_num))
  case ehpos =>
    exact holds_lt gAdmDefs (F + 44000) pctx _ _ 0 FormalRV.Shor.Witness.RSA2048.ehD
      (valN_lit _ _ _ _) (valN_var _ _ _ _ _ pv_ehLogD) ehD_pos
  case ehlt =>
    exact holds_lt gAdmDefs (F + 44000) pctx _ _ FormalRV.Shor.Witness.RSA2048.ehD
      (2 ^ (1152 - 128)) (valN_var _ _ _ _ _ pv_ehLogD)
      (valN_pow _ _ _ _ _ 2 (1152 - 128) (valN_lit _ _ _ _)
        (valN_sub _ _ _ _ _ 1152 128 (valN_var _ _ _ _ _ pv_mx) (valN_var _ _ _ _ _ pv_my)
          (by norm_num)))
      ehD_lt
  case primeArrays =>
    intro i hi
    have hi' : i < 21640 := by
      simpa only [evalF_var_any, pv_P, toN_natCast] using hi
    obtain ⟨h2, hlt, hle⟩ := pr_bounds i hi'
    have hp1 : 1 < TR.pr i := pr_one_lt hi'
    set c := pctx.withVar "i" (i : ℂ) with hc
    have lv (s : String) (hs : s ≠ "i") : c.lookupVar s = pctx.lookupVar s :=
      lv_withVar_ne pctx s "i" _ hs
    have vi (f : Nat) : SExpr.evalF gDefs f c (.var "i") = (i : ℂ) := by
      rw [evalF_var_any]; exact lv_withVar_self _ _ _
    have hTc : TR.At c := tables_at
    have hpi : SExpr.evalF gDefs (F + 44000) c (.app "pAt" [.var "i"]) = ((TR.pr i : Nat) : ℂ) :=
      pAt_app_value (F + 43998) c (.var "i") i (vi _) TR.pr hTc.1
    have hgi : SExpr.evalF gDefs (F + 43999) c (.app "gpAt" [.var "i"]) =
        ((TR.gr i : Nat) : ℂ) :=
      gpAt_app_value (F + 43997) c (.var "i") i (vi _) TR.gr hTc.2.1
    have hpi' : SExpr.evalF gDefs (F + 43999) c (.app "pAt" [.var "i"]) =
        ((TR.pr i : Nat) : ℂ) :=
      pAt_app_value (F + 43997) c (.var "i") i (vi _) TR.pr hTc.1
    have vD (f : Nat) : SExpr.evalF gDefs f c (.var "D") = ((32 : Nat) : ℂ) :=
      valN_var _ _ _ _ _ ((lv "D" (by decide)).trans pv_D)
    have vcl (f : Nat) : SExpr.evalF gDefs f c (.var "cl") = ((21 : Nat) : ℂ) :=
      valN_var _ _ _ _ _ ((lv "cl" (by decide)).trans pv_cl)
    have vell (f : Nat) : SExpr.evalF gDefs f c (.var "ell") = ((21 : Nat) : ℂ) :=
      valN_var _ _ _ _ _ ((lv "ell" (by decide)).trans pv_ell)
    have vbound : SExpr.evalF gDefs (F + 44000) c
        (.mul (.sub (.app "pAt" [.var "i"]) (.lit 1))
          (.pow (.lit 2) (.sub (.var "D") (.var "cl"))))
        = (((TR.pr i - 1) * 2 ^ (32 - 21) : Nat) : ℂ) :=
      valN_mul _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ 1 hpi (valN_lit _ _ _ _) (by omega))
        (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _)
          (valN_sub _ _ _ _ _ 32 21 (vD _) (vcl _) (by norm_num)))
    have hidx (s : String) :
        SExpr.evalF gDefs (F + 44000) c (.idx s (.var "i")) = c.lookupArr s i := by
      rw [evalF_idx_any, vi, toN_cast]
    rw [gAdmDefs_is_gDefs]
    refine ⟨?two, ?width, ?cap, ?pmod, ?pm1, ?fermat, ?window, ?compat⟩
    case two =>
      exact holds_le gDefs (F + 44000) c _ _ 2 (TR.pr i) (valN_lit _ _ _ _) hpi h2
    case width =>
      exact holds_lt gDefs (F + 44000) c _ _ (TR.pr i - 1) (2 ^ 21)
        (valN_sub _ _ _ _ _ _ 1 hpi (valN_lit _ _ _ _) (by omega))
        (valN_pow _ _ _ _ _ 2 21 (valN_lit _ _ _ _) (vcl _)) hlt
    case cap =>
      exact holds_le gDefs (F + 44000) c _ _ (TR.pr i) (2 ^ 21) hpi
        (valN_pow _ _ _ _ _ 2 21 (valN_lit _ _ _ _) (vell _)) hle
    case pmod =>
      refine holds_eq gDefs (F + 44000) c _ _ (TR.pr i) (TR.pr i) ?_ hpi rfl
      rw [hidx "Pmod"]; exact pa_Pmod i
    case pm1 =>
      refine holds_eq gDefs (F + 44000) c _ _ (TR.pr i - 1) (TR.pr i - 1) ?_
        (valN_sub _ _ _ _ _ _ 1 hpi (valN_lit _ _ _ _) (by omega)) rfl
      rw [hidx "Pm1"]; exact pa_Pm1 i
    case fermat =>
      apply holds_eq gDefs (F + 44000) c _ _ (TR.gr i ^ (TR.pr i - 1) % TR.pr i) 1 ?_
        (valN_lit _ _ _ _) (fermat_at i hi')
      exact powMod_app_value (F + 43999) c _ _ _ (TR.gr i) (TR.pr i - 1) (TR.pr i) hgi
        (valN_sub _ _ _ _ _ _ 1 hpi' (valN_lit _ _ _ _) (by omega)) hpi' hp1
    case window =>
      intro x0 hx0
      rw [vbound, toN_natCast] at hx0
      set c' := c.withVar "x0" (x0 : ℂ) with hc'
      have lv' (s : String) (hs : s ≠ "x0") : c'.lookupVar s = c.lookupVar s :=
        lv_withVar_ne c s "x0" _ hs
      have vi' (f : Nat) : SExpr.evalF gDefs f c' (.var "i") = (i : ℂ) := by
        rw [evalF_var_any, lv' "i" (by decide)]; rw [← evalF_var_any gDefs f]; exact vi f
      have vx (f : Nat) : SExpr.evalF gDefs f c' (.var "x0") = (x0 : ℂ) := by
        rw [evalF_var_any]; exact lv_withVar_self _ _ _
      have vD' (f : Nat) : SExpr.evalF gDefs f c' (.var "D") = ((32 : Nat) : ℂ) :=
        valN_var _ _ _ _ _ ((lv' "D" (by decide)).trans ((lv "D" (by decide)).trans pv_D))
      have vcl' (f : Nat) : SExpr.evalF gDefs f c' (.var "cl") = ((21 : Nat) : ℂ) :=
        valN_var _ _ _ _ _ ((lv' "cl" (by decide)).trans ((lv "cl" (by decide)).trans pv_cl))
      have hp' : SExpr.evalF gDefs (2 * (32 - 21) + (F + 43972) + 5) c'
          (.sub (.app "pAt" [.var "i"]) (.lit 1)) = ((TR.pr i - 1 : Nat) : ℂ) := by
        have h := pAt_app_value (F + 43997) c' (.var "i") i (vi' _) TR.pr hTc.1
        rw [show F + 43997 + 2 = 2 * (32 - 21) + (F + 43972) + 5 by omega] at h
        exact valN_sub _ _ _ _ _ _ 1 h (valN_lit _ _ _ _) (by omega)
      have hloop := Loop2LoopValue.gPyLoop2_value (F + 43972) c' (.var "D") (.var "cl")
        (.sub (.app "pAt" [.var "i"]) (.lit 1)) (.var "x0") 32 21 (TR.pr i - 1) x0
        (vD' _) (vcl' _) hp' (vx _) (by norm_num)
      rw [show 2 * (32 - 21) + (F + 43972) + 6 = F + 44000 by omega] at hloop
      apply holds_lt gDefs (F + 44000) c' _ _ _ (2 ^ 21) (valN_mod _ _ _ _ _ _ (2 ^ 21) hloop
        (valN_pow _ _ _ _ _ 2 21 (valN_lit _ _ _ _) (vcl' _)) (by positivity))
      · exact valN_pow _ _ _ _ _ 2 21 (valN_lit _ _ _ _)
          (valN_mul _ _ _ _ _ 7 3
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
      have h := HoarePrimeLoopCompatibility.source_compatibility (F + 43941) c' 32 21 3 7 7 i x0
        ((lv' "D" (by decide) (by decide)).trans pv_D)
        ((lv' "cl" (by decide) (by decide)).trans pv_cl)
        ((lv' "w3" (by decide) (by decide)).trans pv_w3)
        ((lv' "W3a" (by decide) (by decide)).trans pv_W3a)
        ((lv' "W3b" (by decide) (by decide)).trans pv_W3b)
        ((lv_withVar_ne c "i" "x0" _ (by decide)).trans (lv_withVar_self _ _ _))
        (lv_withVar_self _ _ _)
        TR hTc hp1 (fermat_at i hi')
        (by norm_num) (by norm_num) (by norm_num) hlt
        (show TR.pr i ≤ 2 ^ (7 * 3) from hle) hx0
      exact h
  case dlogB =>
    intro i hi y hy
    have hi' : i < 21640 := by simpa only [evalF_var_any, pv_P, toN_natCast] using hi
    set c := (pctx.withVar "i" (i : ℂ)).withVar "y" (y : ℂ) with hc
    have lv (s : String) (h1 : s ≠ "i") (h2 : s ≠ "y") : c.lookupVar s = pctx.lookupVar s :=
      (lv_withVar_ne _ s "y" _ h2).trans (lv_withVar_ne pctx s "i" _ h1)
    have hy' : y < 2 ^ 1280 := by
      have vm : SExpr.evalF gAdmDefs (F + 44000) (pctx.withVar "i" (i : ℂ))
          (.pow (.lit 2) (.var "m")) = ((2 ^ 1280 : Nat) : ℂ) :=
        valN_pow _ _ _ _ _ 2 1280 (valN_lit _ _ _ _)
          (valN_var _ _ _ _ _ ((lv_withVar_ne pctx "m" "i" _ (by decide)).trans pv_m))
      rw [vm, toN_natCast] at hy
      exact hy
    have vi (f : Nat) : SExpr.evalF gDefs f c (.var "i") = (i : ℂ) := by
      rw [evalF_var_any]
      exact (lv_withVar_ne _ "i" "y" _ (by decide)).trans (lv_withVar_self _ _ _)
    have vy (f : Nat) : SExpr.evalF gDefs f c (.var "y") = (y : ℂ) := by
      rw [evalF_var_any]; exact lv_withVar_self _ _ _
    rw [gAdmDefs_is_gDefs]
    obtain ⟨G, hG⟩ : ∃ G, F + 44000 = G + 2 * (i + 1) + 214 + 6 + 10 :=
      ⟨F + 44000 - (2 * (i + 1) + 230), by omega⟩
    rw [hG]
    have hTc : TR.At c := tables_at
    have hl := HoareDlogAfter.dlogAfter_app_value (i + 1) G c
      (.add (.var "i") (.lit 1)) (.var "y") 21640 1152 32 6 214 y TR hTc 128
      ((lv "my" (by decide) (by decide)).trans pv_my)
      ((lv "P" (by decide) (by decide)).trans pv_P)
      ((lv "mx" (by decide) (by decide)).trans pv_mx)
      ((lv "D" (by decide) (by decide)).trans pv_D)
      ((lv "w1" (by decide) (by decide)).trans pv_w1)
      ((lv "W1" (by decide) (by decide)).trans pv_W1)
      (valN_add _ _ _ _ _ i 1 (vi _) (valN_lit _ _ _ _)) (vy _)
    have hbound := HoareDlogBounds.current_sum_lt TR 214 6 y 1280 21640 1152 128 i 32 21
      (by norm_num) hy' (by norm_num) (pr_one_lt hi')
      (fun k hk => (dg_law i k hi' hk).1) (fun k hk => (dh_law i k hi' hk).1) (by norm_num)
    have hpi : SExpr.evalF gDefs (G + 2 * (i + 1) + 214 + 6 + 10) c
        (.app "pAt" [.var "i"]) = ((TR.pr i : Nat) : ℂ) := by
      rw [show G + 2 * (i + 1) + 214 + 6 + 10 = (G + 2 * i + 230) + 2 by omega]
      exact pAt_app_value (G + 2 * i + 230) c (.var "i") i (vi _) TR.pr hTc.1
    have hr : SExpr.evalF gDefs (G + 2 * (i + 1) + 214 + 6 + 10) c
        (.mul (.sub (.app "pAt" [.var "i"]) (.lit 1))
          (.pow (.lit 2) (.sub (.var "D") (.var "cl"))))
        = (((TR.pr i - 1) * 2 ^ (32 - 21) : Nat) : ℂ) :=
      valN_mul _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ 1 hpi (valN_lit _ _ _ _) (by have := pr_one_lt hi'; omega))
        (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _)
          (valN_sub _ _ _ _ _ 32 21
            (valN_var _ _ _ _ _ ((lv "D" (by decide) (by decide)).trans pv_D))
            (valN_var _ _ _ _ _ ((lv "cl" (by decide) (by decide)).trans pv_cl))
            (by norm_num)))
    apply holds_lt gDefs _ c _ _ _ _ hl hr
    calc _ ≤ HoareDlogTelescoping.weightedWindows 214 6 y
            (HoareDlogValues.dPrevN TR 21640 1152 128 (i + 1)) :=
          Nat.mod_le _ _
      _ = _ := HoareDlogTelescoping.previous_succ TR 214 21640 1152 128 6 i y
      _ < _ := hbound
  case dlogZ =>
    intro y hy
    set c := pctx.withVar "y" (y : ℂ) with hc
    have lv (s : String) (h2 : s ≠ "y") : c.lookupVar s = pctx.lookupVar s :=
      lv_withVar_ne pctx s "y" _ h2
    have vy (f : Nat) : SExpr.evalF gDefs f c (.var "y") = (y : ℂ) := by
      rw [evalF_var_any]; exact lv_withVar_self _ _ _
    rw [gAdmDefs_is_gDefs]
    rw [show F + 44000 = (F + 488) + 2 * (21640 + 1) + 214 + 6 + 10 by omega]
    have hz := HoareDlogAfter.dlogAfter_tail_zero (F + 488) c
      (.add (.var "P") (.lit 1)) (.var "y") 21640 1152 32 6 214 y TR tables_at 128
      ((lv "my" (by decide)).trans pv_my)
      ((lv "P" (by decide)).trans pv_P)
      ((lv "mx" (by decide)).trans pv_mx)
      ((lv "D" (by decide)).trans pv_D)
      ((lv "w1" (by decide)).trans pv_w1)
      ((lv "W1" (by decide)).trans pv_W1)
      (valN_add _ _ _ _ _ 21640 1
        (valN_var _ _ _ _ _ ((lv "P" (by decide)).trans pv_P)) (valN_lit _ _ _ _))
      (vy _)
    exact holds_eq gDefs _ c _ _ 0 0 (by rw [hz]; simp) (valN_lit _ _ _ _) rfl
  case dgTable =>
    intro i hi k hk
    have hi' : i < 21640 := by simpa only [evalF_var_any, pv_P, toN_natCast] using hi
    have hmx : (pctx.withVar "i" (i : ℂ)).lookupVar "mx" = ((1152 : Nat) : ℂ) := rfl
    have hk' : k < 1152 := by simpa only [evalF_var_any, hmx, toN_natCast] using hk
    set ck := (pctx.withVar "i" (i : ℂ)).withVar "k" (k : ℂ) with hck
    have hTk : TR.At ck := tables_at
    have hci : ck.lookupVar "i" = (i : ℂ) :=
      (lv_withVar_ne _ "i" "k" _ (by decide)).trans (lv_withVar_self _ _ _)
    have hkk : ck.lookupVar "k" = (k : ℂ) := lv_withVar_self _ _ _
    change SProp'.holds gDefs ((F + 43997) + 3) ck (entryTable "dgAt" "baseG")
    refine (entryTable_iff (F + 43997) ck "dgAt" "baseG" i k 5 FormalRV.Shor.Witness.RSA2048.N
      (TR.dg (i * 1152 + k)) TR.pr TR.gr hTk.1 hTk.2.1 hci hkk rfl rfl N_gt_one (pr_one_lt hi')
      (fun f => dgAt_app_value f ck _ _ i k 1152 (by rw [evalF_var_any, hci])
        (by rw [evalF_var_any, hkk]) rfl TR.dg hTk.2.2.1)).mpr ?_
    exact dg_law i k hi' hk'
  case dhTable =>
    intro i hi k hk
    have hi' : i < 21640 := by simpa only [evalF_var_any, pv_P, toN_natCast] using hi
    have hmy : (pctx.withVar "i" (i : ℂ)).lookupVar "my" = ((128 : Nat) : ℂ) := rfl
    have hk' : k < 128 := by simpa only [evalF_var_any, hmy, toN_natCast] using hk
    set ck := (pctx.withVar "i" (i : ℂ)).withVar "k" (k : ℂ) with hck
    have hTk : TR.At ck := tables_at
    have hci : ck.lookupVar "i" = (i : ℂ) :=
      (lv_withVar_ne _ "i" "k" _ (by decide)).trans (lv_withVar_self _ _ _)
    have hkk : ck.lookupVar "k" = (k : ℂ) := lv_withVar_self _ _ _
    change SProp'.holds gDefs ((F + 43997) + 3) ck (entryTable "dhAt" "baseH")
    refine (entryTable_iff (F + 43997) ck "dhAt" "baseH" i k
      FormalRV.Shor.Witness.RSA2048Residue.baseH FormalRV.Shor.Witness.RSA2048.N
      (TR.dh (i * 128 + k)) TR.pr TR.gr hTk.1 hTk.2.1 hci hkk rfl rfl N_gt_one (pr_one_lt hi')
      (fun f => dhAt_app_value f ck _ _ i k 128 (by rw [evalF_var_any, hci])
        (by rw [evalF_var_any, hkk]) rfl TR.dh hTk.2.2.2)).mpr ?_
    exact dh_law i k hi' hk'
  all_goals norm_num [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any, evalF_add_any,
    evalF_sub_any, evalF_mul_any, evalF_pow_any, evalF_fdiv_any, toI, fdiv52, fdiv62]

/-- ★ the paper-point context carries the certified instance tables
(`HoareDlogTables.Tables`, `⟨primes, gens, dgT, dhT⟩`), as `EndToEnd`/`PrintedSpec` consume. -/
theorem paper_point_tables : TR.At pctx := tables_at

/-- ★ the tables are the certificates' lists and logarithm tables, entry by entry -/
theorem paper_point_tables_are_the_certificates :
    TR = ⟨fun n => FormalRV.Shor.Witness.RSA2048Residue.primes.getD n 0,
      fun n => FormalRV.Shor.Witness.RSA2048Residue.gens.getD n 0,
      FormalRV.Shor.Witness.RSA2048Residue.dgT, FormalRV.Shor.Witness.RSA2048Residue.dhT⟩ := rfl

#verify_clean modN_value
#verify_clean baseH_value
#verify_clean ehLogD_value
#verify_clean paper_point_satisfies_parsed_requires
#verify_clean paper_point_tables
#verify_clean paper_point_tables_are_the_certificates

end FormalRV.Audit.Gidney2025.PaperPointRequires
