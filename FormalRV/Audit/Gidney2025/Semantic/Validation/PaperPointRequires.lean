import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointTableLaws
import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.ResourceWitnessConjuncts
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTables
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeLoopCompatibility
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogAfter
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogBounds
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareResidueReconstruction
import FormalRV.Shor.EkeraHastad.SourceEvent
import FormalRV.Shor.Witness.RSA2048Residue.Logs
import FormalRV.Shor.Witness.RSA2048Residue.Distinct

/-!
# The parsed top `requires` holds at the RSA-2048 paper point

This module proves `paper_point_satisfies_parsed_requires`: at the RSA-2048 paper point of the generalized
`Gidney2025.prog` every one of the 65 conjuncts of the parsed top `requires` of `spec gidney2025` holds, so
the top row's `requires` is satisfiable at the paper's instance: `N = RSA2048.N` (2048 bits),
`baseG = g = 5`, `baseH = 5^(-ehD) mod N` (`g^ehD * baseH ≡ 1`), `ehLogD = ehD` (Ekerå's offset reduction at
`ehM = 1023`), `m = 1280 = mx + my` with `mx = 1152`, `my = 128`, the residue system of `P = 21696` primes
below `2^21`, `trunc = N // 2^2015 = 4753864465` and `maskBits = 28`
(`Resource/Inputs/Instance/rsa2048.inputs`). `paper_point_tables` shows that the point's context carries the
certified instance tables.

## The arrays and how each clause is discharged

The arrays are the kernel-checked certificates of `FormalRV.Shor.Witness.RSA2048Residue`:
`Pmod[i] = primes[i]`, `Pm1[i] = primes[i] - 1`, `Gpr[i] = gens[i]` (Lucas certificates), `DLW[n] = dwT n`
(the window discrete logarithms, `Classical.choose` of the existence theorem), and `Tanf`/`Tbar` the
constructed lookup tables of `PaperPointTables` (their laws: `PaperPointTableLaws`). Every clause quantified
over `i < P` is discharged by a certificate theorem at the bound index (`primes_bounds`, `gens_fermat`,
`dwT_law`) together with the general lemmas (`dlogAfter_app_value`, `current_sum_lt`, `gPyLoop2_value`,
`source_compatibility`); no index range is enumerated. The two conditions on the residue-system modulus are
the certificate theorems `prod_bound` (`N^214 ≤ ∏ primes`) and `deviation_bound`
(`2^33 * |∏ primes bmod N| < N`), read at `resProd(P)` through `resProdN_eq_list_prod`; the relation of the
two bases is `baseH_rel`. The kernel evaluates `N / 2^2015 = 4753864465` and the two instance literals `N`,
`ehD` once. The last conjunct, `∀ i < P . contribOf(resProd(P), pAt(i)) % pAt(i) = 1` (finding S12: the
primes are a residue system), is the reconstruction law `CrtUnits TR 21696`
(`PaperPointAccumulator.paper_point_crtUnits`: the 21696 certified primes are distinct), read at the parsed
clause through `HoareResidueReconstruction.holds_crtClause_iff`.

The statement is at every fuel `F + 44000`: `dlogAfter(P+1, y)` unfolds `P + 1 = 21697` times.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

namespace FormalRV.Audit.Gidney2025.PaperPointAccumulator

/-- **The paper point's prime table satisfies the reconstruction law**: its 21696 entries are
primes (`prime_and_order`, the Lucas certificates) and pairwise distinct (`primes_getD_inj`).
It is stated in this module, ahead of `paper_point_satisfies_parsed_requires`, whose 65th conjunct
it discharges (finding S12); the declaration keeps its name. -/
theorem paper_point_crtUnits :
    HoareResidueReconstruction.CrtUnits PaperPointTables.TR 21696 :=
  HoareResidueReconstruction.crtUnits_of_distinct_primes PaperPointTables.TR 21696
    (fun i hi => (FormalRV.Shor.Witness.RSA2048Residue.prime_and_order i hi).1)
    FormalRV.Shor.Witness.RSA2048Residue.primes_getD_inj

end FormalRV.Audit.Gidney2025.PaperPointAccumulator

namespace FormalRV.Audit.Gidney2025.PaperPointRequires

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
open FormalRV.Audit.Gidney2025.PaperPointTables (TR prR grR pctx tables_at pr_bounds pr_one_lt
  mtrunc_value leaf57_holds leaf58_holds pv_P pv_m pv_mx pv_my pv_ell pv_f pv_w1 pv_W1 pv_w3
  pv_W3a pv_W3b pv_w4 pv_W4 pv_D pv_cl pv_modN pv_baseG pv_baseH pv_ehLogD pv_shT pv_trunc
  pa_Pmod pa_Pm1)
open FormalRV.Shor.Witness (winProd)
open FormalRV.Shor.EkeraHastad.SourceEvent (bmodAbsBody evalF_bmodAbs bmodAbs_nat_eq_abs_cresid)

/-! ## §1 The instance: the point's literals are the certified witness -/

/-- `modN` is `RSA2048.N`, the point's 2048-bit modulus. -/
theorem modN_value : FormalRV.Shor.Witness.RSA2048.N =
    17884963516453489776892683308551813641984976685621380647898074534801768754316529975240499320312287088254544268937802391263443030190745156023115842049887636296960011191169952902940357321983867615671818679517521152759059606924231024708302276966694282530839044582325313511358958544615375499445701449763195427124446478932528745626338095662777325704613165600511459383667892429732138186524916044931900561174532987421467625392424099880703846750965651293797613344238435216976485547895392220006688281013146034497504637238972431642650420112552201247745753738194629155089136492299918032736600930494482869778501990713203511425329 := by
  decide +kernel

/-- `baseH` is the point's literal, and `g^ehD * baseH ≡ 1 (mod N)`: `baseH = g^(-ehD) mod N`
(`RSA2048Residue.baseH_rel`). -/
theorem baseH_value : FormalRV.Shor.Witness.RSA2048Residue.baseH =
    830745351395564156209681635657445720660609335721279888783167226508529014634472686819921399197689498791069922293929226660201447886063883187197810972307334892106891405486659546023722931519212823063631096609907316731060506517125699333126202242246823099601433169564086370895879803217377092378913360808975033550551567083441474742136016343642336653397797601436831529455385571587949106487898161700365049027710591999411620447711426179732882835732957765355417277404908126514660325593005326397222069748721774271883131579972033371298744306549680823577899426499113467278538136077726355640375370838393630477531180501248955582546
    ∧ FormalRV.Shor.Witness.RSA2048.g ^ FormalRV.Shor.Witness.RSA2048.ehD %
        FormalRV.Shor.Witness.RSA2048.N * FormalRV.Shor.Witness.RSA2048Residue.baseH %
          FormalRV.Shor.Witness.RSA2048.N = 1 :=
  ⟨rfl, FormalRV.Shor.Witness.RSA2048Residue.baseH_rel⟩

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

theorem fermat_at (i : Nat) (hi : i < 21696) : TR.gr i ^ (TR.pr i - 1) % TR.pr i = 1 := by
  show grR i ^ (prR i - 1) % prR i = 1
  exact FormalRV.Shor.Witness.RSA2048Residue.gens_fermat i hi

/-- the window table law (`RSA2048Residue.dwT_law`) at `DLW[(i*W1 + j)*2^w1 + a]`: the entry is
below `p_i - 1` and is a logarithm of the window product to the base `g_i` modulo `p_i` -/
theorem dw_law (i j a : Nat) (hi : i < 21696) (hj : j < 214) (ha : a < 64) :
    TR.dw ((i * 214 + j) * 2 ^ 6 + a) < TR.pr i - 1 ∧
      TR.gr i ^ TR.dw ((i * 214 + j) * 2 ^ 6 + a) % TR.pr i =
        winProd 5 FormalRV.Shor.Witness.RSA2048Residue.baseH FormalRV.Shor.Witness.RSA2048.N
          6 1152 1280 j a % TR.pr i := by
  rw [show (2 : Nat) ^ 6 = 64 by norm_num]
  exact FormalRV.Shor.Witness.RSA2048Residue.dwT_law i hi j hj a ha

/-- the residue-system modulus `resProd(P)` at the point is the product of the certified primes,
the number `prod_bound` and `deviation_bound` are stated about -/
theorem resProd_point :
    resProdN TR 21696 = FormalRV.Shor.Witness.RSA2048Residue.primes.prod := by
  have h := resProdN_eq_list_prod TR FormalRV.Shor.Witness.RSA2048Residue.primes
    (fun _ _ => rfl)
  rwa [FormalRV.Shor.Witness.RSA2048Residue.primes_length] at h

/-- the context of one window-table entry at the paper point -/
theorem point_entry (i j a : Nat) :
    EntryCtx (((pctx.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).withVar "a" (a : ℂ)) TR i j a
      214 6 1152 1280 5 FormalRV.Shor.Witness.RSA2048Residue.baseH
      FormalRV.Shor.Witness.RSA2048.N where
  tab := tables_at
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
    (hi : i < toN (SExpr.evalF gAdmDefs (F + 44000) pctx (.var "P")))
    (hj : j < toN (SExpr.evalF gAdmDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) (.var "W1")))
    (ha : a < toN (SExpr.evalF gAdmDefs (F + 44000)
      ((pctx.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)) (.pow (.lit 2) (.var "w1")))) :
    i < 21696 ∧ j < 214 ∧ a < 64 := by
  have hW1 : (pctx.withVar "i" (i : ℂ)).lookupVar "W1" = ((214 : Nat) : ℂ) := rfl
  have hw1 : ((pctx.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).lookupVar "w1" =
      ((6 : Nat) : ℂ) := rfl
  rw [valN_toN (valN_pow _ _ _ _ _ 2 6 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw1))] at ha
  exact ⟨by simpa only [evalF_var_any, pv_P, toN_natCast] using hi,
    by simpa only [evalF_var_any, hW1, toN_natCast] using hj, by simpa using ha⟩

/-! ## §3 `Mtrunc(modN, shT)` at the point -/

theorem mtruncVal (F : Nat) :
    SExpr.evalF gAdmDefs (F + 44000) pctx
      (SExpr.app "Mtrunc" [SExpr.var "modN", SExpr.var "shT"]) = ((4753864465 : Nat) : ℂ) := by
  refine valNapp2 gAdmDefs (F + 43999) _ "Mtrunc" "nMod" "tSh" _ _ _
    FormalRV.Shor.Witness.RSA2048.N 2015 4753864465 mtruncDefn (valN_var _ _ _ _ _ pv_modN)
    (valN_var _ _ _ _ _ pv_shT) ?_
  have h := valN_fdiv gAdmDefs (F + 43999)
    { pctx with vars := [("nMod", ((FormalRV.Shor.Witness.RSA2048.N : Nat) : ℂ)),
      ("tSh", ((2015 : Nat) : ℂ))] ++ pctx.vars } (SExpr.var "nMod")
    (SExpr.pow (SExpr.lit 2) (SExpr.var "tSh")) FormalRV.Shor.Witness.RSA2048.N (2 ^ 2015)
    (valN_var _ _ _ _ _ rfl)
    (valN_pow _ _ _ _ _ 2 2015 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl))
    (Nat.two_pow_pos _)
  rw [h, mtrunc_value]

theorem fdiv52 : Int.fdiv 5 2 = 2 := by decide
theorem fdiv62 : Int.fdiv 6 2 = 3 := by decide

/-! ## §4 Every conjunct of the parsed `requires` at the paper point -/

/-- **EVERY CONJUNCT OF THE ACTUAL PARSED `requires` OF `spec gidney2025` HOLDS AT THE
RSA-2048 PAPER POINT**, with the certified residue-system tables, at every fuel above `44000`. -/
theorem paper_point_satisfies_parsed_requires (F : Nat) :
    SProp'.holds gAdmDefs (F + 44000) pctx gAdmTopReq.requires := by
  refine ⟨
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?primeArrays, ?dlogB, ?dlogZ,
    ?_, ?_, ?_, ?_, ?_, ?ehpos, ?ehlt, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?dwBound, ?dwLaw, ?t57, ?t58, ?mpos, ?tpin, ?lbound, ?delta, ?hrel, ?crt⟩
  case t57 => exact leaf57_holds F
  case t58 => exact leaf58_holds F
  case mpos =>
    exact holds_le gAdmDefs (F + 44000) pctx _ _ 1 4753864465 (evalF_lit_any _ _ _ _)
      (mtruncVal F) (by norm_num)
  case tpin =>
    exact holds_eq gAdmDefs (F + 44000) pctx _ _ 4753864465 4753864465
      (valN_var _ _ _ _ _ pv_trunc) (mtruncVal F) rfl
  case lbound =>
    rw [gAdmDefs_is_gDefs]
    refine holds_le gDefs (F + 44000) pctx _ _ (FormalRV.Shor.Witness.RSA2048.N ^ 214) _
      (valN_pow _ _ _ _ _ _ _ (valN_var _ _ _ _ _ pv_modN) (valN_var _ _ _ _ _ pv_W1))
      (resProd_app_value (F + 43997) _ (.var "P") 21696 TR tables_at
        (valN_var _ _ _ _ _ pv_P)) ?_
    rw [resProd_point]
    exact FormalRV.Shor.Witness.RSA2048Residue.prod_bound
  case delta =>
    rw [gAdmDefs_is_gDefs]
    have hd : gDefs.find? (fun p => p.1 == "bmodAbs") =
        some ("bmodAbs", ⟨["u", "nMod"], [], bmodAbsBody "u" "nMod"⟩) := rfl
    have hres := resProd_app_value (F + 43996) pctx (.var "P") 21696 TR tables_at
      (valN_var _ _ _ _ _ pv_P)
    rw [resProd_point] at hres
    have hb : SExpr.evalF gDefs (F + 44000) pctx
        (.app "bmodAbs" [.app "resProd" [.var "P"], .var "modN"]) =
        (((if FormalRV.Shor.Witness.RSA2048Residue.primes.prod % FormalRV.Shor.Witness.RSA2048.N <
              (FormalRV.Shor.Witness.RSA2048.N + 1) / 2
            then FormalRV.Shor.Witness.RSA2048Residue.primes.prod % FormalRV.Shor.Witness.RSA2048.N
            else FormalRV.Shor.Witness.RSA2048.N -
              FormalRV.Shor.Witness.RSA2048Residue.primes.prod % FormalRV.Shor.Witness.RSA2048.N :
            Nat)) : ℂ) := by
      rw [evalF_bmodAbs gDefs (F + 43999) pctx "u" "nMod" (by decide) _ _
        FormalRV.Shor.Witness.RSA2048Residue.primes.prod FormalRV.Shor.Witness.RSA2048.N
        (Nat.zero_lt_of_lt N_gt_one) hd hres (valN_var _ _ _ _ _ pv_modN),
        ← bmodAbs_nat_eq_abs_cresid _ _ (Nat.zero_lt_of_lt N_gt_one)]
      exact Int.cast_natCast _
    exact holds_lt gDefs (F + 44000) pctx _ _ _ FormalRV.Shor.Witness.RSA2048.N
      (evalF_mul_nat _ _ _ _ _ _ _
        (valN_pow _ _ _ _ _ 2 33 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ pv_f)) hb)
      (valN_var _ _ _ _ _ pv_modN) FormalRV.Shor.Witness.RSA2048Residue.deviation_bound
  case hrel =>
    rw [gAdmDefs_is_gDefs]
    exact holds_eq gDefs (F + 44000) pctx _ _
      (FormalRV.Shor.Witness.RSA2048.g ^ FormalRV.Shor.Witness.RSA2048.ehD %
        FormalRV.Shor.Witness.RSA2048.N * FormalRV.Shor.Witness.RSA2048Residue.baseH %
          FormalRV.Shor.Witness.RSA2048.N) 1
      (valN_mod _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _
          (powMod_app_value (F + 43999) pctx _ _ _ FormalRV.Shor.Witness.RSA2048.g
            FormalRV.Shor.Witness.RSA2048.ehD FormalRV.Shor.Witness.RSA2048.N
            (valN_var _ _ _ _ _ pv_baseG) (valN_var _ _ _ _ _ pv_ehLogD)
            (valN_var _ _ _ _ _ pv_modN) N_gt_one)
          (valN_var _ _ _ _ _ pv_baseH))
        (valN_var _ _ _ _ _ pv_modN) (Nat.zero_lt_of_lt N_gt_one))
      (evalF_lit_any _ _ _ _) FormalRV.Shor.Witness.RSA2048Residue.baseH_rel
  case crt =>
    rw [gAdmDefs_is_gDefs]
    change SProp'.holds gDefs ((F + 43996) + 4) pctx HoareResidueReconstruction.crtClause
    exact (HoareResidueReconstruction.holds_crtClause_iff (F + 43996) pctx TR tables_at 21696 pv_P
      (fun i hi => (pr_bounds i hi).1)).mpr PaperPointAccumulator.paper_point_crtUnits
  case ehpos =>
    exact holds_lt gAdmDefs (F + 44000) pctx _ _ 0 FormalRV.Shor.Witness.RSA2048.ehD
      (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ pv_ehLogD) ehD_pos
  case ehlt =>
    exact holds_lt gAdmDefs (F + 44000) pctx _ _ FormalRV.Shor.Witness.RSA2048.ehD
      (2 ^ (1152 - 128)) (valN_var _ _ _ _ _ pv_ehLogD)
      (valN_pow _ _ _ _ _ 2 (1152 - 128) (evalF_lit_any _ _ _ _)
        (valN_sub _ _ _ _ _ 1152 128 (valN_var _ _ _ _ _ pv_mx) (valN_var _ _ _ _ _ pv_my)
          (by norm_num)))
      ehD_lt
  case primeArrays =>
    intro i hi
    have hi' : i < 21696 := by
      simpa only [evalF_var_any, pv_P, toN_natCast] using hi
    obtain ⟨h2, hlt, hle⟩ := pr_bounds i hi'
    have hp1 : 1 < TR.pr i := pr_one_lt hi'
    set c := pctx.withVar "i" (i : ℂ) with hc
    have lv (s : String) (hs : s ≠ "i") : c.lookupVar s = pctx.lookupVar s :=
      lv_withVar_ne pctx s "i" _ hs
    have vi (f : Nat) : SExpr.evalF gDefs f c (.var "i") = (i : ℂ) := by
      rw [evalF_var_any]; exact lookupVar_withVar_shadows _ _ _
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
      evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ 1 hpi (evalF_lit_any _ _ _ _) (by omega))
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
          (valN_sub _ _ _ _ _ 32 21 (vD _) (vcl _) (by norm_num)))
    have hidx (s : String) :
        SExpr.evalF gDefs (F + 44000) c (.idx s (.var "i")) = c.lookupArr s i := by
      rw [evalF_idx_any, vi, toN_natCast]
    rw [gAdmDefs_is_gDefs]
    refine ⟨?two, ?width, ?cap, ?pmod, ?pm1, ?fermat, ?window, ?compat⟩
    case two =>
      exact holds_le gDefs (F + 44000) c _ _ 2 (TR.pr i) (evalF_lit_any _ _ _ _) hpi h2
    case width =>
      exact holds_lt gDefs (F + 44000) c _ _ (TR.pr i - 1) (2 ^ 21)
        (valN_sub _ _ _ _ _ _ 1 hpi (evalF_lit_any _ _ _ _) (by omega))
        (valN_pow _ _ _ _ _ 2 21 (evalF_lit_any _ _ _ _) (vcl _)) hlt
    case cap =>
      exact holds_le gDefs (F + 44000) c _ _ (TR.pr i) (2 ^ 21) hpi
        (valN_pow _ _ _ _ _ 2 21 (evalF_lit_any _ _ _ _) (vell _)) hle
    case pmod =>
      refine holds_eq gDefs (F + 44000) c _ _ (TR.pr i) (TR.pr i) ?_ hpi rfl
      rw [hidx "Pmod"]; exact pa_Pmod i
    case pm1 =>
      refine holds_eq gDefs (F + 44000) c _ _ (TR.pr i - 1) (TR.pr i - 1) ?_
        (valN_sub _ _ _ _ _ _ 1 hpi (evalF_lit_any _ _ _ _) (by omega)) rfl
      rw [hidx "Pm1"]; exact pa_Pm1 i
    case fermat =>
      apply holds_eq gDefs (F + 44000) c _ _ (TR.gr i ^ (TR.pr i - 1) % TR.pr i) 1 ?_
        (evalF_lit_any _ _ _ _) (fermat_at i hi')
      exact powMod_app_value (F + 43999) c _ _ _ (TR.gr i) (TR.pr i - 1) (TR.pr i) hgi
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
      have vD' (f : Nat) : SExpr.evalF gDefs f c' (.var "D") = ((32 : Nat) : ℂ) :=
        valN_var _ _ _ _ _ ((lv' "D" (by decide)).trans ((lv "D" (by decide)).trans pv_D))
      have vcl' (f : Nat) : SExpr.evalF gDefs f c' (.var "cl") = ((21 : Nat) : ℂ) :=
        valN_var _ _ _ _ _ ((lv' "cl" (by decide)).trans ((lv "cl" (by decide)).trans pv_cl))
      have hp' : SExpr.evalF gDefs (2 * (32 - 21) + (F + 43972) + 5) c'
          (.sub (.app "pAt" [.var "i"]) (.lit 1)) = ((TR.pr i - 1 : Nat) : ℂ) := by
        have h := pAt_app_value (F + 43997) c' (.var "i") i (vi' _) TR.pr hTc.1
        rw [show F + 43997 + 2 = 2 * (32 - 21) + (F + 43972) + 5 by omega] at h
        exact valN_sub _ _ _ _ _ _ 1 h (evalF_lit_any _ _ _ _) (by omega)
      have hloop := Loop2LoopValue.gPyLoop2_value (F + 43972) c' (.var "D") (.var "cl")
        (.sub (.app "pAt" [.var "i"]) (.lit 1)) (.var "x0") 32 21 (TR.pr i - 1) x0
        (vD' _) (vcl' _) hp' (vx _) (by norm_num)
      rw [show 2 * (32 - 21) + (F + 43972) + 6 = F + 44000 by omega] at hloop
      apply holds_lt gDefs (F + 44000) c' _ _ _ (2 ^ 21) (valN_mod _ _ _ _ _ _ (2 ^ 21) hloop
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
      have h := HoarePrimeLoopCompatibility.source_compatibility (F + 43941) c' 32 21 3 7 7 i x0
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
    have hi' : i < 21696 := by simpa only [evalF_var_any, pv_P, toN_natCast] using hi
    set c := (pctx.withVar "i" (i : ℂ)).withVar "y" (y : ℂ) with hc
    have lv (s : String) (h1 : s ≠ "i") (h2 : s ≠ "y") : c.lookupVar s = pctx.lookupVar s :=
      (lv_withVar_ne _ s "y" _ h2).trans (lv_withVar_ne pctx s "i" _ h1)
    have vi (f : Nat) : SExpr.evalF gDefs f c (.var "i") = (i : ℂ) := by
      rw [evalF_var_any]
      exact (lv_withVar_ne _ "i" "y" _ (by decide)).trans (lookupVar_withVar_shadows _ _ _)
    have vy (f : Nat) : SExpr.evalF gDefs f c (.var "y") = (y : ℂ) := by
      rw [evalF_var_any]; exact lookupVar_withVar_shadows _ _ _
    rw [gAdmDefs_is_gDefs]
    obtain ⟨G, hG⟩ : ∃ G, F + 44000 = G + 2 * (i + 1) + 214 + 6 + 10 :=
      ⟨F + 44000 - (2 * (i + 1) + 230), by omega⟩
    rw [hG]
    have hTc : TR.At c := tables_at
    have hl := HoareDlogAfter.dlogAfter_app_value (i + 1) G c
      (.add (.var "i") (.lit 1)) (.var "y") 21696 1152 32 6 214 y TR hTc
      ((lv "P" (by decide) (by decide)).trans pv_P)
      ((lv "mx" (by decide) (by decide)).trans pv_mx)
      ((lv "D" (by decide) (by decide)).trans pv_D)
      ((lv "w1" (by decide) (by decide)).trans pv_w1)
      ((lv "W1" (by decide) (by decide)).trans pv_W1)
      (evalF_add_nat _ _ _ _ _ i 1 (vi _) (evalF_lit_any _ _ _ _)) (vy _)
    have hbound := HoareDlogBounds.current_sum_lt TR 214 6 y 21696 214 i 32 21
      (by norm_num) (pr_one_lt hi')
      (fun k hk a ha => (dw_law i k a hi' hk (by simpa using ha)).1)
    have hpi : SExpr.evalF gDefs (G + 2 * (i + 1) + 214 + 6 + 10) c
        (.app "pAt" [.var "i"]) = ((TR.pr i : Nat) : ℂ) := by
      rw [show G + 2 * (i + 1) + 214 + 6 + 10 = (G + 2 * i + 230) + 2 by omega]
      exact pAt_app_value (G + 2 * i + 230) c (.var "i") i (vi _) TR.pr hTc.1
    have hr : SExpr.evalF gDefs (G + 2 * (i + 1) + 214 + 6 + 10) c
        (.mul (.sub (.app "pAt" [.var "i"]) (.lit 1))
          (.pow (.lit 2) (.sub (.var "D") (.var "cl"))))
        = (((TR.pr i - 1) * 2 ^ (32 - 21) : Nat) : ℂ) :=
      evalF_mul_nat _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ 1 hpi (evalF_lit_any _ _ _ _) (by have := pr_one_lt hi'; omega))
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
          (valN_sub _ _ _ _ _ 32 21
            (valN_var _ _ _ _ _ ((lv "D" (by decide) (by decide)).trans pv_D))
            (valN_var _ _ _ _ _ ((lv "cl" (by decide) (by decide)).trans pv_cl))
            (by norm_num)))
    apply holds_lt gDefs _ c _ _ _ _ hl hr
    calc _ ≤ HoareDlogTelescoping.weightedWindows 214 6 y
            (HoareDlogValues.dPrevN TR 21696 214 6 (i + 1)) :=
          Nat.mod_le _ _
      _ = _ := HoareDlogTelescoping.previous_succ TR 214 21696 214 6 i y
      _ < _ := hbound
  case dlogZ =>
    intro y hy
    set c := pctx.withVar "y" (y : ℂ) with hc
    have lv (s : String) (h2 : s ≠ "y") : c.lookupVar s = pctx.lookupVar s :=
      lv_withVar_ne pctx s "y" _ h2
    have vy (f : Nat) : SExpr.evalF gDefs f c (.var "y") = (y : ℂ) := by
      rw [evalF_var_any]; exact lookupVar_withVar_shadows _ _ _
    rw [gAdmDefs_is_gDefs]
    rw [show F + 44000 = (F + 376) + 2 * (21696 + 1) + 214 + 6 + 10 by omega]
    have hz := HoareDlogAfter.dlogAfter_tail_zero (F + 376) c
      (.add (.var "P") (.lit 1)) (.var "y") 21696 1152 32 6 214 y TR tables_at
      ((lv "P" (by decide)).trans pv_P)
      ((lv "mx" (by decide)).trans pv_mx)
      ((lv "D" (by decide)).trans pv_D)
      ((lv "w1" (by decide)).trans pv_w1)
      ((lv "W1" (by decide)).trans pv_W1)
      (evalF_add_nat _ _ _ _ _ 21696 1
        (valN_var _ _ _ _ _ ((lv "P" (by decide)).trans pv_P)) (evalF_lit_any _ _ _ _))
      (vy _)
    exact holds_eq gDefs _ c _ _ 0 0 (by rw [hz]; simp) (evalF_lit_any _ _ _ _) rfl
  case dwBound =>
    intro i hi j hj a ha
    obtain ⟨hi', hj', ha'⟩ := point_entry_range F i j a hi hj ha
    change SProp'.holds gDefs ((F + 43997) + 3) _ entryBound
    exact (entryBound_iff (F + 43997) _ TR i j a _ _ _ _ _ _ _ (point_entry i j a)
      (pr_one_lt hi')).mpr (dw_law i j a hi' hj' ha').1
  case dwLaw =>
    intro i hi j hj a ha
    obtain ⟨hi', hj', ha'⟩ := point_entry_range F i j a hi hj ha
    change SProp'.holds gDefs ((F + 43996) + 4) _ entryLaw
    exact (entryLaw_iff (F + 43996) _ TR i j a _ _ _ _ _ _ _ (point_entry i j a)
      (pr_one_lt hi') N_gt_one).mpr (dw_law i j a hi' hj' ha').2
  all_goals norm_num [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any, evalF_add_any,
    evalF_sub_any, evalF_mul_any, evalF_pow_any, evalF_fdiv_any, toI, fdiv52, fdiv62]

/-- the paper-point context carries the certified instance tables
(`HoareDlogTables.Tables`, `⟨primes, gens, dwT⟩`), as `EndToEnd`/`PrintedSpec` consume. -/
theorem paper_point_tables : TR.At pctx := tables_at

/-- the tables are the certificates' lists and the window logarithm table, entry by entry -/
theorem paper_point_tables_are_the_certificates :
    TR = ⟨fun n => FormalRV.Shor.Witness.RSA2048Residue.primes.getD n 0,
      fun n => FormalRV.Shor.Witness.RSA2048Residue.gens.getD n 0,
      FormalRV.Shor.Witness.RSA2048Residue.dwT⟩ := rfl

#verify_clean modN_value
#verify_clean baseH_value
#verify_clean ehLogD_value
#verify_clean dw_law
#verify_clean resProd_point
#verify_clean PaperPointAccumulator.paper_point_crtUnits
#verify_clean paper_point_satisfies_parsed_requires
#verify_clean paper_point_tables
#verify_clean paper_point_tables_are_the_certificates

end FormalRV.Audit.Gidney2025.PaperPointRequires
