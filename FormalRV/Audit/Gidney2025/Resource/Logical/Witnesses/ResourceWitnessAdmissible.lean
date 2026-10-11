/-
A concrete admissible context for the actual parsed Gidney2025 top specification.
The parsed check is authoritative; the former hand-transcribed arithmetic mirror
was removed because it did not change when the source requirements changed.
Run scripts/build/build_hoare.py after changing .prog files to refresh source bindings.

2026-09-30: the witness moved to `cl = 18` (`W3a*w3 ≤ cl` is now required), disjoint table
regions (`offL3c = 1024`, `offL4 = 7168`), and constructed tables (`WitnessTablesAt`), because
the `requires` now carries the table laws, the Fermat/window/compatibility clauses and the
`dlogAfter` bounds. The point and the fuel (`F + 400`) are in `WitnessPoint`.

2026-10-10 (finding S2, 64 conjuncts): the instance is data of the context. The witness instance
is the 40-bit fixture with all six of its primes (`WitnessPoint.admParams`, `admArrs`,
`admTables`): the two window-table clauses `dwAt(w1, i, j, a) < pAt(i) - 1` and
`powMod(gpAt(i), dwAt(w1, i, j, a), pAt(i)) = winProd(w1, mx, j, a) % pAt(i)` are checked at the
stored logarithms (`dwW_law`); `trunc = Mtrunc(modN, shT) = modN // 2^shT = 730295`;
`modN^W1 ≤ resProd(P)` and `2^f * bmodAbs(resProd(P), modN) < modN` at the product of the six
primes (`resProd_value`, `L mod modN = 27501`); and `baseG^ehLogD * baseH ≡ 1 (mod modN)` at
`baseH = 478606674682`.
-/
import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.WitnessTablesAt
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTables
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeLoopCompatibility
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogAfter
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogBounds
import FormalRV.Shor.EkeraHastad.SourceEvent
import Mathlib.Tactic.NormNum.PowMod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000

namespace FormalRV.Audit.Gidney2025.ResourceWitnessAdmissible

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.Audit.Gidney2025.WitnessPoint
open FormalRV.Audit.Gidney2025.WitnessTablesAt (tanfW tbarW leaf57_holds leaf58_holds)
open FormalRV.Audit.Gidney2025.HoarePrimeArithmetic (gpAtN gpAt_app_value powMod_app_value
  prime_table_facts prime_unit_power)
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables EntryCtx entryBound entryLaw
  entryBound_iff entryLaw_iff)
open FormalRV.Shor.Witness (winProd)

/-! ## §1 THE SPEC, RE-READ FROM THE FILE, WELDED TO THE ONE THE COLUMN IS PRICED AGAINST

`WitnessPoint` re-parses `Gidney2025.prog` (`gAdmDefs`, `gAdmTopReq`); these `rfl`s weld the
fresh parse to `ResourceProof`'s constants, so a stale olean fails here. -/

/-- ★★ THE WELD.  The spec this file evaluates IS the spec the column is priced against. -/
theorem gAdmTopReq_is_gTopReq : gAdmTopReq = gTopReq := rfl

/-- ★★ …and the `define` table too. -/
theorem gAdmDefs_is_gDefs : gAdmDefs = gDefs := rfl

/-! ## §2 HOW MANY CONJUNCTS THERE ARE, AND WHAT IS NOT AMONG THEM

⚠ THE COUNT IS A GUARD, NOT DECORATION.  The number also appears in `ResourceProof.lean` §33f's
docstring and in the prober's verdict line, and in both places it is PROSE.  Here it is the parse
-- which is why THIS line, and only this line, went red when the `.prog` gained four clauses
(55 on 2026-09-20; 59 after the 2026-09-30 table-law and requires-propagation edits; 60 after the
2026-10-01 generalization appended `1 ≤ Mtrunc(modN, shT)`; 64 after the 2026-10-10 repair of
finding S2 appended `trunc = Mtrunc(modN, shT)`, the two conditions on `resProd(P)` and the
relation of the two bases). -/

/-- leaves of the `∧` spine of a parsed proposition. -/
def andLeaves : SProp' → Nat
  | .and l r => andLeaves l + andLeaves r
  | _        => 1

/-- The actual number of conjuncts is a source-change regression pin. -/
theorem gidney2025_requires_conjunct_count : andLeaves gAdmTopReq.requires = 64 := rfl

mutual
/-- does a name occur as a variable / array / `define` head anywhere in an expression? -/
def sMentions (s : String) : SExpr → Bool
  | .var t          => t == s
  | .lit _          => false
  | .neg a          => sMentions s a
  | .add a b        => sMentions s a || sMentions s b
  | .sub a b        => sMentions s a || sMentions s b
  | .mul a b        => sMentions s a || sMentions s b
  | .div a b        => sMentions s a || sMentions s b
  | .fdiv a b       => sMentions s a || sMentions s b
  | .mod a b        => sMentions s a || sMentions s b
  | .pow a b        => sMentions s a || sMentions s b
  | .shr a b        => sMentions s a || sMentions s b
  | .max a b        => sMentions s a || sMentions s b
  | .min a b        => sMentions s a || sMentions s b
  | .xor a b        => sMentions s a || sMentions s b
  | .sum _ bd bo    => sMentions s bd || sMentions s bo
  | .prod _ bd bo   => sMentions s bd || sMentions s bo
  | .sqrt a         => sMentions s a
  | .log2 a         => sMentions s a
  | .exp a          => sMentions s a
  | .sin a          => sMentions s a
  | .cos a          => sMentions s a
  | .pi             => false
  | .isqrt a        => sMentions s a
  | .ilog2 a        => sMentions s a
  | .floorE a       => sMentions s a
  | .omega k n      => sMentions s k || sMentions s n
  | .iota           => false
  | .idx nm i       => nm == s || sMentions s i
  | .amp nm i       => nm == s || sMentions s i
  | .app f as       => f == s || sMentionsL s as
  | .appFun f as x  => f == s || sMentionsL s as || sMentions s x
  | .bandRead _ lo hi st => sMentions s lo || sMentions s hi || sMentions s st
  | .iteCmp _ l r a b    =>
      sMentions s l || sMentions s r || sMentions s a || sMentions s b

/-- the list arm — spelled out rather than `as.any`, for the reason `SExpr.subst`'s own docstring
    gives: inside a lambda the termination checker cannot see that the elements come from `as`. -/
def sMentionsL (s : String) : List SExpr → Bool
  | []      => false
  | a :: as => sMentions s a || sMentionsL s as
end

/-- …and in a proposition. -/
def pMentions (s : String) : SProp' → Bool
  | .tt | .ff       => false
  | .cmp _ l r      => sMentions s l || sMentions s r
  | .not p          => pMentions s p
  | .and l r        => pMentions s l || pMentions s r
  | .or l r         => pMentions s l || pMentions s r
  | .imp l r        => pMentions s l || pMentions s r
  | .iff l r        => pMentions s l || pMentions s r
  | .allLt _ bd bo  => sMentions s bd || pMentions s bo
  | .exLt _ bd bo   => sMentions s bd || pMentions s bo
  | .allAmp _ bo    => pMentions s bo

/-- The repaired top row names both circuit arrays and their defining prime values. -/
theorem gidney2025_requires_names_the_prime_arrays :
    pMentions "Pmod" gAdmTopReq.requires = true
      ∧ pMentions "Pm1" gAdmTopReq.requires = true
      ∧ pMentions "pAt" gAdmTopReq.requires = true := ⟨rfl, rfl, rfl⟩

/-- ★ …and the CONTROL that says the detector has teeth.  Without this the theorem above is
    satisfied just as well by a `pMentions` that returns `false` for everything. -/
theorem gidney2025_mentions_detector_has_teeth :
    pMentions "cl" gAdmTopReq.requires = true
      ∧ pMentions "cb" gAdmTopReq.requires = true
      ∧ pMentions "Mtrunc" gAdmTopReq.requires = true
      ∧ pMentions "ehLogD" gAdmTopReq.requires = true
      ∧ pMentions "notAName" gAdmTopReq.requires = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## §3 THE CONJUNCTS OTHER THAN THE TABLE LAWS -/

theorem valNapp2 (de : DefEnv) (fu : Nat) (c : Ctx) (nm p1 p2 : String) (bd : SExpr)
    (a1 a2 : SExpr) (x1 x2 r : Nat)
    (hd : de.find? (fun p => p.1 == nm)
            = some (nm, { params := [p1, p2], second := [], body := bd }))
    (h1 : SExpr.evalF de fu c a1 = ((x1 : Nat) : ℂ))
    (h2 : SExpr.evalF de fu c a2 = ((x2 : Nat) : ℂ))
    (hb : SExpr.evalF de fu
            { c with vars := [(p1, ((x1 : Nat) : ℂ)), (p2, ((x2 : Nat) : ℂ))] ++ c.vars } bd
          = ((r : Nat) : ℂ)) :
    SExpr.evalF de (fu + 1) c (SExpr.app nm [a1, a2]) = ((r : Nat) : ℂ) := by
  simp only [SExpr.evalF, hd, List.map_cons, List.map_nil, h1, h2, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  exact hb

theorem mtruncDefn :
    gAdmDefs.find? (fun p => p.1 == "Mtrunc")
      = some ("Mtrunc", { params := ["nMod", "tSh"], second := [],
                          body := SExpr.fdiv (SExpr.var "nMod")
                                    (SExpr.pow (SExpr.lit 2) (SExpr.var "tSh")) }) := rfl

theorem mtruncVal (tanf tbar : Nat → Nat) (F : Nat) :
    SExpr.evalF gAdmDefs (F + 400) (admCtx tanf tbar)
      (SExpr.app "Mtrunc" [SExpr.var "modN", SExpr.var "shT"]) = ((730295 : Nat) : ℂ) := by
  refine valNapp2 gAdmDefs (F + 399) _ "Mtrunc" "nMod" "tSh" _ _ _ 765770679491 20 730295
    mtruncDefn (valN_var _ _ _ _ _ (adm_modN tanf tbar))
    (valN_var _ _ _ _ _ (adm_shT tanf tbar)) ?_
  have h := valN_fdiv gAdmDefs (F + 399)
    { admCtx tanf tbar with vars := [("nMod", ((765770679491 : Nat) : ℂ)),
      ("tSh", ((20 : Nat) : ℂ))] ++ (admCtx tanf tbar).vars } (SExpr.var "nMod")
    (SExpr.pow (SExpr.lit 2) (SExpr.var "tSh")) 765770679491 (2 ^ 20)
    (valN_var _ _ _ _ _ rfl)
    (valN_pow _ _ _ _ _ 2 20 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))
    (by norm_num)
  rw [h]; norm_num

/-- `a^b % m = r` from the same equation in `ZMod m` (decided by `reduce_mod_char`) -/
theorem powmod_of_zmod {a b m r : Nat} (hr : r < m) (h : ((a : ZMod m) ^ b) = (r : ZMod m)) :
    a ^ b % m = r := by
  have h' := (ZMod.natCast_eq_natCast_iff' (a ^ b) r m).mp (by push_cast; exact h)
  rwa [Nat.mod_eq_of_lt hr] at h'

/-- the window products `winProd(w1, mx, j, a)` of the fixture, at `j*4 + a` -/
private def wpW (n : Nat) : Nat := [1, 2, 4, 8, 1, 16, 478606674682, 2].getD n 0

/-- the fixture's window products, evaluated (`baseG = 2`, `baseH = 478606674682`,
`modN = 765770679491`, `w1 = 2`, `mx = 3`, `m = 4`) -/
private theorem winProdW (j a : Nat) (hj : j < 2) (ha : a < 4) :
    winProd 2 478606674682 765770679491 2 3 4 j a = wpW (j * 4 + a) := by
  interval_cases j <;> interval_cases a <;> decide

/-- ★ the stored window logarithms `DLW[(i*W1 + j)*2^w1 + a] = dwW ((i*2 + j)*2^2 + a)` at the
witness primes satisfy the two parsed table clauses: below `pAt(i) - 1`, and `gpAt(i)^e` is the
window product `winProd(w1, mx, j, a)` modulo `pAt(i)`. -/
theorem dwW_law (i j a : Nat) (hi : i < 6) (hj : j < 2) (ha : a < 4) :
    dwW ((i * 2 + j) * 2 ^ 2 + a) < pAtN i - 1 ∧
      gpAtN i ^ dwW ((i * 2 + j) * 2 ^ 2 + a) % pAtN i =
        winProd 2 478606674682 765770679491 2 3 4 j a % pAtN i := by
  rw [winProdW j a hj ha]
  interval_cases i <;> interval_cases j <;> interval_cases a <;>
    norm_num [dwW, wpW, pAtN, HoarePrimeArithmetic.gpAtN] <;>
    (apply powmod_of_zmod (by norm_num); try push_cast; reduce_mod_char)

/-- the residue-system modulus of the witness: the product of the six fixture primes -/
theorem resProd_value :
    HoareContributionValues.resProdN admTables 6 = 14133829451403530443738076891 := by
  simp [HoareContributionValues.resProdN, Finset.prod_range_succ, admTables, pAtN]

/-- the context of one window-table entry at the witness -/
theorem adm_entry (tanf tbar : Nat → Nat) (i j a : Nat) :
    EntryCtx ((((admCtx tanf tbar).withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).withVar "a" (a : ℂ))
      admTables i j a 2 2 3 4 2 478606674682 765770679491 where
  tab := adm_tables tanf tbar
  i := by simp [Ctx.withVar, Ctx.lookupVar]
  j := by simp [Ctx.withVar, Ctx.lookupVar]
  a := by simp [Ctx.withVar, Ctx.lookupVar]
  W1 := rfl
  w1 := rfl
  mx := rfl
  m := rfl
  baseG := rfl
  baseH := rfl
  modN := rfl

/-- the binders of a window-table clause at the witness: `i < P`, `j < W1`, `a < 2^w1` -/
theorem adm_entry_range (tanf tbar : Nat → Nat) (F i j a : Nat)
    (hi : i < toN (SExpr.evalF gAdmDefs (F + 400) (admCtx tanf tbar) (.var "P")))
    (hj : j < toN (SExpr.evalF gAdmDefs (F + 400) ((admCtx tanf tbar).withVar "i" (i : ℂ))
      (.var "W1")))
    (ha : a < toN (SExpr.evalF gAdmDefs (F + 400)
      (((admCtx tanf tbar).withVar "i" (i : ℂ)).withVar "j" (j : ℂ))
      (.pow (.lit 2) (.var "w1")))) : i < 6 ∧ j < 2 ∧ a < 4 := by
  have hW1 : ((admCtx tanf tbar).withVar "i" (i : ℂ)).lookupVar "W1" = ((2 : Nat) : ℂ) := rfl
  have hw1 : (((admCtx tanf tbar).withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).lookupVar "w1" =
      ((2 : Nat) : ℂ) := rfl
  rw [valN_toN (valN_pow _ _ _ _ _ 2 2 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw1))] at ha
  exact ⟨by simpa only [evalF_var_any, adm_P, toN_natCast] using hi,
    by simpa only [evalF_var_any, hW1, toN_natCast] using hj, by simpa using ha⟩

/-- ★★ Every conjunct of the parsed top `requires` except the two table laws holds at the
witness, for any tables and every fuel above 400. -/
theorem adm_of_tables (tanf tbar : Nat → Nat) (F : Nat)
    (h57 : SProp'.holds gAdmDefs (F + 400) (admCtx tanf tbar) (leaf 57))
    (h58 : SProp'.holds gAdmDefs (F + 400) (admCtx tanf tbar) (leaf 58)) :
    SProp'.holds gAdmDefs (F + 400) (admCtx tanf tbar) gAdmTopReq.requires := by
  refine ⟨
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?primeArrays, ?dlogB, ?dlogZ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?dwBound, ?dwLaw, ?t57, ?t58, ?mpos, ?tpin, ?lbound, ?delta, ?hrel⟩
  case t57 => exact h57
  case t58 => exact h58
  case mpos =>
    exact holds_le gAdmDefs (F + 400) (admCtx tanf tbar) _ _ 1 730295 (valN_lit _ _ _ _)
      (mtruncVal tanf tbar F) (by norm_num)
  case tpin =>
    exact holds_eq gAdmDefs (F + 400) (admCtx tanf tbar) _ _ 730295 730295
      (valN_var _ _ _ _ _ (adm_trunc tanf tbar)) (mtruncVal tanf tbar F) rfl
  case lbound =>
    rw [gAdmDefs_is_gDefs]
    refine holds_le gDefs (F + 400) (admCtx tanf tbar) _ _ (765770679491 ^ 2) _
      (valN_pow _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (adm_modN tanf tbar))
        (valN_var _ _ _ _ _ (adm_W1 tanf tbar)))
      (HoareContributionValues.resProd_app_value (F + 397) _ (.var "P") 6 admTables
        (adm_tables tanf tbar) (valN_var _ _ _ _ _ (adm_P tanf tbar))) ?_
    rw [resProd_value]; norm_num
  case delta =>
    rw [gAdmDefs_is_gDefs]
    have hd : gDefs.find? (fun p => p.1 == "bmodAbs") =
        some ("bmodAbs", ⟨["u", "nMod"], [],
          FormalRV.Shor.EkeraHastad.SourceEvent.bmodAbsBody "u" "nMod"⟩) := rfl
    have hres := HoareContributionValues.resProd_app_value (F + 396) (admCtx tanf tbar)
      (.var "P") 6 admTables (adm_tables tanf tbar) (valN_var _ _ _ _ _ (adm_P tanf tbar))
    rw [resProd_value] at hres
    have hb : SExpr.evalF gDefs (F + 400) (admCtx tanf tbar)
        (.app "bmodAbs" [.app "resProd" [.var "P"], .var "modN"]) = ((27501 : Nat) : ℂ) := by
      rw [FormalRV.Shor.EkeraHastad.SourceEvent.evalF_bmodAbs gDefs (F + 399) (admCtx tanf tbar)
        "u" "nMod" (by decide) _ _ 14133829451403530443738076891 765770679491 (by norm_num) hd
        hres (valN_var _ _ _ _ _ (adm_modN tanf tbar)),
        ← FormalRV.Shor.EkeraHastad.SourceEvent.bmodAbs_nat_eq_abs_cresid _ _ (by norm_num)]
      norm_num
    exact holds_lt gDefs (F + 400) (admCtx tanf tbar) _ _ (2 ^ 24 * 27501) 765770679491
      (valN_mul _ _ _ _ _ _ _
        (valN_pow _ _ _ _ _ 2 24 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (adm_f tanf tbar))) hb)
      (valN_var _ _ _ _ _ (adm_modN tanf tbar)) (by norm_num)
  case hrel =>
    rw [gAdmDefs_is_gDefs]
    exact holds_eq gDefs (F + 400) (admCtx tanf tbar) _ _
      (2 ^ 3 % 765770679491 * 478606674682 % 765770679491) 1
      (valN_mod _ _ _ _ _ _ _
        (valN_mul _ _ _ _ _ _ _
          (powMod_app_value (F + 399) (admCtx tanf tbar) _ _ _ 2 3 765770679491
            (valN_var _ _ _ _ _ (adm_baseG tanf tbar)) (valN_var _ _ _ _ _ (adm_ehLogD tanf tbar))
            (valN_var _ _ _ _ _ (adm_modN tanf tbar)) (by norm_num))
          (valN_var _ _ _ _ _ (adm_baseH tanf tbar)))
        (valN_var _ _ _ _ _ (adm_modN tanf tbar)) (by norm_num))
      (valN_lit _ _ _ _) (by norm_num)
  case primeArrays =>
    intro i hi
    have hi' : i < 6 := by
      simpa only [evalF_var_any, adm_P, toN_natCast] using hi
    set c := (admCtx tanf tbar).withVar "i" (i : ℂ) with hc
    have lv (s : String) (hs : s ≠ "i") : c.lookupVar s = (admCtx tanf tbar).lookupVar s := by
      simp [hc, Ctx.withVar, Ctx.lookupVar, Ne.symm hs]
    have vi (f : Nat) : SExpr.evalF gDefs f c (.var "i") = (i : ℂ) := by
      simp [hc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have hTc : admTables.At c := adm_tables tanf tbar
    have hpi : SExpr.evalF gDefs (F + 400) c (.app "pAt" [.var "i"]) = (pAtN i : ℂ) :=
      pAt_app_value (F + 398) c (.var "i") i (vi _) pAtN hTc.1
    have hgi : SExpr.evalF gDefs (F + 399) c (.app "gpAt" [.var "i"]) = (gpAtN i : ℂ) :=
      gpAt_app_value (F + 397) c (.var "i") i (vi _) gpAtN hTc.2.1
    have hpi' : SExpr.evalF gDefs (F + 399) c (.app "pAt" [.var "i"]) = (pAtN i : ℂ) :=
      pAt_app_value (F + 397) c (.var "i") i (vi _) pAtN hTc.1
    have hp1 : 1 < pAtN i := (prime_table_facts i).1.one_lt
    have hpsmall : pAtN i ≤ 65536 := by interval_cases i <;> norm_num [pAtN]
    have vD (f : Nat) : SExpr.evalF gDefs f c (.var "D") = ((21 : Nat) : ℂ) :=
      valN_var _ _ _ _ _ ((lv "D" (by decide)).trans (adm_D tanf tbar))
    have vcl (f : Nat) : SExpr.evalF gDefs f c (.var "cl") = ((18 : Nat) : ℂ) :=
      valN_var _ _ _ _ _ ((lv "cl" (by decide)).trans (adm_cl tanf tbar))
    have vbound : SExpr.evalF gDefs (F + 400) c
        (.mul (.sub (.app "pAt" [.var "i"]) (.lit 1))
          (.pow (.lit 2) (.sub (.var "D") (.var "cl"))))
        = (((pAtN i - 1) * 2 ^ (21 - 18) : Nat) : ℂ) :=
      valN_mul _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ 1 hpi (valN_lit _ _ _ _) (by omega))
        (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _)
          (valN_sub _ _ _ _ _ 21 18 (vD _) (vcl _) (by norm_num)))
    have la (s : String) (j : Nat) : c.lookupArr s j = (admCtx tanf tbar).lookupArr s j := rfl
    have hci : c.lookupVar "i" = (i : ℂ) := by simp [hc, Ctx.withVar, Ctx.lookupVar]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?fermat, ?window, ?compat⟩
    case fermat =>
      apply holds_eq gDefs (F + 400) c _ _ (gpAtN i ^ (pAtN i - 1) % pAtN i) 1 ?_
        (valN_lit _ _ _ _) (prime_unit_power i)
      exact powMod_app_value (F + 399) c _ _ _ (gpAtN i) (pAtN i - 1) (pAtN i) hgi
        (valN_sub _ _ _ _ _ _ 1 hpi' (valN_lit _ _ _ _) (by omega)) hpi' hp1
    case window =>
      intro x0 hx0
      rw [gAdmDefs_is_gDefs, vbound, toN_natCast] at hx0
      set c' := c.withVar "x0" (x0 : ℂ) with hc'
      have lv' (s : String) (hs : s ≠ "x0") : c'.lookupVar s = c.lookupVar s := by
        simp [hc', Ctx.withVar, Ctx.lookupVar, Ne.symm hs]
      have vi' (f : Nat) : SExpr.evalF gDefs f c' (.var "i") = (i : ℂ) := by
        rw [evalF_var_any, lv' "i" (by decide)]; rw [← evalF_var_any gDefs f]; exact vi f
      have vx (f : Nat) : SExpr.evalF gDefs f c' (.var "x0") = (x0 : ℂ) := by
        simp [hc', evalF_var_any, Ctx.withVar, Ctx.lookupVar]
      have vD' (f : Nat) : SExpr.evalF gDefs f c' (.var "D") = ((21 : Nat) : ℂ) :=
        valN_var _ _ _ _ _ ((lv' "D" (by decide)).trans
          ((lv "D" (by decide)).trans (adm_D tanf tbar)))
      have vcl' (f : Nat) : SExpr.evalF gDefs f c' (.var "cl") = ((18 : Nat) : ℂ) :=
        valN_var _ _ _ _ _ ((lv' "cl" (by decide)).trans
          ((lv "cl" (by decide)).trans (adm_cl tanf tbar)))
      have hp' : SExpr.evalF gDefs (2 * (21 - 18) + (F + 388) + 5) c'
          (.sub (.app "pAt" [.var "i"]) (.lit 1)) = ((pAtN i - 1 : Nat) : ℂ) := by
        have h := pAt_app_value (F + 397) c' (.var "i") i (vi' _) pAtN hTc.1
        rw [show F + 397 + 2 = 2 * (21 - 18) + (F + 388) + 5 by omega] at h
        exact valN_sub _ _ _ _ _ _ 1 h (valN_lit _ _ _ _) (by omega)
      have hloop := Loop2LoopValue.gPyLoop2_value (F + 388) c' (.var "D") (.var "cl")
        (.sub (.app "pAt" [.var "i"]) (.lit 1)) (.var "x0") 21 18 (pAtN i - 1) x0
        (vD' _) (vcl' _) hp' (vx _) (by norm_num)
      rw [show 2 * (21 - 18) + (F + 388) + 6 = F + 400 by omega] at hloop
      rw [gAdmDefs_is_gDefs]
      apply holds_lt gDefs (F + 400) c' _ _ _ (2 ^ 18) (valN_mod _ _ _ _ _ _ (2 ^ 18) hloop
        (valN_pow _ _ _ _ _ 2 18 (valN_lit _ _ _ _) (vcl' _)) (by positivity))
      · exact valN_pow _ _ _ _ _ 2 18 (valN_lit _ _ _ _)
          (valN_mul _ _ _ _ _ 9 2
            (valN_var _ _ _ _ _ ((lv' "W3a" (by decide)).trans
              ((lv "W3a" (by decide)).trans (adm_W3a tanf tbar))))
            (valN_var _ _ _ _ _ ((lv' "w3" (by decide)).trans
              ((lv "w3" (by decide)).trans (adm_w3 tanf tbar)))))
      · exact Nat.mod_lt _ (by positivity)
    case compat =>
      intro x0 hx0
      rw [gAdmDefs_is_gDefs, vbound, toN_natCast] at hx0
      set c' := c.withVar "x0" (x0 : ℂ) with hc'
      have lv' (s : String) (hs : s ≠ "x0") (hs' : s ≠ "i") :
          c'.lookupVar s = (admCtx tanf tbar).lookupVar s := by
        rw [← lv s hs']
        simp [hc', Ctx.withVar, Ctx.lookupVar, Ne.symm hs]
      have h := HoarePrimeLoopCompatibility.source_compatibility (F + 352) c' 21 18 2 9 8 i x0
        ((lv' "D" (by decide) (by decide)).trans (adm_D tanf tbar))
        ((lv' "cl" (by decide) (by decide)).trans (adm_cl tanf tbar))
        ((lv' "w3" (by decide) (by decide)).trans (adm_w3 tanf tbar))
        ((lv' "W3a" (by decide) (by decide)).trans (adm_W3a tanf tbar))
        ((lv' "W3b" (by decide) (by decide)).trans (adm_W3b tanf tbar))
        (by simp [hc', hc, Ctx.withVar, Ctx.lookupVar])
        (by simp [hc', Ctx.withVar, Ctx.lookupVar])
        admTables hTc hp1 (prime_unit_power i)
        (by norm_num) (by norm_num) (by norm_num) (show pAtN i - 1 < 2 ^ 18 by omega)
        (show pAtN i ≤ 2 ^ (8 * 2) by norm_num; omega) hx0
      rw [gAdmDefs_is_gDefs]
      exact h
    all_goals
      rw [gAdmDefs_is_gDefs]
      simp only [SProp'.holds, CmpOp.rel, hpi, evalF_sub_any, evalF_lit_any, evalF_var_any,
        evalF_pow_any, evalF_idx_any, hci, toN_natCast, la, adm_Pmod, adm_Pm1,
        lv "cl" (by decide), lv "ell" (by decide), adm_cl, adm_ell] <;>
      interval_cases i <;> norm_num [pAtN, toI]
  case dlogB =>
    intro i hi y _
    have hi' : i < 6 := by simpa only [evalF_var_any, adm_P, toN_natCast] using hi
    set c := ((admCtx tanf tbar).withVar "i" (i : ℂ)).withVar "y" (y : ℂ) with hc
    have lv (s : String) (h1 : s ≠ "i") (h2 : s ≠ "y") :
        c.lookupVar s = (admCtx tanf tbar).lookupVar s := by
      simp [hc, Ctx.withVar, Ctx.lookupVar, Ne.symm h1, Ne.symm h2]
    have vi (f : Nat) : SExpr.evalF gDefs f c (.var "i") = (i : ℂ) := by
      simp [hc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have vy (f : Nat) : SExpr.evalF gDefs f c (.var "y") = (y : ℂ) := by
      simp [hc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    obtain ⟨G, hG⟩ : ∃ G, F + 400 = G + 2 * (i + 1) + 2 + 2 + 10 :=
      ⟨F + 400 - (2 * (i + 1) + 14), by omega⟩
    rw [hG]
    have hTc : admTables.At c := adm_tables tanf tbar
    have hl := HoareDlogAfter.dlogAfter_app_value (i + 1) G c
      (.add (.var "i") (.lit 1)) (.var "y") 6 3 21 2 2 y admTables hTc
      ((lv "P" (by decide) (by decide)).trans (adm_P tanf tbar))
      ((lv "mx" (by decide) (by decide)).trans (adm_mx tanf tbar))
      ((lv "D" (by decide) (by decide)).trans (adm_D tanf tbar))
      ((lv "w1" (by decide) (by decide)).trans (adm_w1 tanf tbar))
      ((lv "W1" (by decide) (by decide)).trans (adm_W1 tanf tbar))
      (valN_add _ _ _ _ _ i 1 (vi _) (valN_lit _ _ _ _)) (vy _)
    have hbound := HoareDlogBounds.current_sum_lt admTables 2 2 y 6 2 i 21 18
      (by norm_num) (prime_table_facts i).1.one_lt
      (fun k hk a ha => (dwW_law i k a hi' hk (by simpa using ha)).1)
    have hpi : SExpr.evalF gDefs (G + 2 * (i + 1) + 2 + 2 + 10) c
        (.app "pAt" [.var "i"]) = (pAtN i : ℂ) := by
      rw [show G + 2 * (i + 1) + 2 + 2 + 10 = (G + 2 * i + 14) + 2 by omega]
      exact pAt_app_value (G + 2 * i + 14) c (.var "i") i (vi _) pAtN hTc.1
    have hr : SExpr.evalF gDefs (G + 2 * (i + 1) + 2 + 2 + 10) c
        (.mul (.sub (.app "pAt" [.var "i"]) (.lit 1))
          (.pow (.lit 2) (.sub (.var "D") (.var "cl"))))
        = (((pAtN i - 1) * 2 ^ (21 - 18) : Nat) : ℂ) :=
      valN_mul _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ 1 hpi (valN_lit _ _ _ _)
          (by have := (prime_table_facts i).1.one_lt; omega))
        (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _)
          (valN_sub _ _ _ _ _ 21 18
            (valN_var _ _ _ _ _ ((lv "D" (by decide) (by decide)).trans (adm_D tanf tbar)))
            (valN_var _ _ _ _ _ ((lv "cl" (by decide) (by decide)).trans (adm_cl tanf tbar)))
            (by norm_num)))
    apply holds_lt gDefs _ c _ _ _ _ hl hr
    calc _ ≤ HoareDlogTelescoping.weightedWindows 2 2 y
            (HoareDlogValues.dPrevN admTables 6 2 2 (i + 1)) :=
          Nat.mod_le _ _
      _ = _ := HoareDlogTelescoping.previous_succ admTables 2 6 2 2 i y
      _ < _ := hbound
  case dlogZ =>
    intro y hy
    set c := (admCtx tanf tbar).withVar "y" (y : ℂ) with hc
    have lv (s : String) (h2 : s ≠ "y") :
        c.lookupVar s = (admCtx tanf tbar).lookupVar s := by
      simp [hc, Ctx.withVar, Ctx.lookupVar, Ne.symm h2]
    have vy (f : Nat) : SExpr.evalF gDefs f c (.var "y") = (y : ℂ) := by
      simp [hc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    rw [show F + 400 = (F + 372) + 2 * (6 + 1) + 2 + 2 + 10 by omega]
    have hz := HoareDlogAfter.dlogAfter_tail_zero (F + 372) c
      (.add (.var "P") (.lit 1)) (.var "y") 6 3 21 2 2 y admTables (adm_tables tanf tbar)
      ((lv "P" (by decide)).trans (adm_P tanf tbar))
      ((lv "mx" (by decide)).trans (adm_mx tanf tbar))
      ((lv "D" (by decide)).trans (adm_D tanf tbar))
      ((lv "w1" (by decide)).trans (adm_w1 tanf tbar))
      ((lv "W1" (by decide)).trans (adm_W1 tanf tbar))
      (valN_add _ _ _ _ _ 6 1
        (valN_var _ _ _ _ _ ((lv "P" (by decide)).trans (adm_P tanf tbar))) (valN_lit _ _ _ _))
      (vy _)
    exact holds_eq gDefs _ c _ _ 0 0 (by rw [hz]; simp) (valN_lit _ _ _ _) rfl
  case dwBound =>
    intro i hi j hj a ha
    obtain ⟨hi', hj', ha'⟩ := adm_entry_range tanf tbar F i j a hi hj ha
    change SProp'.holds gDefs ((F + 397) + 3) _ entryBound
    exact (entryBound_iff (F + 397) _ admTables i j a _ _ _ _ _ _ _ (adm_entry tanf tbar i j a)
      (prime_table_facts i).1.one_lt).mpr (dwW_law i j a hi' hj' ha').1
  case dwLaw =>
    intro i hi j hj a ha
    obtain ⟨hi', hj', ha'⟩ := adm_entry_range tanf tbar F i j a hi hj ha
    change SProp'.holds gDefs ((F + 396) + 4) _ entryLaw
    exact (entryLaw_iff (F + 396) _ admTables i j a _ _ _ _ _ _ _ (adm_entry tanf tbar i j a)
      (prime_table_facts i).1.one_lt (by norm_num)).mpr (dwW_law i j a hi' hj' ha').2
  all_goals norm_num [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any, evalF_add_any,
    evalF_sub_any, evalF_mul_any, evalF_pow_any, evalF_fdiv_any, toI]

/-! ## §4 THE WITNESS, WITH ITS TABLES

`WitnessTablesAt.tanfW` holds, block by block, the algebraic-normal-form coefficients of the
functions the table laws name, and `tbarW` its bit transposition, so the two table conjuncts hold
for every index at once (`leaf57_holds`, `leaf58_holds`); nothing is enumerated. -/

/-- ★ THE ADMISSIBLE CONTEXT: the witness point with its constructed tables. -/
noncomputable def gAdmCtx : Ctx := admCtx tanfW tbarW

/-- ★★★ **EVERY CONJUNCT OF THE ACTUAL PARSED `requires` HOLDS AT THE WITNESS**, at every fuel
above 400 (the table laws' `lookupVal` needs `anfFuel 4 17 16 + 2 = 311`). -/
theorem gidney2025_admissible_point_satisfies_its_parsed_requires (F : Nat) :
    SProp'.holds gAdmDefs (F + 400) gAdmCtx gAdmTopReq.requires :=
  adm_of_tables tanfW tbarW F (leaf57_holds F) (leaf58_holds F)

/-! ## §5 THE RESOURCE COLUMN AT THE SAME POINT -/

/-- the witness environment the column is elaborated in -/
def gAdmEnv : VarEnv :=
  [ ("m", 4), ("maskBits", 1), ("P", 6)
  , ("W1", 2), ("w1", 2), ("D", 21), ("cl", 18)
  , ("w3", 2), ("W3a", 9), ("W3b", 8), ("ell", 16), ("w4", 2), ("W4", 9), ("f", 24)
  , ("trunc", 730295), ("primeStride", 8192)
  , ("offL1", 0), ("offL3a", 1024), ("offL3b", 2048), ("offL3c", 1024), ("offL4", 7168)
  , ("mx", 3), ("my", 1), ("gradBits", 4)
  , ("gradBase", 16), ("expBase", 12), ("dlogBase", 16), ("accBase", 85), ("resBase", 163)
  , ("helpBase", 217), ("addrBase", 271), ("ppBase", 279), ("top", 295)
  , ("recBase", 103581), ("recTop", 103929), ("ehLogD", 3) ]

/-- the witness arrays: the constructed tables and the prime channel -/
noncomputable def gAdmArr : ArrEnv :=
  [ ("Tanf", tanfW), ("Tbar", tbarW), ("Pmod", pAtN), ("Pm1", fun k => pAtN k - 1)
  , ("Gpr", gpAtN), ("DLW", dwW) ]

/-- ★★ the parsed resource column is priced at the admissible point, tables included -/
theorem gidney2025_column_is_satisfiable_at_the_admissible_point :
    SpecCost gAdmEnv gAdmArr (elabAt gGadgets gAdmArr (1 + 64) gAdmEnv gProgC) gTopReq gDefs 64
      (gCtxTop 103929 4 1 6 2 2 21 18 2 9 8 15 2 9 23 730295 8192 0 1024 2048 1024 7168 3 1 2
        tanfW tbarW) :=
  gidney2025_R_count_parsed_holds 103929 4 1 6 2 2 21 18 2 9 8 15 2 9 23 730295
    8192 0 1024 2048 1024 7168 3 1 2
    tanfW tbarW gAdmEnv gAdmEnv 1 gAdmArr
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- ★★★ **THE ADMISSIBILITY POINT IS THE COLUMN'S POINT.**  `gAdmCtx`'s variables are the column
context's, verbatim, with the thirteen layout names and the four instance parameters appended,
and its arrays are the column context's arrays with the two instance arrays appended. -/
theorem gAdmCtx_extends_the_column_context :
    gAdmCtx.vars =
      (gCtxTop 103929 4 1 6 2 2 21 18 2 9 8 15 2 9 23 730295 8192 0 1024 2048 1024 7168 3 1 2
        tanfW tbarW).vars ++ admLayout ++ admParams
    ∧ gAdmCtx.arrs =
      (gCtxTop 103929 4 1 6 2 2 21 18 2 9 8 15 2 9 23 730295 8192 0 1024 2048 1024 7168 3 1 2
        tanfW tbarW).arrs ++ admArrs := ⟨rfl, rfl⟩

/-- ★ the admissible context carries the witness instance tables `admTables`
(`Pmod = pAtN`, `Gpr = gpAtN`, `DLW = dwW`). -/
theorem gAdmCtx_tables : admTables.At gAdmCtx := adm_tables tanfW tbarW

/-- ★★ THE THREE HYPOTHESES `gidney2025_R_count_parsed_holds` NEEDS AND THIS BLOCK DOES NOT STATE,
    HOLDING AT THE WITNESS: `pAt(i) − 1 < 2^cl` over the prime table, and the `Pmod`/`Pm1` array
    channel the elaborated program reads. -/
theorem gidney2025_three_absent_callee_preconditions_hold_at_the_witness :
    65171 ≤ 2 ^ 18
      ∧ (∀ k, k < 6 → (GExpr.idx "Pm1" (GExpr.lit k)).eval gAdmEnv gAdmArr = pAtN k - 1)
      ∧ (∀ k, k < 6 → (GExpr.idx "Pmod" (GExpr.lit k)).eval gAdmEnv gAdmArr = pAtN k) :=
  ⟨by norm_num, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## §6 THE CONTROL: THE COST-ONLY CONTEXT DOES NOT MEET THE SEMANTIC PRECONDITION -/

/-- the toy context `ResourceProof.gidney2025_column_is_satisfiable` is stated against -/
noncomputable def gCostCtx : Ctx :=
  gCtxTop 35065 4 1 2 2 2 21 17 2 9 8 15 2 9 23 14000000 8192 0 1024 2048 3072 4096 3 1 2
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)

/-- ⚠ the cost context does not bind `ehLogD`, and `Ctx.lookupVar` answers `0` -/
theorem gCost_ehLogD : gCostCtx.lookupVar "ehLogD" = (0 : ℂ) := rfl

/-- The cost-only context omits the positive short-logarithm parameter (and its `cl = 17` has
`W3a*w3 = 18 > cl`), so it does not satisfy the parsed semantic precondition. -/
theorem gidney2025_parsed_requires_is_false_at_the_cost_context :
    ¬ SProp'.holds gAdmDefs 64 gCostCtx gAdmTopReq.requires := by
  intro h
  have hd : SProp'.holds gAdmDefs 64 gCostCtx
      (.cmp .lt (.lit 0) (.var "ehLogD")) := by
    unfold gAdmTopReq at h
    simp only [SProp'.holds] at h ⊢
    tauto
  norm_num [SProp'.holds, CmpOp.rel, SExpr.evalF, toI, gCost_ehLogD] at hd

#print axioms gAdmTopReq_is_gTopReq
#print axioms gAdmDefs_is_gDefs
#print axioms gidney2025_requires_conjunct_count
#print axioms gidney2025_requires_names_the_prime_arrays
#print axioms gidney2025_mentions_detector_has_teeth
#print axioms gidney2025_admissible_point_satisfies_its_parsed_requires
#print axioms dwW_law
#print axioms resProd_value
#print axioms gAdmCtx_tables
#print axioms gidney2025_column_is_satisfiable_at_the_admissible_point
#print axioms gAdmCtx_extends_the_column_context
#print axioms gidney2025_three_absent_callee_preconditions_hold_at_the_witness
#print axioms gidney2025_parsed_requires_is_false_at_the_cost_context

end FormalRV.Audit.Gidney2025.ResourceWitnessAdmissible
