import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Program.Model

/-!
# CainXu2026 resource proof: the whole-program column, its spec half

The Clifford and measurement chains over the `Σ`s and the lookup tables, stated at an arbitrary
table `tf : ℕ → ℕ`; the context `cxCtxTop` binding the fourteen names of the program's `resource`
line and its two arrays, the parse pin and the cost witness `cxTopCost`; and the spec half
(`cainxu2026_R_count_at`, `cainxu2026_R_count_parsed`): the line holds of `cxTopCost` at an
arbitrary context, under five subtraction guards that the program's own `requires` implies.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- `Binding` carries `ctxOf`; without it `cxCtx` would elaborate to an auto-bound implicit and
-- the theorems would be about nothing, which is why `autoImplicit` is off.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisRail (binWeight wgt_eq_binWeight log_eq_of_pow_le
  draperPSum draperGSum draperCSum toN_cast)

/-! ### §21e The Clifford and measurement chains — the `Σ`s, and the two lookup tables

`cliffDecQROM` reads `T[…]` (and, until S2, `czMasked` read `Tbar[…]`): the Clifford column is a
function of the lookup DATA, not of the parameters alone.  §20 flagged that the numbers it
reported were taken at `aenv = []`, where both tables read `0`, and warned that a future column
"must not be validated only there".  These lemmas are stated at an ARBITRARY `tf : ℕ → ℕ`, so that
warning is discharged for the SPEC side. -/

private theorem toN_of_natCast (n : Nat) : toN (((n : ℕ) : ℂ)) = n := by
  simp [toN, toI_natCast]

private theorem look_self (c : Ctx) (v : String) (w : ℂ) : (c.withVar v w).lookupVar v = w := by
  simp [Ctx.withVar, Ctx.lookupVar]

private theorem look_under2 (c : Ctx) (v1 v2 s : String) (w1 w2 z : ℂ)
    (h1 : (v1 == s) = false) (h2 : (v2 == s) = false) (hz : c.lookupVar s = z) :
    ((c.withVar v1 w1).withVar v2 w2).lookupVar s = z :=
  look_under _ v2 s w2 z h2 (look_under c v1 s w1 z h1 hz)

private theorem look_under3 (c : Ctx) (v1 v2 v3 s : String) (w1 w2 w3 z : ℂ)
    (h1 : (v1 == s) = false) (h2 : (v2 == s) = false) (h3 : (v3 == s) = false)
    (hz : c.lookupVar s = z) :
    (((c.withVar v1 w1).withVar v2 w2).withVar v3 w3).lookupVar s = z :=
  look_under _ v3 s w3 z h3 (look_under2 c v1 v2 s w1 w2 z h1 h2 hz)

/-- A `Ctx` REBIND TOUCHES `vars` ONLY, so an array binding survives every `define` peel and
    every `Σ` binder.  This is `rfl`, and saying so is the point: it is why the table can be
    carried as ONE hypothesis on the outermost context. -/
private theorem arr_set (c : Ctx) (vs : List (String × ℂ)) (nm : String) (f : ℕ → ℕ)
    (h : c.lookupArr nm = fun i => ((f i : ℕ) : ℂ)) :
    ({ c with vars := vs } : Ctx).lookupArr nm = fun i => ((f i : ℕ) : ℂ) := h

theorem cliffDecQROM_value_at (F : Nat) (c : Ctx) (A B C D : SExpr) (tf : ℕ → ℕ)
    (dv wwv basev tOffv : Nat)
    (harr : c.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((dv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((wwv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 1) c C = ((basev : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 1) c D = ((tOffv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "cliffDecQROM" [A, B, C, D])
      = ((cliffDecQROMN tf dv wwv basev tOffv : ℕ) : ℂ) := by
  simp only [cliffDecQROMN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app4_unfold "cliffDecQROM" "d" "ww" "base" "tOff" _ cliffDecQROM_lookup (F + 1) c A B
        C D,
      hA, hB, hC, hD]
  set c1 : Ctx := { c with vars := ("d", ((dv : ℕ) : ℂ)) :: ("ww", ((wwv : ℕ) : ℂ))
      :: ("base", ((basev : ℕ) : ℂ)) :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have ld : c1.lookupVar "d" = ((dv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lbase : c1.lookupVar "base" = ((basev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have ltoff : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harr1 : c1.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "T" tf harr
  have hd2 : SExpr.evalF cxDefs (F + 1) c1 (.pow (.lit 2) (.var "d")) = ((2 ^ dv : ℕ) : ℂ) :=
    evalF_pow_two_at (F + 1) c1 (.var "d") dv (by rw [evalF_var_any]; exact ld)
  refine evalF_add_nat cxDefs (F + 1) c1 _ _ (9 * (2 ^ dv - 1) + 2)
    (∑ a ∈ Finset.range (2 ^ dv), ∑ j ∈ Finset.range wwv,
      (if (tf (tOffv + basev + a)).testBit j then 1 else 0)) ?_ ?_
  · exact evalF_add_nat cxDefs (F + 1) c1 _ _ (9 * (2 ^ dv - 1)) 2
      (evalF_mul_nat cxDefs (F + 1) c1 _ _ 9 (2 ^ dv - 1)
        (evalF_lit_any cxDefs (F + 1) c1 9)
        (evalF_sub_nat cxDefs (F + 1) c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow hd2
          (evalF_lit_any cxDefs (F + 1) c1 1)))
      (evalF_lit_any cxDefs (F + 1) c1 2)
  · refine evalF_sum_finset (F + 1) c1 "a" (.pow (.lit 2) (.var "d")) _ (2 ^ dv)
      (fun a => ∑ j ∈ Finset.range wwv,
        (if (tf (tOffv + basev + a)).testBit j then 1 else 0))
      (by rw [hd2]; exact toN_of_natCast _) ?_
    intro a _
    have lwwa : (c1.withVar "a" ((a : ℕ) : ℂ)).lookupVar "ww" = ((wwv : ℕ) : ℂ) :=
      look_under c1 "a" "ww" _ _ (by decide) lww
    refine evalF_sum_finset (F + 1) (c1.withVar "a" ((a : ℕ) : ℂ)) "j" (.var "ww") _ wwv
      (fun j => if (tf (tOffv + basev + a)).testBit j then 1 else 0)
      (by rw [evalF_var_any, lwwa]; exact toN_of_natCast _) ?_
    intro j _
    have ltoff2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupVar "tOff"
        = ((tOffv : ℕ) : ℂ) :=
      look_under2 c1 "a" "j" "tOff" _ _ _ (by decide) (by decide) ltoff
    have lbase2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupVar "base"
        = ((basev : ℕ) : ℂ) :=
      look_under2 c1 "a" "j" "base" _ _ _ (by decide) (by decide) lbase
    have la2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupVar "a"
        = ((a : ℕ) : ℂ) :=
      look_under _ "j" "a" _ _ (by decide) (look_self c1 "a" ((a : ℕ) : ℂ))
    have lj2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupVar "j"
        = ((j : ℕ) : ℂ) := look_self _ "j" ((j : ℕ) : ℂ)
    have harr2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupArr "T"
        = fun i => ((tf i : ℕ) : ℂ) := arr_set _ _ "T" tf (arr_set _ _ "T" tf harr1)
    refine bit_app_value F ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ))
      (.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "a"))) (.var "j")
      (tf (tOffv + basev + a)) j ?_ (by rw [evalF_var_any]; exact lj2)
    refine evalF_idx_nat F _ "T" _ tf (tOffv + basev + a) harr2 ?_
    exact evalF_add_nat cxDefs F _ _ _ (tOffv + basev) a
      (evalF_add_nat cxDefs F _ _ _ tOffv basev
        (by rw [evalF_var_any]; exact ltoff2) (by rw [evalF_var_any]; exact lbase2))
      (by rw [evalF_var_any]; exact la2)

theorem czUnlookup_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (wwv wv tOffv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((wwv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 2) c B = ((wv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 2) c C = ((tOffv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "czUnlookup" [A, B, C])
      = ((czUnlookupN wv : ℕ) : ℂ) := by
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app3_unfold "czUnlookup" "ww" "w" "tOff" _ czUnlookup_lookup (F + 2) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("ww", ((wwv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 2) c1 _ _ (2 ^ halfLoN wv) (2 ^ halfHiN wv)
    (evalF_pow_two_at (F + 2) c1 _ (halfLoN wv)
      (halfLo_value_at (F + 1) c1 (.var "w") wv (by rw [evalF_var_any]; exact lw)))
    (evalF_pow_two_at (F + 2) c1 _ (halfHiN wv)
      (halfHi_value_at (F + 1) c1 (.var "w") wv (by rw [evalF_var_any]; exact lw)))

theorem cliffUnlookup_value_at (F : Nat) (c : Ctx) (A B C : SExpr)
    (wwv wv tOffv : Nat)
    (hA : SExpr.evalF cxDefs (F + 3) c A = ((wwv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 3) c B = ((wv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 3) c C = ((tOffv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 4) c (SExpr.app "cliffUnlookup" [A, B, C])
      = ((cliffUnlookupN wwv wv : ℕ) : ℂ) := by
  simp only [cliffUnlookupN]
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app3_unfold "cliffUnlookup" "ww" "w" "tOff" _ cliffUnlookup_lookup (F + 3) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("ww", ((wwv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have ltoff : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hlo2 : SExpr.evalF cxDefs (F + 2) c1 (SExpr.app "halfLo" [.var "w"])
      = ((halfLoN wv : ℕ) : ℂ) :=
    halfLo_value_at (F + 1) c1 (.var "w") wv (by rw [evalF_var_any]; exact lw)
  have hhi2 : SExpr.evalF cxDefs (F + 2) c1 (SExpr.app "halfHi" [.var "w"])
      = ((halfHiN wv : ℕ) : ℂ) :=
    halfHi_value_at (F + 1) c1 (.var "w") wv (by rw [evalF_var_any]; exact lw)
  refine evalF_add_nat cxDefs (F + 3) c1 _ _
    ((((2 * wwv + cliffPPN (halfLoN wv)) + cliffPPN (halfHiN wv))
        + cliffPPReleaseN (halfLoN wv)) + cliffPPReleaseN (halfHiN wv))
    (3 * czUnlookupN wv) ?_ ?_
  · refine evalF_add_nat cxDefs (F + 3) c1 _ _
      (((2 * wwv + cliffPPN (halfLoN wv)) + cliffPPN (halfHiN wv))
        + cliffPPReleaseN (halfLoN wv)) (cliffPPReleaseN (halfHiN wv)) ?_
      (cliffPPRelease_value_at (F + 1) c1 (.app "halfHi" [.var "w"]) (halfHiN wv) hhi2)
    refine evalF_add_nat cxDefs (F + 3) c1 _ _
      ((2 * wwv + cliffPPN (halfLoN wv)) + cliffPPN (halfHiN wv))
      (cliffPPReleaseN (halfLoN wv)) ?_
      (cliffPPRelease_value_at (F + 1) c1 (.app "halfLo" [.var "w"]) (halfLoN wv) hlo2)
    refine evalF_add_nat cxDefs (F + 3) c1 _ _ (2 * wwv + cliffPPN (halfLoN wv))
      (cliffPPN (halfHiN wv)) ?_
      (cliffPP_value_at (F + 2) c1 (.app "halfHi" [.var "w"]) (halfHiN wv) hhi2)
    exact evalF_add_nat cxDefs (F + 3) c1 _ _ (2 * wwv) (cliffPPN (halfLoN wv))
      (evalF_mul_nat cxDefs (F + 3) c1 _ _ 2 wwv (evalF_lit_any cxDefs (F + 3) c1 2)
        (by rw [evalF_var_any]; exact lww))
      (cliffPP_value_at (F + 2) c1 (.app "halfLo" [.var "w"]) (halfLoN wv) hlo2)
  · exact evalF_mul_nat cxDefs (F + 3) c1 _ _ 3 (czUnlookupN wv)
      (evalF_lit_any cxDefs (F + 3) c1 3)
      (czUnlookup_value_at F c1 (.var "ww") (.var "w") (.var "tOff") wwv wv tOffv
        (by rw [evalF_var_any]; exact lww) (by rw [evalF_var_any]; exact lw)
        (by rw [evalF_var_any]; exact ltoff))

theorem cliffLookupAdd_value_at (F : Nat) (c : Ctx) (A B C D E G : SExpr) (tf : ℕ → ℕ)
    (wv wwv bv sv pv tOffv : Nat)
    (harrT : c.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 4) c A = ((wv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 4) c B = ((wwv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 4) c C = ((bv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 4) c D = ((sv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 4) c E = ((pv : ℕ) : ℂ))
    (hG : SExpr.evalF cxDefs (F + 4) c G = ((tOffv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) (hgt : 2 < pv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "cliffLookupAdd" [A, B, C, D, E, G])
      = ((cliffLookupAddN tf wv wwv bv sv pv tOffv : ℕ) : ℂ) := by
  simp only [cliffLookupAddN]
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app6_unfold "cliffLookupAdd" "w" "ww" "b" "sep" "plen" "tOff" _
        cliffLookupAdd_lookup (F + 4) c A B C D E G, hA, hB, hC, hD, hE, hG]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: ("ww", ((wwv : ℕ) : ℂ))
      :: ("b", ((bv : ℕ) : ℂ)) :: ("sep", ((sv : ℕ) : ℂ)) :: ("plen", ((pv : ℕ) : ℂ))
      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lb : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lsep : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lplen : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have ltoff : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harrT1 : c1.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "T" tf harrT
  refine evalF_add_nat cxDefs (F + 4) c1 _ _
    (cliffDecQROMN tf wv wwv 0 tOffv + pieceCountN bv sv * (6 * pv - 7))
    (cliffUnlookupN wwv wv) ?_ ?_
  · refine evalF_add_nat cxDefs (F + 4) c1 _ _ (cliffDecQROMN tf wv wwv 0 tOffv)
      (pieceCountN bv sv * (6 * pv - 7)) ?_
      (cliffRunwayQ_value_at (F + 1) c1 (.var "b") (.var "sep") (.var "plen") bv sv pv
        (by rw [evalF_var_any]; exact lb) (by rw [evalF_var_any]; exact lsep)
        (by rw [evalF_var_any]; exact lplen) hbs hgt)
    exact cliffDecQROM_value_at (F + 2) c1 (.var "w") (.var "ww") (.lit 0) (.var "tOff") tf
      wv wwv 0 tOffv harrT1 (by rw [evalF_var_any]; exact lw)
      (by rw [evalF_var_any]; exact lww) (evalF_lit_any cxDefs (F + 3) c1 0)
      (by rw [evalF_var_any]; exact ltoff)
  · exact cliffUnlookup_value_at F c1 (.var "ww") (.var "w") (.var "tOff") wwv wv tOffv
      (by rw [evalF_var_any]; exact lww) (by rw [evalF_var_any]; exact lw)
      (by rw [evalF_var_any]; exact ltoff)

/-- **THE TRIPLE `Σ`.**  `cliffLaChain` runs `m < numMults`, `p < 2` (the pair of
    half-window passes) and `k < numWinMul`, and its cell's `tOff` MOVES with all three —
    `((2m+p)·nwm + k)·ts` — so the summand is a different lookup table SLICE at every trip.  A
    constant-cell rule would have been about a different circuit. -/
theorem cliffLaChain_value_at (F : Nat) (c : Ctx) (A B C D E G H I J : SExpr) (tf : ℕ → ℕ)
    (wev wmv wwv bv sv pv nmv nwmv tsv : Nat)
    (harrT : c.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 5) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 5) c B = ((wmv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 5) c C = ((wwv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 5) c D = ((bv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 5) c E = ((sv : ℕ) : ℂ))
    (hG : SExpr.evalF cxDefs (F + 5) c G = ((pv : ℕ) : ℂ))
    (hH : SExpr.evalF cxDefs (F + 5) c H = ((nmv : ℕ) : ℂ))
    (hI : SExpr.evalF cxDefs (F + 5) c I = ((nwmv : ℕ) : ℂ))
    (hJ : SExpr.evalF cxDefs (F + 5) c J = ((tsv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) (hgt : 2 < pv) :
    SExpr.evalF cxDefs (F + 6) c (SExpr.app "cliffLaChain" [A, B, C, D, E, G, H, I, J])
      = ((cliffLaChainN tf wev wmv wwv bv sv pv nmv nwmv tsv : ℕ) : ℂ) := by
  simp only [cliffLaChainN]
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app9_unfold "cliffLaChain" "we" "wm" "ww" "b" "sep" "plen" "nm" "nwm" "ts" _
        cliffLaChain_lookup (F + 5) c A B C D E G H I J, hA, hB, hC, hD, hE, hG, hH, hI, hJ]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("wm", ((wmv : ℕ) : ℂ))
      :: ("ww", ((wwv : ℕ) : ℂ)) :: ("b", ((bv : ℕ) : ℂ)) :: ("sep", ((sv : ℕ) : ℂ))
      :: ("plen", ((pv : ℕ) : ℂ)) :: ("nm", ((nmv : ℕ) : ℂ)) :: ("nwm", ((nwmv : ℕ) : ℂ))
      :: ("ts", ((tsv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lwm : c1.lookupVar "wm" = ((wmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lb : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lsep : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lplen : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnm : c1.lookupVar "nm" = ((nmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnwm : c1.lookupVar "nwm" = ((nwmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lts : c1.lookupVar "ts" = ((tsv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harrT1 : c1.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "T" tf harrT
  refine evalF_sum_finset (F + 5) c1 "m" (.var "nm") _ nmv
    (fun m => ∑ p ∈ Finset.range 2, ∑ k ∈ Finset.range nwmv,
      ((2 * wev + 2 * wmv)
        + cliffLookupAddN tf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv)))
    (by rw [evalF_var_any, lnm]; exact toN_of_natCast _) ?_
  intro m _
  refine evalF_sum_finset (F + 5) _ "p" (.lit 2) _ 2
    (fun p => ∑ k ∈ Finset.range nwmv,
      ((2 * wev + 2 * wmv)
        + cliffLookupAddN tf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv)))
    (by rw [evalF_lit_any]; exact toN_of_natCast _) ?_
  intro p _
  have lnwm2 : ((c1.withVar "m" ((m : ℕ) : ℂ)).withVar "p" ((p : ℕ) : ℂ)).lookupVar "nwm"
      = ((nwmv : ℕ) : ℂ) :=
    look_under2 c1 "m" "p" "nwm" _ _ _ (by decide) (by decide) lnwm
  refine evalF_sum_finset (F + 5) _ "k" (.var "nwm") _ nwmv
    (fun k => (2 * wev + 2 * wmv)
      + cliffLookupAddN tf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv))
    (by rw [evalF_var_any, lnwm2]; exact toN_of_natCast _) ?_
  intro k _
  have lwe3 := look_under3 c1 "m" "p" "k" "we" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lwe
  have lwm3 := look_under3 c1 "m" "p" "k" "wm" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lwm
  have lww3 := look_under3 c1 "m" "p" "k" "ww" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lww
  have lb3 := look_under3 c1 "m" "p" "k" "b" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lb
  have lsep3 := look_under3 c1 "m" "p" "k" "sep" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lsep
  have lplen3 := look_under3 c1 "m" "p" "k" "plen" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lplen
  have lnwm3 := look_under3 c1 "m" "p" "k" "nwm" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lnwm
  have lts3 := look_under3 c1 "m" "p" "k" "ts" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lts
  have lm3 := look_under2 (c1.withVar "m" ((m : ℕ) : ℂ)) "p" "k" "m" ((p : ℕ) : ℂ)
    ((k : ℕ) : ℂ) _ (by decide) (by decide) (look_self c1 "m" ((m : ℕ) : ℂ))
  have lp3 := look_under ((c1.withVar "m" ((m : ℕ) : ℂ)).withVar "p" ((p : ℕ) : ℂ)) "k" "p"
    ((k : ℕ) : ℂ) _ (by decide)
    (look_self (c1.withVar "m" ((m : ℕ) : ℂ)) "p" ((p : ℕ) : ℂ))
  have lk3 := look_self ((c1.withVar "m" ((m : ℕ) : ℂ)).withVar "p" ((p : ℕ) : ℂ)) "k"
    ((k : ℕ) : ℂ)
  refine evalF_add_nat cxDefs (F + 5) _ _ _ (2 * wev + 2 * wmv)
    (cliffLookupAddN tf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv)) ?_ ?_
  · exact evalF_add_nat cxDefs (F + 5) _ _ _ (2 * wev) (2 * wmv)
      (evalF_mul_nat cxDefs (F + 5) _ _ _ 2 wev (evalF_lit_any cxDefs (F + 5) _ 2)
        (by rw [evalF_var_any]; exact lwe3))
      (evalF_mul_nat cxDefs (F + 5) _ _ _ 2 wmv (evalF_lit_any cxDefs (F + 5) _ 2)
        (by rw [evalF_var_any]; exact lwm3))
  · refine cliffLookupAdd_value_at F _ (.add (.var "we") (.var "wm")) (.var "ww") (.var "b")
      (.var "sep") (.var "plen")
      (.mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "p")) (.var "nwm")) (.var "k"))
        (.var "ts"))
      tf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv)
      (arr_set _ _ "T" tf (arr_set _ _ "T" tf (arr_set _ _ "T" tf harrT1)))
      (evalF_add_nat cxDefs (F + 4) _ _ _ wev wmv
        (by rw [evalF_var_any]; exact lwe3) (by rw [evalF_var_any]; exact lwm3))
      (by rw [evalF_var_any]; exact lww3)
      (by rw [evalF_var_any]; exact lb3)
      (by rw [evalF_var_any]; exact lsep3)
      (by rw [evalF_var_any]; exact lplen3)
      ?_ hbs hgt
    refine evalF_mul_nat cxDefs (F + 4) _ _ _ ((2 * m + p) * nwmv + k) tsv ?_
      (by rw [evalF_var_any]; exact lts3)
    refine evalF_add_nat cxDefs (F + 4) _ _ _ ((2 * m + p) * nwmv) k ?_
      (by rw [evalF_var_any]; exact lk3)
    refine evalF_mul_nat cxDefs (F + 4) _ _ _ (2 * m + p) nwmv ?_
      (by rw [evalF_var_any]; exact lnwm3)
    exact evalF_add_nat cxDefs (F + 4) _ _ _ (2 * m) p
      (evalF_mul_nat cxDefs (F + 4) _ _ _ 2 m (evalF_lit_any cxDefs (F + 4) _ 2)
        (by rw [evalF_var_any]; exact lm3))
      (by rw [evalF_var_any]; exact lp3)

theorem measUnlookup_value_at (F : Nat) (c : Ctx) (A B : SExpr) (wwv wv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((wwv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 2) c B = ((wv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "measUnlookup" [A, B])
      = ((measUnlookupN wwv wv : ℕ) : ℂ) := by
  simp only [measUnlookupN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app2_unfold "measUnlookup" "W" "w" _ measUnlookup_lookup (F + 2) c A B, hA, hB]
  set c1 : Ctx := { c with vars := ("W", ((wwv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
      :: c.vars } with hc1
  have lww : c1.lookupVar "W" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 2) c1 _ _ (wwv + measPPReleaseN (halfLoN wv))
    (measPPReleaseN (halfHiN wv))
    (evalF_add_nat cxDefs (F + 2) c1 _ _ wwv (measPPReleaseN (halfLoN wv))
      (by rw [evalF_var_any]; exact lww)
      (measPPRelease_value_at F c1 (.app "halfLo" [.var "w"]) (halfLoN wv)
        (halfLo_value_at F c1 (.var "w") wv (by rw [evalF_var_any]; exact lw))))
    (measPPRelease_value_at F c1 (.app "halfHi" [.var "w"]) (halfHiN wv)
      (halfHi_value_at F c1 (.var "w") wv (by rw [evalF_var_any]; exact lw)))

theorem measLookupAdd_value_at (F : Nat) (c : Ctx) (A B : SExpr) (wv wwv : Nat)
    (hA : SExpr.evalF cxDefs (F + 3) c A = ((wv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 3) c B = ((wwv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 4) c (SExpr.app "measLookupAdd" [A, B])
      = ((measLookupAddN wv wwv : ℕ) : ℂ) := by
  simp only [measLookupAddN]
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app2_unfold "measLookupAdd" "w" "W" _ measLookupAdd_lookup (F + 3) c A B, hA, hB]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: ("W", ((wwv : ℕ) : ℂ))
      :: c.vars } with hc1
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "W" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 3) c1 _ _ (qromN wv) (measUnlookupN wwv wv)
    (qromLike_value_at "measQROM" (F + 2) c1 (.var "w") wv measQROM_lookup
      (by rw [evalF_var_any]; exact lw))
    (measUnlookup_value_at F c1 (.var "W") (.var "w") wwv wv
      (by rw [evalF_var_any]; exact lww) (by rw [evalF_var_any]; exact lw))

theorem measLaChain_value_at (F : Nat) (c : Ctx) (A B C D E : SExpr)
    (wev wmv wwv nmv nwmv : Nat)
    (hA : SExpr.evalF cxDefs (F + 4) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 4) c B = ((wmv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 4) c C = ((wwv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 4) c D = ((nmv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 4) c E = ((nwmv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "measLaChain" [A, B, C, D, E])
      = ((measLaChainN wev wmv wwv nmv nwmv : ℕ) : ℂ) := by
  simp only [measLaChainN]
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app5_unfold "measLaChain" "wExp" "wMul" "W" "numMults" "numWinMul" _ measLaChain_lookup
        (F + 4) c A B C D E, hA, hB, hC, hD, hE]
  set c1 : Ctx := { c with vars := ("wExp", ((wev : ℕ) : ℂ)) :: ("wMul", ((wmv : ℕ) : ℂ))
      :: ("W", ((wwv : ℕ) : ℂ)) :: ("numMults", ((nmv : ℕ) : ℂ)) :: ("numWinMul", ((nwmv : ℕ) : ℂ))
      :: c.vars } with hc1
  have lwe : c1.lookupVar "wExp" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lwm : c1.lookupVar "wMul" = ((wmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "W" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnm : c1.lookupVar "numMults" = ((nmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnwm : c1.lookupVar "numWinMul" = ((nwmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 4) c1 _ _ (2 * nmv * nwmv) (measLookupAddN (wev + wmv) wwv)
    (evalF_mul_nat cxDefs (F + 4) c1 _ _ (2 * nmv) nwmv
      (evalF_mul_nat cxDefs (F + 4) c1 _ _ 2 nmv (evalF_lit_any cxDefs (F + 4) c1 2)
        (by rw [evalF_var_any]; exact lnm))
      (by rw [evalF_var_any]; exact lnwm))
    (measLookupAdd_value_at F c1 (.add (.var "wExp") (.var "wMul")) (.var "W") (wev + wmv) wwv
      (evalF_add_nat cxDefs (F + 3) c1 _ _ wev wmv (by rw [evalF_var_any]; exact lwe)
        (by rw [evalF_var_any]; exact lwm))
      (by rw [evalF_var_any]; exact lww))

theorem regWidth_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (bv sv pv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 2) c B = ((sv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 2) c C = ((pv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "regWidth" [A, B, C])
      = ((regWidthN bv sv pv : ℕ) : ℂ) := by
  simp only [regWidthN, pieceCountN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app3_unfold "regWidth" "bits" "gSep" "pieceLen" _ regWidth_lookup (F + 2) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("bits", ((bv : ℕ) : ℂ)) :: ("gSep", ((sv : ℕ) : ℂ))
      :: ("pieceLen", ((pv : ℕ) : ℂ)) :: c.vars } with hc1
  have lb : c1.lookupVar "bits" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lsep : c1.lookupVar "gSep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lplen : c1.lookupVar "pieceLen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 2) c1 _ _ ((bv + sv - 1) / sv) (2 * pv + 1)
    (pieceCount_value_at F c1 (.var "bits") (.var "gSep") bv sv
      (by rw [evalF_var_any]; exact lb) (by rw [evalF_var_any]; exact lsep) hbs)
    (evalF_add_nat cxDefs (F + 2) c1 _ _ (2 * pv) 1
      (evalF_mul_nat cxDefs (F + 2) c1 _ _ 2 pv (evalF_lit_any cxDefs (F + 2) c1 2)
        (by rw [evalF_var_any]; exact lplen))
      (evalF_lit_any cxDefs (F + 2) c1 1))

/-- THE ℕ SUBTRACTION IS GUARDED BY `Nat.div_mul_le_self`, not by a hypothesis: `(m·we // na)·na`
    never exceeds `m·we`, so the ℂ and ℕ readings agree at EVERY point.  Had it needed a side
    condition, that condition would have had to be checked against the program's own `requires`. -/
theorem ladderLen_value_at (F : Nat) (c : Ctx) (A B C D : SExpr) (wev nav mv iv : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs F c B = ((nav : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs F c C = ((mv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs F c D = ((iv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "ladderLen" [A, B, C, D])
      = ((ladderLenN wev nav mv iv : ℕ) : ℂ) := by
  simp only [ladderLenN]
  rw [evalF_app4_unfold "ladderLen" "wExp" "nA" "m" "i" _ ladderLen_lookup F c A B C D,
      hA, hB, hC, hD]
  set c1 : Ctx := { c with vars := ("wExp", ((wev : ℕ) : ℂ)) :: ("nA", ((nav : ℕ) : ℂ))
      :: ("m", ((mv : ℕ) : ℂ)) :: ("i", ((iv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "wExp" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lna : c1.lookupVar "nA" = ((nav : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have li : c1.lookupVar "i" = ((iv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hguard : mv * wev / nav * nav ≤ mv * wev + iv :=
    le_trans (Nat.div_mul_le_self _ _) (Nat.le_add_right _ _)
  exact evalF_sub_nat cxDefs F c1 _ _ (mv * wev + iv) (mv * wev / nav * nav) hguard
    (evalF_add_nat cxDefs F c1 _ _ (mv * wev) iv
      (evalF_mul_nat cxDefs F c1 _ _ mv wev (by rw [evalF_var_any]; exact lm)
        (by rw [evalF_var_any]; exact lwe))
      (by rw [evalF_var_any]; exact li))
    (evalF_mul_nat cxDefs F c1 _ _ (mv * wev / nav) nav
      (evalF_fdiv_nat cxDefs F c1 _ _ (mv * wev) nav
        (evalF_mul_nat cxDefs F c1 _ _ mv wev (by rw [evalF_var_any]; exact lm)
          (by rw [evalF_var_any]; exact lwe))
        (by rw [evalF_var_any]; exact lna))
      (by rw [evalF_var_any]; exact lna))

theorem tIdealRead_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (wev nav mv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((nav : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 1) c C = ((mv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "tIdealRead" [A, B, C])
      = ((tIdealReadN wev nav mv : ℕ) : ℂ) := by
  simp only [tIdealReadN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app3_unfold "tIdealRead" "we" "na" "m" _ tIdealRead_lookup (F + 1) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("na", ((nav : ℕ) : ℂ))
      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lna : c1.lookupVar "na" = ((nav : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_mul_nat cxDefs (F + 1) c1 _ _ 2
    (∑ i ∈ Finset.range wev, min (ladderLenN wev nav mv i) 1)
    (evalF_lit_any cxDefs (F + 1) c1 2) ?_
  refine evalF_sum_finset (F + 1) c1 "i" (.var "we") _ wev
    (fun i => min (ladderLenN wev nav mv i) 1)
    (by rw [evalF_var_any, lwe]; exact toN_of_natCast _) ?_
  intro i _
  refine evalF_min_nat cxDefs (F + 1) _ _ _ (ladderLenN wev nav mv i) 1 ?_
    (evalF_lit_any cxDefs (F + 1) _ 1)
  exact ladderLen_value_at F _ (.var "we") (.var "na") (.var "m") (.var "i") wev nav mv i
    (by rw [evalF_var_any]; exact look_under c1 "i" "we" _ _ (by decide) lwe)
    (by rw [evalF_var_any]; exact look_under c1 "i" "na" _ _ (by decide) lna)
    (by rw [evalF_var_any]; exact look_under c1 "i" "m" _ _ (by decide) lm)
    (by rw [evalF_var_any]; exact look_self c1 "i" ((i : ℕ) : ℂ))

theorem rotIdealRead_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (wev nav mv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((nav : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 1) c C = ((mv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "rotIdealRead" [A, B, C])
      = ((rotIdealReadN wev nav mv : ℕ) : ℂ) := by
  simp only [rotIdealReadN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app3_unfold "rotIdealRead" "we" "na" "m" _ rotIdealRead_lookup (F + 1) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("na", ((nav : ℕ) : ℂ))
      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lna : c1.lookupVar "na" = ((nav : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_mul_nat cxDefs (F + 1) c1 _ _ 2
    (∑ i ∈ Finset.range wev, (ladderLenN wev nav mv i - 1))
    (evalF_lit_any cxDefs (F + 1) c1 2) ?_
  refine evalF_sum_finset (F + 1) c1 "i" (.var "we") _ wev
    (fun i => ladderLenN wev nav mv i - 1)
    (by rw [evalF_var_any, lwe]; exact toN_of_natCast _) ?_
  intro i _
  -- `evalF_max_sub_one`, NOT `evalF_sub_nat`: without the `max` the two sides disagree at `L = 0`.
  refine evalF_max_sub_one (F + 1) _ _ (ladderLenN wev nav mv i) ?_
  exact ladderLen_value_at F _ (.var "we") (.var "na") (.var "m") (.var "i") wev nav mv i
    (by rw [evalF_var_any]; exact look_under c1 "i" "we" _ _ (by decide) lwe)
    (by rw [evalF_var_any]; exact look_under c1 "i" "na" _ _ (by decide) lna)
    (by rw [evalF_var_any]; exact look_under c1 "i" "m" _ _ (by decide) lm)
    (by rw [evalF_var_any]; exact look_self c1 "i" ((i : ℕ) : ℂ))

theorem cliffIdealRead_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (wev nav mv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((nav : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 1) c C = ((mv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "cliffIdealRead" [A, B, C])
      = ((cliffIdealReadN wev nav mv : ℕ) : ℂ) := by
  simp only [cliffIdealReadN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app3_unfold "cliffIdealRead" "we" "na" "m" _ cliffIdealRead_lookup (F + 1) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("na", ((nav : ℕ) : ℂ))
      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lna : c1.lookupVar "na" = ((nav : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat cxDefs (F + 1) c1 _ _ wev
    (2 * ∑ i ∈ Finset.range wev, ladderLenN wev nav mv i)
    (by rw [evalF_var_any]; exact lwe) ?_
  refine evalF_mul_nat cxDefs (F + 1) c1 _ _ 2
    (∑ i ∈ Finset.range wev, ladderLenN wev nav mv i)
    (evalF_lit_any cxDefs (F + 1) c1 2) ?_
  refine evalF_sum_finset (F + 1) c1 "i" (.var "we") _ wev
    (fun i => ladderLenN wev nav mv i)
    (by rw [evalF_var_any, lwe]; exact toN_of_natCast _) ?_
  intro i _
  exact ladderLen_value_at F _ (.var "we") (.var "na") (.var "m") (.var "i") wev nav mv i
    (by rw [evalF_var_any]; exact look_under c1 "i" "we" _ _ (by decide) lwe)
    (by rw [evalF_var_any]; exact look_under c1 "i" "na" _ _ (by decide) lna)
    (by rw [evalF_var_any]; exact look_under c1 "i" "m" _ _ (by decide) lm)
    (by rw [evalF_var_any]; exact look_self c1 "i" ((i : ℕ) : ℂ))

/-! ### §21f The context, the parse pin and the cost witness

`cxCtxTop` binds the FOURTEEN names the program's `resource` line mentions, and — unlike every
other context in this file — it also binds the two ARRAYS.  `ctxOf` cannot: it builds `arrs := []`,
which is exactly the all-zero table §20 measured at.  Carrying `tf` is what makes §21h's column a
statement about the lookup data rather than about one instance of it; since S2 no key reads
`tbf`. -/

noncomputable def cxCtxTop (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA ehL : Nat) (tf tbf : ℕ → ℕ) : Ctx :=
  { ctxOf cxTopReq dim
      [ ("bits", bits), ("cm", cm), ("N", nn), ("Ninv", ninv), ("gSep", gSep)
      , ("pieceLen", pieceLen), ("lgPiece", lgPiece), ("wExp", wExp), ("wMul", wMul)
      , ("W", W), ("numMults", numMults), ("numWinMul", numWinMul), ("tSize", tSize)
      , ("nA", nA), ("ehL", ehL) ] with
    arrs := [("T", fun i => ((tf i : ℕ) : ℂ)), ("Tbar", fun i => ((tbf i : ℕ) : ℂ))] }

theorem cxCtxTop_vars (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA ehL : Nat) (tf tbf : ℕ → ℕ) :
    (cxCtxTop dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA ehL tf tbf).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("cm", ((cm : ℕ) : ℂ))
      , ("N", ((nn : ℕ) : ℂ)), ("Ninv", ((ninv : ℕ) : ℂ)), ("gSep", ((gSep : ℕ) : ℂ))
      , ("pieceLen", ((pieceLen : ℕ) : ℂ)), ("lgPiece", ((lgPiece : ℕ) : ℂ))
      , ("wExp", ((wExp : ℕ) : ℂ)), ("wMul", ((wMul : ℕ) : ℂ)), ("W", ((W : ℕ) : ℂ))
      , ("numMults", ((numMults : ℕ) : ℂ)), ("numWinMul", ((numWinMul : ℕ) : ℂ))
      , ("tSize", ((tSize : ℕ) : ℂ)), ("nA", ((nA : ℕ) : ℂ)), ("ehL", ((ehL : ℕ) : ℂ)) ] := rfl

theorem cxCtxTop_T (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA ehL : Nat) (tf tbf : ℕ → ℕ) :
    (cxCtxTop dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA ehL tf tbf).lookupArr "T" = fun i => ((tf i : ℕ) : ℂ) := rfl

theorem cxCtxTop_Tbar (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA ehL : Nat) (tf tbf : ℕ → ℕ) :
    (cxCtxTop dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA ehL tf tbf).lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ) := rfl

/-- FIVE keys only — the program block writes no `depth`/`width`/`ops`/`qubits`, so unlike the
    gadget columns above there are no `True` entries to skip past.  Every key `specCostOK`
    constrains is constrained here. -/
theorem cainxu2026_resource_is_the_parse :
    cxTopReq.resource =
      [ (ResKey.toffoli,
          .add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
               (.app "toffLaChain"
                 [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
                  .var "lgPiece", .var "numMults", .var "numWinMul"]))
      , (ResKey.t,
          .add (.mul (.lit 7)
                 (.add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
                       (.app "toffLaChain"
                         [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
                          .var "lgPiece", .var "numMults", .var "numWinMul"])))
               (.sum "p" (.add (.var "nA") (.var "ehL"))
                 (.app "tIdealRead" [.lit 1, .var "nA", .var "p"])))
      , (ResKey.clifford,
          .add (.add (.add (.add (.add (.add
            (.add (.app "cliffCosetPrep"
                    [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1])
                  (.app "cliffCosetPrep"
                    [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0]))
            (.var "nA"))
            (.var "ehL"))
            (.lit 1))
            (.app "cliffLaChain"
              [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
               .var "numMults", .var "numWinMul", .var "tSize"]))
            (.sum "p" (.add (.var "nA") (.var "ehL"))
              (.app "cliffIdealRead" [.lit 1, .var "nA", .var "p"])))
            (.mul (.lit 2) (.add (.var "nA") (.var "ehL"))))
      , (ResKey.rot,
          .sum "p" (.add (.var "nA") (.var "ehL"))
            (.app "rotIdealRead" [.lit 1, .var "nA", .var "p"]))
      , (ResKey.meas,
          .add (.add (.add (.app "measLaChain"
                       [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"])
                     (.var "nA")) (.var "ehL"))
               (.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])) ] := rfl

/-- The Toffoli column, which the `t` column repeats verbatim under a `7·`. -/
def cxTopToffN (bits cm gSep pieceLen lgPiece wExp wMul numMults numWinMul : Nat) : Nat :=
  2 * ((cm * (2 * bits) + bits * (2 * bits)) + 2 * bits)
    + toffLaChainN wExp wMul bits gSep pieceLen lgPiece numMults numWinMul

/-- The Clifford cost of one `cosetPrepFromZero` at offset `k`, as §19d's chain reads it.
    `mulFromLowCost` at `low = cm`, NOT `mulInPlaceCost` — `00143407`. -/
def cxCosetCliffN (bits cm nn ninv k : Nat) : Nat :=
  (cm + (mulFromLowCost bits cm nn ninv).cliff) + (2 * popCount k bits + 4 * bits)

/-- **THE WHOLE PROGRAM'S COST VECTOR, AS THE PARSED LINE READS IT.**  Every summand is a
    §21d/§21e closed form; nothing is a numeral, so this is the line at ARBITRARY parameters. -/
def cxTopCost (tf : ℕ → ℕ)
    (bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA ehL : Nat) :
    Cost :=
  { toff := cxTopToffN bits cm gSep pieceLen lgPiece wExp wMul numMults numWinMul
  , t := 7 * cxTopToffN bits cm gSep pieceLen lgPiece wExp wMul numMults numWinMul
           + ∑ p ∈ Finset.range (nA + ehL), tIdealReadN 1 nA p
  , cliff :=
      ((((((cxCosetCliffN bits cm nn ninv 1 + cxCosetCliffN bits cm nn ninv 0)
            + nA) + ehL) + 1)
          + cliffLaChainN tf wExp wMul W bits gSep pieceLen numMults numWinMul tSize)
        + ∑ p ∈ Finset.range (nA + ehL), cliffIdealReadN 1 nA p)
      + 2 * (nA + ehL)
  , rot := ∑ p ∈ Finset.range (nA + ehL), rotIdealReadN 1 nA p
  , meas := ((measLaChainN wExp wMul W numMults numWinMul + nA) + ehL)
              + regWidthN bits gSep pieceLen }

/-! ### §21g The spec half — `cainxu2026`'s `resource` line holds of `cxTopCost`

Stated at an ARBITRARY `Ctx` that binds the fourteen names and the two tables, so it is a fact
about the LINE, not about one instantiation.  The five side conditions are exactly the ℕ-vs-ℂ
subtraction guards the chain needs — `ninv ≤ 2^bits` (`cliffMulInPlace` computes `2^bits − cstInv`),
`1 ≤ bits + gSep` (`ceilDiv`), and `ipToff`'s three at the PIECE width.  All five are implied by
`cainxu2026`'s own `requires` (`0 < cm ∧ … ∧ Ninv < 2^bits ∧ 0 < gSep ∧ 2 < pieceLen ∧
2^lgPiece ≤ pieceLen < 2·2^lgPiece`), so nothing has been assumed that the artifact does not
already demand. -/

set_option maxHeartbeats 1000000 in
theorem cainxu2026_R_count_at (C : Ctx) (tf : ℕ → ℕ)
    (bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA ehL : Nat)
    (LT : C.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ))
    (Lbits : C.lookupVar "bits" = ((bits : ℕ) : ℂ))
    (Lcm : C.lookupVar "cm" = ((cm : ℕ) : ℂ))
    (LN : C.lookupVar "N" = ((nn : ℕ) : ℂ))
    (LNinv : C.lookupVar "Ninv" = ((ninv : ℕ) : ℂ))
    (LgSep : C.lookupVar "gSep" = ((gSep : ℕ) : ℂ))
    (LpieceLen : C.lookupVar "pieceLen" = ((pieceLen : ℕ) : ℂ))
    (LlgPiece : C.lookupVar "lgPiece" = ((lgPiece : ℕ) : ℂ))
    (LwExp : C.lookupVar "wExp" = ((wExp : ℕ) : ℂ))
    (LwMul : C.lookupVar "wMul" = ((wMul : ℕ) : ℂ))
    (LW : C.lookupVar "W" = ((W : ℕ) : ℂ))
    (LnumMults : C.lookupVar "numMults" = ((numMults : ℕ) : ℂ))
    (LnumWinMul : C.lookupVar "numWinMul" = ((numWinMul : ℕ) : ℂ))
    (LtSize : C.lookupVar "tSize" = ((tSize : ℕ) : ℂ))
    (LnA : C.lookupVar "nA" = ((nA : ℕ) : ℂ))
    (LehL : C.lookupVar "ehL" = ((ehL : ℕ) : ℂ))
    (hninv : ninv ≤ 2 ^ bits) (hbs : 1 ≤ bits + gSep) (hpl : 2 < pieceLen)
    (hlo : 2 ^ lgPiece ≤ pieceLen) (hhi : pieceLen < 2 * 2 ^ lgPiece) :
    specCostOK cxTopReq cxDefs 64 C
      (cxTopCost tf bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA ehL) := by
  intro key val hmem
  rw [cainxu2026_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  -- ── the Toffoli column, which the `t` column repeats under a `7·`
  have htoff : SExpr.evalF cxDefs 64 C
      (.add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
            (.app "toffLaChain"
              [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
               .var "lgPiece", .var "numMults", .var "numWinMul"]))
      = ((cxTopToffN bits cm gSep pieceLen lgPiece wExp wMul numMults numWinMul : ℕ) : ℂ) := by
    simp only [cxTopToffN]
    refine evalF_add_nat cxDefs 64 C _ _
      (2 * ((cm * (2 * bits) + bits * (2 * bits)) + 2 * bits))
      (toffLaChainN wExp wMul bits gSep pieceLen lgPiece numMults numWinMul) ?_ ?_
    · refine evalF_mul_nat cxDefs 64 C _ _ 2
        ((cm * (2 * bits) + bits * (2 * bits)) + 2 * bits)
        (evalF_lit_any cxDefs 64 C 2) ?_
      rw [show (64 : Nat) = 60 + 4 from rfl]
      exact toffCosetPrep_value_at 60 C (.var "bits") (.var "cm") bits cm
        (by rw [evalF_var_any]; exact Lbits) (by rw [evalF_var_any]; exact Lcm)
    · rw [show (64 : Nat) = 56 + 8 from rfl]
      exact toffLaChain_value_at 56 C (.var "wExp") (.var "wMul") (.var "bits") (.var "gSep")
        (.var "pieceLen") (.var "lgPiece") (.var "numMults") (.var "numWinMul")
        wExp wMul bits gSep pieceLen lgPiece numMults numWinMul
        (by rw [evalF_var_any]; exact LwExp) (by rw [evalF_var_any]; exact LwMul)
        (by rw [evalF_var_any]; exact Lbits) (by rw [evalF_var_any]; exact LgSep)
        (by rw [evalF_var_any]; exact LpieceLen) (by rw [evalF_var_any]; exact LlgPiece)
        (by rw [evalF_var_any]; exact LnumMults) (by rw [evalF_var_any]; exact LnumWinMul)
        hbs hpl hlo hhi
  -- ── the two coset preparations
  have hcp1 : SExpr.evalF cxDefs 64 C
      (.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1])
      = ((cxCosetCliffN bits cm nn ninv 1 : ℕ) : ℂ) := by
    simp only [cxCosetCliffN]
    rw [show (64 : Nat) = 58 + 6 from rfl]
    exact cliffCosetPrep_value_at 58 C (.var "bits") (.var "cm") (.var "N") (.var "Ninv")
      (.lit 1) bits cm nn ninv 1 (by rw [evalF_var_any]; exact Lbits)
      (by rw [evalF_var_any]; exact Lcm) (by rw [evalF_var_any]; exact LN)
      (by rw [evalF_var_any]; exact LNinv) (evalF_lit_any cxDefs 63 C 1) hninv
  have hcp0 : SExpr.evalF cxDefs 64 C
      (.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0])
      = ((cxCosetCliffN bits cm nn ninv 0 : ℕ) : ℂ) := by
    simp only [cxCosetCliffN]
    rw [show (64 : Nat) = 58 + 6 from rfl]
    exact cliffCosetPrep_value_at 58 C (.var "bits") (.var "cm") (.var "N") (.var "Ninv")
      (.lit 0) bits cm nn ninv 0 (by rw [evalF_var_any]; exact Lbits)
      (by rw [evalF_var_any]; exact Lcm) (by rw [evalF_var_any]; exact LN)
      (by rw [evalF_var_any]; exact LNinv) (evalF_lit_any cxDefs 63 C 0) hninv
  -- ── the lookup-addition chain
  have hla : SExpr.evalF cxDefs 64 C
      (.app "cliffLaChain"
        [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
         .var "numMults", .var "numWinMul", .var "tSize"])
      = ((cliffLaChainN tf wExp wMul W bits gSep pieceLen numMults numWinMul tSize
            : ℕ) : ℂ) := by
    rw [show (64 : Nat) = 58 + 6 from rfl]
    exact cliffLaChain_value_at 58 C (.var "wExp") (.var "wMul") (.var "W") (.var "bits")
      (.var "gSep") (.var "pieceLen") (.var "numMults") (.var "numWinMul") (.var "tSize")
      tf wExp wMul W bits gSep pieceLen numMults numWinMul tSize LT
      (by rw [evalF_var_any]; exact LwExp) (by rw [evalF_var_any]; exact LwMul)
      (by rw [evalF_var_any]; exact LW) (by rw [evalF_var_any]; exact Lbits)
      (by rw [evalF_var_any]; exact LgSep) (by rw [evalF_var_any]; exact LpieceLen)
      (by rw [evalF_var_any]; exact LnumMults) (by rw [evalF_var_any]; exact LnumWinMul)
      (by rw [evalF_var_any]; exact LtSize) hbs hpl
  -- ── the three `Σ p < nA + ehL` per-bit read-out columns
  have hbound : toN (SExpr.evalF cxDefs 64 C (.add (.var "nA") (.var "ehL"))) = nA + ehL := by
    rw [evalF_add_nat cxDefs 64 C _ _ nA ehL (by rw [evalF_var_any]; exact LnA)
      (by rw [evalF_var_any]; exact LehL)]
    exact toN_of_natCast _
  have hsumT : SExpr.evalF cxDefs 64 C
      (.sum "p" (.add (.var "nA") (.var "ehL"))
        (.app "tIdealRead" [.lit 1, .var "nA", .var "p"]))
      = (((∑ p ∈ Finset.range (nA + ehL), tIdealReadN 1 nA p : ℕ)) : ℂ) := by
    refine evalF_sum_finset 64 C "p" (.add (.var "nA") (.var "ehL")) _ (nA + ehL)
      (fun p => tIdealReadN 1 nA p) hbound ?_
    intro p _
    rw [show (64 : Nat) = 62 + 2 from rfl]
    exact tIdealRead_value_at 62 _ (.lit 1) (.var "nA") (.var "p") 1 nA p
      (evalF_lit_any cxDefs _ _ 1)
      (by rw [evalF_var_any]; exact look_under C "p" "nA" _ _ (by decide) LnA)
      (by rw [evalF_var_any]; exact look_self C "p" ((p : ℕ) : ℂ))
  have hsumRot : SExpr.evalF cxDefs 64 C
      (.sum "p" (.add (.var "nA") (.var "ehL"))
        (.app "rotIdealRead" [.lit 1, .var "nA", .var "p"]))
      = (((∑ p ∈ Finset.range (nA + ehL), rotIdealReadN 1 nA p : ℕ)) : ℂ) := by
    refine evalF_sum_finset 64 C "p" (.add (.var "nA") (.var "ehL")) _ (nA + ehL)
      (fun p => rotIdealReadN 1 nA p) hbound ?_
    intro p _
    rw [show (64 : Nat) = 62 + 2 from rfl]
    exact rotIdealRead_value_at 62 _ (.lit 1) (.var "nA") (.var "p") 1 nA p
      (evalF_lit_any cxDefs _ _ 1)
      (by rw [evalF_var_any]; exact look_under C "p" "nA" _ _ (by decide) LnA)
      (by rw [evalF_var_any]; exact look_self C "p" ((p : ℕ) : ℂ))
  have hsumCl : SExpr.evalF cxDefs 64 C
      (.sum "p" (.add (.var "nA") (.var "ehL"))
        (.app "cliffIdealRead" [.lit 1, .var "nA", .var "p"]))
      = (((∑ p ∈ Finset.range (nA + ehL), cliffIdealReadN 1 nA p : ℕ)) : ℂ) := by
    refine evalF_sum_finset 64 C "p" (.add (.var "nA") (.var "ehL")) _ (nA + ehL)
      (fun p => cliffIdealReadN 1 nA p) hbound ?_
    intro p _
    rw [show (64 : Nat) = 62 + 2 from rfl]
    exact cliffIdealRead_value_at 62 _ (.lit 1) (.var "nA") (.var "p") 1 nA p
      (evalF_lit_any cxDefs _ _ 1)
      (by rw [evalF_var_any]; exact look_under C "p" "nA" _ _ (by decide) LnA)
      (by rw [evalF_var_any]; exact look_self C "p" ((p : ℕ) : ℂ))
  -- ── the measurement column
  have hmeas : SExpr.evalF cxDefs 64 C
      (.add (.add (.add (.app "measLaChain"
                    [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"])
                  (.var "nA")) (.var "ehL"))
            (.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]))
      = ((((measLaChainN wExp wMul W numMults numWinMul + nA) + ehL)
            + regWidthN bits gSep pieceLen : ℕ) : ℂ) := by
    refine evalF_add_nat cxDefs 64 C _ _
      ((measLaChainN wExp wMul W numMults numWinMul + nA) + ehL)
      (regWidthN bits gSep pieceLen) ?_ ?_
    · refine evalF_add_nat cxDefs 64 C _ _ (measLaChainN wExp wMul W numMults numWinMul + nA)
        ehL ?_ (by rw [evalF_var_any]; exact LehL)
      refine evalF_add_nat cxDefs 64 C _ _ (measLaChainN wExp wMul W numMults numWinMul)
        nA ?_ (by rw [evalF_var_any]; exact LnA)
      rw [show (64 : Nat) = 59 + 5 from rfl]
      exact measLaChain_value_at 59 C (.var "wExp") (.var "wMul") (.var "W") (.var "numMults")
        (.var "numWinMul") wExp wMul W numMults numWinMul
        (by rw [evalF_var_any]; exact LwExp) (by rw [evalF_var_any]; exact LwMul)
        (by rw [evalF_var_any]; exact LW) (by rw [evalF_var_any]; exact LnumMults)
        (by rw [evalF_var_any]; exact LnumWinMul)
    · rw [show (64 : Nat) = 61 + 3 from rfl]
      exact regWidth_value_at 61 C (.var "bits") (.var "gSep") (.var "pieceLen")
        bits gSep pieceLen (by rw [evalF_var_any]; exact Lbits)
        (by rw [evalF_var_any]; exact LgSep) (by rw [evalF_var_any]; exact LpieceLen) hbs
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq (m := 7 * cxTopToffN bits cm gSep pieceLen lgPiece wExp wMul
      numMults numWinMul + ∑ p ∈ Finset.range (nA + ehL), tIdealReadN 1 nA p) ?_
    exact evalF_add_nat cxDefs 64 C _ _ _ _
      (evalF_mul_nat cxDefs 64 C _ _ 7 _ (evalF_lit_any cxDefs 64 C 7) htoff) hsumT
  · refine toI_of_natCast_eq
      (m := ((((((cxCosetCliffN bits cm nn ninv 1 + cxCosetCliffN bits cm nn ninv 0)
                  + nA) + ehL) + 1)
              + cliffLaChainN tf wExp wMul W bits gSep pieceLen numMults numWinMul tSize)
            + ∑ p ∈ Finset.range (nA + ehL), cliffIdealReadN 1 nA p)
            + 2 * (nA + ehL)) ?_
    refine evalF_add_nat cxDefs 64 C _ _ _ (2 * (nA + ehL)) ?_
      (evalF_mul_nat cxDefs 64 C _ _ 2 (nA + ehL) (evalF_lit_any cxDefs 64 C 2)
        (evalF_add_nat cxDefs 64 C _ _ nA ehL (by rw [evalF_var_any]; exact LnA)
          (by rw [evalF_var_any]; exact LehL)))
    refine evalF_add_nat cxDefs 64 C _ _ _ _ ?_ hsumCl
    refine evalF_add_nat cxDefs 64 C _ _ _ _ ?_ hla
    refine evalF_add_nat cxDefs 64 C _ _ _ 1 ?_ (evalF_lit_any cxDefs 64 C 1)
    refine evalF_add_nat cxDefs 64 C _ _ _ ehL ?_ (by rw [evalF_var_any]; exact LehL)
    refine evalF_add_nat cxDefs 64 C _ _ _ nA ?_ (by rw [evalF_var_any]; exact LnA)
    exact evalF_add_nat cxDefs 64 C _ _ _ _ hcp1 hcp0
  · exact toI_of_natCast_eq hsumRot
  · exact toI_of_natCast_eq hmeas

/-- The instance at `cxCtxTop` — the context §21h welds at. -/
theorem cainxu2026_R_count_parsed (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA ehL : Nat) (tf tbf : ℕ → ℕ)
    (hninv : ninv ≤ 2 ^ bits) (hbs : 1 ≤ bits + gSep) (hpl : 2 < pieceLen)
    (hlo : 2 ^ lgPiece ≤ pieceLen) (hhi : pieceLen < 2 * 2 ^ lgPiece) :
    specCostOK cxTopReq cxDefs 64
      (cxCtxTop dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA ehL tf tbf)
      (cxTopCost tf bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA ehL) :=
  cainxu2026_R_count_at _ tf bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults
    numWinMul tSize nA ehL (cxCtxTop_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars])
    hninv hbs hpl hlo hhi

end FormalRV.Audit.CainXu2026.ResourceProof
