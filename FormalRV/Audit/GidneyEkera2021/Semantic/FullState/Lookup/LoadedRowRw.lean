import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedChainRw
import FormalRV.QParamSpec.Congr.DefEnvHoldsCongr

/-!
# The parsed row of `gLaRwAtLoaded` with a folded source

This module parses the folded-source variant of `gLaRwAtLoaded` (`rwLA`) and states its row: the assumes
and the cleared words are the unchanged ones, read through the kept defines, while the index reads the
virtual window of the folded source (`lrIdxEc`, `lrQE`). It proves the row's binders, assumes and ensures
(`lr_binders`, `lr_assumes`, `lr_ensures`) and the values of its words (`lrPreE_value`, `lrQE_value`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `gLaRwAtLoaded` with a folded source: the parsed row

The assumes and the cleared words are the unchanged ones, read through the kept defines; the
index now reads the virtual window of the folded source. -/

namespace GERunway

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.DefCongr
open GEFullStatePilot GEWordContract

qparmspec_def rwLA from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gLaRwAtLoaded"

/-! ### The new index -/

def lrIdxEc (Z : SExpr) : SExpr :=
  ((SExpr.var "tOff").add (.app "getReg" [Z,
    (SExpr.var "eBase").add ((SExpr.var "eWin").mul (.var "wExp")), .var "wExp"])).add
    (((SExpr.lit 2).pow (.var "wExp")).mul (.app "vwWindow" [.var "bits", .var "gSep",
      .var "pieceLen", .var "srcBase", .var "wMul", .var "k", Z]))

def lrQEc (ctrlN : String) (Z : SExpr) : SExpr :=
  .app "setReg" [lwClrZc ctrlN (.var "addrZone") laOutE laOutWE Z, .var "tgtBase",
    laPcE.mul (.var "pieceLen"),
    .app "runwayLookupAdd" [.var "bits", .var "gSep", .var "pieceLen",
      .app "getReg" [Z, .var "tgtBase", laPcE.mul (.var "pieceLen")], .idx "T" (lrIdxEc Z)]]

def lrQE : SExpr := lrQEc "ctrl" (.var "z")

theorem lr_binders : rwLA.binders = [("α", none)] := rfl
theorem lr_assumes : rwLA.assumes = some { ket := fullKet lwPreE } := rfl
theorem lr_ensures : rwLA.ensures = some { ket := gapKet (.var "cb") lwHI lrQE } := rfl

theorem rlaSt_value (F : Nat) (c : Ctx) (A1 A2 A3 A4 A5 : SExpr) (bits g L x y : Nat)
    (hg : 0 < g) (h1 : SExpr.evalF newDefs (F + 2) c A1 = (bits : ℂ))
    (h2 : SExpr.evalF newDefs (F + 2) c A2 = (g : ℂ))
    (h3 : SExpr.evalF newDefs (F + 2) c A3 = (L : ℂ))
    (h4 : SExpr.evalF newDefs (F + 2) c A4 = (x : ℂ))
    (h5 : SExpr.evalF newDefs (F + 2) c A5 = (y : ℂ)) :
    SExpr.evalF newDefs (F + 3) c (.app "runwayLookupAdd" [A1, A2, A3, A4, A5]) =
      (rlaN ((bits + g - 1) / g) L g x y : ℂ) := by
  rw [evalF_app_any newDefs (F + 2) c "runwayLookupAdd" "runwayLookupAdd" _ _ new_rla_lookup]
  simp only [List.map_cons, List.map_nil, h1, h2, h3, h4, h5, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append, rlaParams, rlaBody]
  set c' : Ctx := { c with vars := [("bits", (bits : ℂ)), ("gSep", (g : ℂ)),
    ("pieceLen", (L : ℂ)), ("x", (x : ℂ)), ("y", (y : ℂ))] ++ c.vars }
  refine (evalF_sum_nat newDefs (F + 2) c' "p" _ _ ((bits + g - 1) / g)
    (fun p ↦ ((x / 2 ^ (p * L)) % 2 ^ L + (y / 2 ^ (p * g)) % 2 ^ g) % 2 ^ L * 2 ^ (p * L))
    (valN_toN (pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup F c' _ _ bits g
      (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) hg)) (fun p _ ↦ ?_)).trans rfl
  have vr : ∀ (s : String) (v : Nat), (c'.withVar "p" (p : ℂ)).lookupVar s = (v : ℂ) →
      SExpr.evalF newDefs (F + 2) (c'.withVar "p" (p : ℂ)) (.var s) = (v : ℂ) :=
    fun s v h ↦ valN_var _ _ _ _ _ h
  have hp := vr "p" p (lookupVar_withVar_shadows _ _ _)
  have hL := vr "pieceLen" L (lk_ne _ (by decide) rfl)
  have hgg := vr "gSep" g (lk_ne _ (by decide) rfl)
  have p2 : ∀ (e : SExpr) (k : Nat),
      SExpr.evalF newDefs (F + 2) (c'.withVar "p" (p : ℂ)) e = (k : ℂ) →
      SExpr.evalF newDefs (F + 2) (c'.withVar "p" (p : ℂ)) ((SExpr.lit 2).pow e) =
        ((2 ^ k : Nat) : ℂ) :=
    fun e k hk ↦ valN_pow _ _ _ _ _ 2 k (evalF_lit_any _ _ _ _) hk
  exact evalF_mul_nat _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_mod _ _ _ _ _ _ _ (valN_fdiv _ _ _ _ _ _ _ (vr "x" x (lk_ne _ (by decide) rfl))
        (p2 _ _ (evalF_mul_nat _ _ _ _ _ _ _ hp hL)) (Nat.two_pow_pos _)) (p2 _ _ hL)
        (Nat.two_pow_pos _))
      (valN_mod _ _ _ _ _ _ _ (valN_fdiv _ _ _ _ _ _ _ (vr "y" y (lk_ne _ (by decide) rfl))
        (p2 _ _ (evalF_mul_nat _ _ _ _ _ _ _ hp hgg)) (Nat.two_pow_pos _)) (p2 _ _ hgg)
        (Nat.two_pow_pos _)))
      (p2 _ _ hL) (Nat.two_pow_pos _))
    (p2 _ _ (evalF_mul_nat _ _ _ _ _ _ _ hp hL))

/-! ### Values of the row's words -/

section LRValues

variable {dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb : Nat}

theorem lrPreE_value (F : Nat) (cc : Ctx) {z : Nat}
    (h : Binds cc (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 7) cc lwPreE =
      (lwPreN ((bits + g - 1) / g) L ob az (lwS wE wM) ctrl cb (laM (wE + wM) W) z : ℂ) := by
  exact lwPreE_value F cc h hz hg

theorem lrClrE_value (F : Nat) (cc : Ctx) {z : Nat}
    (h : Binds cc (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 6) cc lwClrE =
      (lwClrN ((bits + g - 1) / g) L ob az (lwS wE wM) ctrl z : ℂ) := by
  exact lwClrE_value F cc h hz hg

theorem lrHI_value (F : Nat) (cc : Ctx)
    (h : Binds cc (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb)) :
    SExpr.evalF newDefs (F + 4) cc lwHI = ((cb + laM (wE + wM) W : Nat) : ℂ) := by
  exact lwHI_value F cc h

theorem lrQE_value (F : Nat) (cc : Ctx) {z : Nat} {T : Nat → Nat}
    (h : Binds cc (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hb : 0 < bits) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 8) cc lrQE =
      (lrQN ((bits + g - 1) / g) L g tg ob az (lwS wE wM) ctrl eb ew sb k wE wM tv T z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  have hpc : ∀ F', SExpr.evalF newDefs (F' + 2) cc laPcE = (((bits + g - 1) / g : Nat) : ℂ) :=
    fun F' ↦ pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup F' cc _ _ bits g
      (v _ _ (h.get "bits" bits) _) (v _ _ (h.get "gSep" g) _) hg
  have hT : SExpr.evalF newDefs (F + 6) cc (.idx "T" (lrIdxEc (.var "z"))) =
      ((T (tv + getRegN z (eb + ew * wE) wE + 2 ^ wE *
        vwWindowN ((bits + g - 1) / g) g L sb wM k z) : Nat) : ℂ) := by
    rw [evalF_idx_any]
    unfold lrIdxEc
    rw [valN_toN (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (v _ _ (h.get "tOff" tv) _)
      (getReg_value newDefs new_getReg_lookup (F + 5) cc _ _ _ z (eb + ew * wE) wE
        (v _ _ hz _)
        (aff_value _ _ _ _ _ _ eb ew wE (h.get "eBase" eb) (h.get "eWin" ew) (h.get "wExp" wE))
        (v _ _ (h.get "wExp" wE) _)))
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (v _ _ (h.get "wExp" wE) _))
        (vwWindow_value F cc _ _ _ _ _ _ _ bits g L sb wM k z hb hg (v _ _ (h.get "bits" bits) _)
          (v _ _ (h.get "gSep" g) _) (v _ _ (h.get "pieceLen" L) _) (v _ _ (h.get "srcBase" sb) _)
          (v _ _ (h.get "wMul" wM) _) (v _ _ (h.get "k" k) _) (v _ _ hz _))))]
    exact harrT _
  unfold lrQE lrQEc
  exact setReg_value newDefs new_setReg_lookup (F + 7) cc _ _ _ _ _ tg _ _
    (lrClrE_value (F + 1) cc h hz hg) (v _ _ (h.get "tgtBase" tg) _)
    (evalF_mul_nat _ _ _ _ _ _ _ (hpc (F + 5)) (v _ _ (h.get "pieceLen" L) _))
    (rlaSt_value (F + 4) cc _ _ _ _ _ bits g L _ _ hg (v _ _ (h.get "bits" bits) _)
      (v _ _ (h.get "gSep" g) _) (v _ _ (h.get "pieceLen" L) _)
      (getReg_value newDefs new_getReg_lookup (F + 5) cc _ _ _ z tg _ (v _ _ hz _)
        (v _ _ (h.get "tgtBase" tg) _)
        (evalF_mul_nat _ _ _ _ _ _ _ (hpc (F + 3)) (v _ _ (h.get "pieceLen" L) _)))
      hT)

end LRValues

end GERunway
