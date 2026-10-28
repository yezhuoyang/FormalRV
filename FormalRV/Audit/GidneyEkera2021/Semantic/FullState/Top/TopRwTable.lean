import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwChain
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwTable

/-!
# The source table define `geTableValue`, evaluated

This module evaluates the table define the runway top row reads. The full-state and resource readings of
the source are one table (`newDefs_eq_geDefs`); `geSourceWindow` weighs a window's bits by `vwWeight`,
the virtual word's weights (`new_vwWeight_lookup`, `new_srcWin_lookup`), and `geTableValue` is pinned by
`new_table_lookup`. The factor defines are read through the agreement of the two tables on them, and
`new_straddle_defs` shows that the source's table answers the straddled factor's lookups.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-! ## The source table define, evaluated

`geTableValue` keeps its earlier text; only `geSourceWindow` now weighs a window's bits by
`vwWeight`, the virtual word's weights. The factor defines are unchanged, read through the
agreement of the two tables on them. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.HoareStraddledExponent (factorSN factorS_lt
  factorS_value StraddleDefs)

open GEFullStatePilot (newDefs new_bit_lookup)
/-! ### Unchanged defines read by the top row -/

/-- the full-state and the resource readings of the one source are one table -/
theorem newDefs_eq_geDefs : newDefs = ResourceProof.geDefs := rfl

theorem ge_eval (F : Nat) (c : Ctx) (e : SExpr) :
    SExpr.evalF newDefs F c e = SExpr.evalF ResourceProof.geDefs F c e := by
  rw [newDefs_eq_geDefs]

theorem ge_holds (F : Nat) (c : Ctx) (p : SProp') :
    SProp'.holds newDefs F c p ↔ SProp'.holds ResourceProof.geDefs F c p := by
  rw [newDefs_eq_geDefs]

/-! ### `vwWeight` and `geSourceWindow` -/

def vwWeightBody : SExpr :=
  SExpr.iteCmp CmpOp.lt (.var "v") ((pcM1.mul (.var "gSep")).add (.var "pieceLen")) (.var "v")
    (((((SExpr.var "v").sub (pcM1.mul (.var "gSep"))).sub (.var "pieceLen")).mul
      (.var "gSep")).add (.var "pieceLen"))

def srcWinBody : SExpr :=
  SExpr.sum "i" (.var "wMul")
    (SExpr.iteCmp CmpOp.lt vwIx (.app "vwWidth" [.var "bits", .var "gSep", .var "pieceLen"])
      ((SExpr.app "bit" [.var "y", .var "i"]).mul ((SExpr.lit 2).pow
        (.app "vwWeight" [.var "bits", .var "gSep", .var "pieceLen", vwIx]))) (.lit 0))

theorem new_vwWeight_lookup : newDefs.find? (fun p => p.1 == "vwWeight") =
    some ("vwWeight", { params := ["bits", "gSep", "pieceLen", "v"], body := vwWeightBody }) :=
  rfl

theorem new_srcWin_lookup : newDefs.find? (fun p => p.1 == "geSourceWindow") =
    some ("geSourceWindow",
      { params := ["bits", "gSep", "pieceLen", "wMul", "k", "y"], body := srcWinBody }) := rfl

theorem vwWeight_value (F : Nat) (c : Ctx) (Be Ge Le Ve : SExpr) (bits G L v : Nat)
    (hb : 0 < bits) (hg : 0 < G) (hB : SExpr.evalF newDefs (F + 3) c Be = (bits : ℂ))
    (hG : SExpr.evalF newDefs (F + 3) c Ge = (G : ℂ))
    (hL : SExpr.evalF newDefs (F + 3) c Le = (L : ℂ))
    (hV : SExpr.evalF newDefs (F + 3) c Ve = (v : ℂ)) :
    SExpr.evalF newDefs (F + 4) c (.app "vwWeight" [Be, Ge, Le, Ve]) =
      (vwWeightN ((bits + G - 1) / G) G L v : ℂ) := by
  rw [evalF_app_any newDefs (F + 3) c "vwWeight" "vwWeight" _ _ new_vwWeight_lookup]
  simp only [List.map_cons, List.map_nil, hB, hG, hL, hV, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("bits", (bits : ℂ)) :: ("gSep", (G : ℂ)) ::
    ("pieceLen", (L : ℂ)) :: ("v", (v : ℂ)) :: c.vars }
  have x := fun (s : String) (y : Nat) (h : c'.lookupVar s = (y : ℂ)) ↦
    valN_var newDefs (F + 3) c' s y h
  have hpc := pcM1_value (F + 1) c' hb hg rfl rfl
  have hPG := evalF_mul_nat _ _ _ _ _ _ _ hpc (x "gSep" G rfl)
  unfold vwWeightBody vwWeightN
  refine valN_if_lt _ _ _ _ _ _ _ v _ _ (x "v" v rfl)
    (evalF_add_nat _ _ _ _ _ _ _ hPG (x "pieceLen" L rfl)) (fun h ↦ ?_) (fun h ↦ ?_)
  · rw [if_pos h]; exact x "v" v rfl
  · rw [if_neg h]
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (x "v" v rfl) hPG (by omega)) (x "pieceLen" L rfl) (by omega))
      (x "gSep" G rfl)) (x "pieceLen" L rfl)

/-- the `geSourceWindow`, evaluated -/
theorem srcWin_value (F : Nat) (c : Ctx) (args : List SExpr) (bits G L W k y : Nat)
    (hb : 0 < bits) (hg : 0 < G)
    (hargs : args.map (SExpr.evalF newDefs (F + 4) c) =
      [(bits : ℂ), (G : ℂ), (L : ℂ), (W : ℂ), (k : ℂ), (y : ℂ)]) :
    SExpr.evalF newDefs (F + 5) c (.app "geSourceWindow" args) =
      (srcWinN ((bits + G - 1) / G) G L W k y : ℂ) := by
  rw [evalF_app_any newDefs (F + 4) c _ _ _ _ new_srcWin_lookup, hargs]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := [("bits", (bits : ℂ)), ("gSep", (G : ℂ)),
    ("pieceLen", (L : ℂ)), ("wMul", (W : ℂ)), ("k", (k : ℂ)), ("y", (y : ℂ))] ++ c.vars }
  change SExpr.evalF newDefs (F + 4) c' srcWinBody = _
  unfold srcWinBody
  rw [valN_sum newDefs (F + 4) c' "i" _ _ W (fun i ↦
      if k * W + i < vwWidthN ((bits + G - 1) / G) G L then
        bitN y i * 2 ^ (vwWeightN ((bits + G - 1) / G) G L (k * W + i)) else 0)
    (valN_var _ _ _ _ _ rfl) ?_, foldl_range_add_eq_sum]
  · rfl
  intro i _
  beta_reduce
  set ci : Ctx := c'.withVar "i" (i : ℂ)
  have x := fun (s : String) (v : Nat) (h : ci.lookupVar s = (v : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu ci s v h
  have hix : ∀ fu, SExpr.evalF newDefs fu ci vwIx = ((k * W + i : Nat) : ℂ) := fun fu ↦
    evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x "k" k rfl fu) (x "wMul" W rfl fu))
      (x "i" i rfl fu)
  refine valN_if_lt _ _ _ _ _ _ _ (k * W + i) _ _ (hix _)
    (vwWidth_value F ci _ _ _ bits G L hb hg (x "bits" bits rfl _) (x "gSep" G rfl _)
      (x "pieceLen" L rfl _)) (fun h ↦ ?_) (fun h ↦ ?_)
  · rw [if_pos h]
    exact evalF_mul_nat _ _ _ _ _ _ _
      (bit_value_gen newDefs new_bit_lookup (F + 3) ci _ _ y i (x "y" y rfl _) (x "i" i rfl _))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (vwWeight_value F ci _ _ _ _ bits G L _ hb hg (x "bits" bits rfl _) (x "gSep" G rfl _)
          (x "pieceLen" L rfl _) (hix _)))
  · rw [if_neg h]; exact evalF_lit_any _ _ _ _

/-! ### `geTableValue` -/

def factorArgsS (swap : Bool) : List SExpr :=
  [.var "N", .var (if swap then "gInv" else "g"), .var (if swap then "g" else "gInv"),
    .var "wExp", .var "nA", .var "nE", .var "m",
    .mod (.var "a") (.pow (.lit 2) (.var "wExp"))]
def sourceArgsS : List SExpr :=
  [.var "bits", .var "gSep", .var "pieceLen", .var "wMul", .var "k",
    .fdiv (.var "a") (.pow (.lit 2) (.var "wExp"))]
def tableBodyS : SExpr :=
  .mod (.mul (.iteCmp .eq (.var "pass") (.lit 0) (.app "geFactor" (factorArgsS false))
      (.sub (.var "N") (.app "geFactor" (factorArgsS true))))
    (.app "geSourceWindow" sourceArgsS)) (.var "N")

theorem new_table_lookup : newDefs.find? (fun p ↦ p.1 == "geTableValue") =
    some ("geTableValue", {
      params := ["bits", "N", "g", "gInv", "wExp", "wMul", "gSep", "pieceLen", "nA", "nE",
        "m", "pass", "k", "a"]
      body := tableBodyS }) := rfl

/-- the source's table answers the straddled factor's lookups -/
theorem new_straddle_defs : StraddleDefs newDefs := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- the `geTableValue`, evaluated -/
theorem tableRw_value (F : Nat) (c : Ctx) (args : List SExpr)
    (bits N g gInv wE wM G L nA nE m pass k a : Nat)
    (hN : 0 < N) (hb : 0 < bits) (hg : 0 < G)
    (hnE : nE ≤ 2 * nA) (hoff : 2 ^ (2 * nA - nE) ≤ (N - 1) / 2)
    (hargs : args.map (SExpr.evalF newDefs (F + 5) c) =
      [(bits : ℂ), (N : ℂ), (g : ℂ), (gInv : ℂ), (wE : ℂ), (wM : ℂ), (G : ℂ),
        (L : ℂ), (nA : ℂ), (nE : ℂ), (m : ℂ), (pass : ℂ), (k : ℂ), (a : ℂ)]) :
    SExpr.evalF newDefs (F + 6) c (.app "geTableValue" args) =
      (tableRwN ((bits + G - 1) / G) N g gInv wE wM G L nA nE m pass k a : ℂ) := by
  rw [evalF_app_any newDefs (F + 5) c _ _ _ _ new_table_lookup, hargs]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := [("bits", (bits : ℂ)), ("N", (N : ℂ)), ("g", (g : ℂ)),
    ("gInv", (gInv : ℂ)), ("wExp", (wE : ℂ)), ("wMul", (wM : ℂ)), ("gSep", (G : ℂ)),
    ("pieceLen", (L : ℂ)), ("nA", (nA : ℂ)), ("nE", (nE : ℂ)),
    ("m", (m : ℂ)), ("pass", (pass : ℂ)), ("k", (k : ℂ)), ("a", (a : ℂ))] ++ c.vars }
  change SExpr.evalF newDefs (F + 5) c' tableBodyS = _
  have hv (de : DefEnv) (fuel : Nat) (name : String) (n : Nat) (hn : c'.lookupVar name = (n : ℂ)) :
      SExpr.evalF de fuel c' (.var name) = (n : ℂ) := valN_var _ _ _ _ _ hn
  have hpow (de : DefEnv) (fuel : Nat) :
      SExpr.evalF de fuel c' (.pow (.lit 2) (.var "wExp")) = (2 ^ wE : ℕ) :=
    valN_pow _ _ _ _ _ 2 wE (evalF_lit_any _ _ _ _) (hv de fuel "wExp" wE rfl)
  have he (de : DefEnv) (fuel : Nat) :
      SExpr.evalF de fuel c' (.mod (.var "a") (.pow (.lit 2) (.var "wExp"))) =
        (a % 2 ^ wE : ℕ) := valN_mod _ _ _ _ _ _ _ (hv de _ "a" a rfl) (hpow de _) (by positivity)
  have hs : SExpr.evalF newDefs (F + 4) c' (.fdiv (.var "a") (.pow (.lit 2) (.var "wExp"))) =
      (a / 2 ^ wE : ℕ) := valN_fdiv _ _ _ _ _ _ _ (hv _ _ "a" a rfl) (hpow _ _) (by positivity)
  have hf : SExpr.evalF newDefs (F + 5) c' (.app "geFactor" (factorArgsS false)) =
      (factorSN N g gInv wE nA nE m (a % 2 ^ wE) : ℂ) := by
    apply factorS_value newDefs new_straddle_defs (F + 1) c' _ N g gInv wE nA nE m _ hN hnE hoff
    simp only [factorArgsS, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, he]
    simp [SExpr.evalF, c', Ctx.lookupVar]
  have hi : SExpr.evalF newDefs (F + 5) c' (.app "geFactor" (factorArgsS true)) =
      (factorSN N gInv g wE nA nE m (a % 2 ^ wE) : ℂ) := by
    apply factorS_value newDefs new_straddle_defs (F + 1) c' _ N gInv g wE nA nE m _ hN hnE hoff
    simp only [factorArgsS, ↓reduceIte, List.map_cons, List.map_nil, he]
    simp [SExpr.evalF, c', Ctx.lookupVar]
  have hsource : SExpr.evalF newDefs (F + 5) c' (.app "geSourceWindow" sourceArgsS) =
      (srcWinN ((bits + G - 1) / G) G L wM k (a / 2 ^ wE) : ℂ) := by
    apply srcWin_value F c' _ bits G L wM k _ hb hg
    simp only [sourceArgsS, List.map_cons, List.map_nil, hs]
    simp [SExpr.evalF, c', Ctx.lookupVar]
  unfold tableBodyS tableRwN
  apply valN_mod _ _ _ _ _ _ _ ?_ (hv _ _ "N" N rfl) hN
  apply evalF_mul_nat _ _ _ _ _ _ _ ?_ hsource
  apply valN_iteCmp_eq _ _ _ _ _ _ _ pass 0 _ (hv _ _ "pass" pass rfl) (evalF_lit_any _ _ _ _)
  · intro h
    rw [if_pos h]
    exact hf
  · intro h
    rw [if_neg h]
    exact valN_sub _ _ _ _ _ _ _ (hv _ _ "N" N rfl) hi
      (Nat.le_of_lt (factorS_lt _ _ _ _ _ _ _ _ hN))

end GERunway

#verify_clean GERunway.srcWin_value
#verify_clean GERunway.tableRw_value
