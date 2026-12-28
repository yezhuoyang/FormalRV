import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.CopyFolded
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwEncValue

/-!
# The parsed row of `geCopyFoldedWindow`

This module states the row of `geCopyFoldedWindow`: it pins the virtual-word defines `vwWidth`,
`vwPos` and `vwWindow` (`new_vwWidth_lookup`, `new_vwPos_lookup`, `new_vwWindow_lookup`), defines
the row's word `cfE` and geometry `CFGeom`, and proves the parsed call from the gadget's own gates
(`cf_parsedCall`) with the row's action read from the row alone (`cf_rowAction`).
-/

set_option autoImplicit false

/-! ## `geCopyFoldedWindow`: the parsed row -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway
open scoped BigOperators
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract

open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
/-! ### The defines, as the parser reads them -/

def pcM1 : SExpr := pieceCountE.sub (.lit 1)

def vwWidthBody : SExpr :=
  (pcM1.mul ((SExpr.var "gSep").add (.lit 1))).add (.var "pieceLen")

def vwPosBody : SExpr :=
  SExpr.iteCmp CmpOp.lt (.var "v") (pcM1.mul (.var "gSep"))
    (((SExpr.var "R").add ((SExpr.fdiv (.var "v") (.var "gSep")).mul (.var "pieceLen"))).add
      (SExpr.mod (.var "v") (.var "gSep")))
    (SExpr.iteCmp CmpOp.lt (.var "v") ((pcM1.mul (.var "gSep")).add (.var "pieceLen"))
      ((((SExpr.var "R").add (pcM1.mul (.var "pieceLen"))).add (.var "v")).sub
        (pcM1.mul (.var "gSep")))
      (((SExpr.var "R").add (pieceCountE.mul (.var "pieceLen"))).add
        (((SExpr.var "v").sub (pcM1.mul (.var "gSep"))).sub (.var "pieceLen"))))

def vwIx : SExpr := ((SExpr.var "k").mul (.var "wMul")).add (.var "i")

def vwWindowBody : SExpr :=
  SExpr.sum "i" (.var "wMul")
    ((SExpr.iteCmp CmpOp.lt vwIx (.app "vwWidth" [.var "bits", .var "gSep", .var "pieceLen"])
      (.app "bit" [.var "z", .app "vwPos" [.var "bits", .var "gSep", .var "pieceLen", .var "R",
        vwIx]]) (.lit 0)).mul ((SExpr.lit 2).pow (.var "i")))

theorem new_vwWidth_lookup : newDefs.find? (fun p => p.1 == "vwWidth") =
    some ("vwWidth", { params := ["bits", "gSep", "pieceLen"], body := vwWidthBody }) := rfl
theorem new_vwPos_lookup : newDefs.find? (fun p => p.1 == "vwPos") =
    some ("vwPos", { params := ["bits", "gSep", "pieceLen", "R", "v"], body := vwPosBody }) := rfl
theorem new_vwWindow_lookup : newDefs.find? (fun p => p.1 == "vwWindow") =
    some ("vwWindow",
      { params := ["bits", "gSep", "pieceLen", "R", "wMul", "k", "z"], body := vwWindowBody }) :=
  rfl
/-! ### Values -/

theorem pcM1_value (F : Nat) (c : Ctx) {bits G : Nat} (hb : 0 < bits) (hg : 0 < G)
    (hB : c.lookupVar "bits" = (bits : ℂ)) (hG : c.lookupVar "gSep" = (G : ℂ)) :
    SExpr.evalF newDefs (F + 2) c pcM1 = (((bits + G - 1) / G - 1 : Nat) : ℂ) :=
  valN_sub _ _ _ _ _ _ _ (pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup F c
    _ _ bits G (valN_var _ _ _ _ _ hB) (valN_var _ _ _ _ _ hG) hg) (evalF_lit_any _ _ _ _)
    (Nat.div_pos (by omega) hg)

theorem vwWidth_value (F : Nat) (c : Ctx) (Be Ge Le : SExpr) (bits G L : Nat) (hb : 0 < bits)
    (hg : 0 < G) (hB : SExpr.evalF newDefs (F + 3) c Be = (bits : ℂ))
    (hG : SExpr.evalF newDefs (F + 3) c Ge = (G : ℂ))
    (hL : SExpr.evalF newDefs (F + 3) c Le = (L : ℂ)) :
    SExpr.evalF newDefs (F + 4) c (.app "vwWidth" [Be, Ge, Le]) =
      (vwWidthN ((bits + G - 1) / G) G L : ℂ) := by
  rw [evalF_app_any newDefs (F + 3) c "vwWidth" "vwWidth" _ _ new_vwWidth_lookup]
  simp only [List.map_cons, List.map_nil, hB, hG, hL, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  unfold vwWidthBody vwWidthN
  exact evalF_add_nat _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (pcM1_value (F + 1) _ hb hg rfl rfl)
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ "gSep" G rfl) (evalF_lit_any _ _ _ _)))
    (valN_var _ _ _ "pieceLen" L rfl)

theorem vwPos_value (F : Nat) (c : Ctx) (Be Ge Le Re Ve : SExpr) (bits G L R v : Nat)
    (hb : 0 < bits) (hg : 0 < G) (hB : SExpr.evalF newDefs (F + 3) c Be = (bits : ℂ))
    (hG : SExpr.evalF newDefs (F + 3) c Ge = (G : ℂ))
    (hL : SExpr.evalF newDefs (F + 3) c Le = (L : ℂ))
    (hR : SExpr.evalF newDefs (F + 3) c Re = (R : ℂ))
    (hV : SExpr.evalF newDefs (F + 3) c Ve = (v : ℂ)) :
    SExpr.evalF newDefs (F + 4) c (.app "vwPos" [Be, Ge, Le, Re, Ve]) =
      (vwPosN ((bits + G - 1) / G) G L R v : ℂ) := by
  rw [evalF_app_any newDefs (F + 3) c "vwPos" "vwPos" _ _ new_vwPos_lookup]
  simp only [List.map_cons, List.map_nil, hB, hG, hL, hR, hV, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("bits", (bits : ℂ)) :: ("gSep", (G : ℂ)) ::
    ("pieceLen", (L : ℂ)) :: ("R", (R : ℂ)) :: ("v", (v : ℂ)) :: c.vars }
  have x := fun (s : String) (y : Nat) (h : c'.lookupVar s = (y : ℂ)) ↦
    valN_var newDefs (F + 3) c' s y h
  have hpc := pcM1_value (F + 1) c' hb hg rfl rfl
  have hP := pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup (F + 1) c'
    _ _ bits G (valN_var _ _ _ "bits" bits rfl) (valN_var _ _ _ "gSep" G rfl) hg
  have hPG := evalF_mul_nat _ _ _ _ _ _ _ hpc (x "gSep" G rfl)
  unfold vwPosBody vwPosN
  refine valN_if_lt _ _ _ _ _ _ _ v _ _ (x "v" v rfl) hPG (fun h1 ↦ ?_) (fun h1 ↦ ?_)
  · rw [ite_eq_left h1]
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x "R" R rfl)
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_fdiv _ _ _ _ _ _ _ (x "v" v rfl) (x "gSep" G rfl) hg)
        (x "pieceLen" L rfl))) (valN_mod _ _ _ _ _ _ _ (x "v" v rfl) (x "gSep" G rfl) hg)
  · rw [ite_eq_right h1]
    refine valN_if_lt _ _ _ _ _ _ _ v _ _ (x "v" v rfl)
      (evalF_add_nat _ _ _ _ _ _ _ hPG (x "pieceLen" L rfl)) (fun h2 ↦ ?_) (fun h2 ↦ ?_)
    · rw [ite_eq_left h2]
      exact valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x "R" R rfl)
        (evalF_mul_nat _ _ _ _ _ _ _ hpc (x "pieceLen" L rfl))) (x "v" v rfl)) hPG (by omega)
    · rw [ite_eq_right h2]
      exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x "R" R rfl)
        (evalF_mul_nat _ _ _ _ _ _ _ hP (x "pieceLen" L rfl)))
        (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (x "v" v rfl) hPG (by omega))
          (x "pieceLen" L rfl) (by omega))

theorem vwWindow_value (F : Nat) (c : Ctx) (Be Ge Le Re We Ke Ze : SExpr) (bits G L R W k z : Nat)
    (hb : 0 < bits) (hg : 0 < G) (hB : SExpr.evalF newDefs (F + 5) c Be = (bits : ℂ))
    (hG : SExpr.evalF newDefs (F + 5) c Ge = (G : ℂ))
    (hL : SExpr.evalF newDefs (F + 5) c Le = (L : ℂ))
    (hR : SExpr.evalF newDefs (F + 5) c Re = (R : ℂ))
    (hW : SExpr.evalF newDefs (F + 5) c We = (W : ℂ))
    (hK : SExpr.evalF newDefs (F + 5) c Ke = (k : ℂ))
    (hZ : SExpr.evalF newDefs (F + 5) c Ze = (z : ℂ)) :
    SExpr.evalF newDefs (F + 6) c (.app "vwWindow" [Be, Ge, Le, Re, We, Ke, Ze]) =
      (vwWindowN ((bits + G - 1) / G) G L R W k z : ℂ) := by
  rw [evalF_app_any newDefs (F + 5) c "vwWindow" "vwWindow" _ _ new_vwWindow_lookup]
  simp only [List.map_cons, List.map_nil, hB, hG, hL, hR, hW, hK, hZ, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("bits", (bits : ℂ)) :: ("gSep", (G : ℂ)) ::
    ("pieceLen", (L : ℂ)) :: ("R", (R : ℂ)) :: ("wMul", (W : ℂ)) :: ("k", (k : ℂ)) ::
    ("z", (z : ℂ)) :: c.vars }
  unfold vwWindowBody
  rw [valN_sum newDefs (F + 5) c' "i" _ _ W (fun i ↦
      (if k * W + i < vwWidthN ((bits + G - 1) / G) G L then
        bitN z (vwPosN ((bits + G - 1) / G) G L R (k * W + i)) else 0) * 2 ^ i)
    (valN_var _ _ _ _ _ rfl) ?_, foldl_range_add_eq_sum]
  · rfl
  intro i _
  set ci : Ctx := c'.withVar "i" (i : ℂ)
  have x := fun (s : String) (y : Nat) (h : ci.lookupVar s = (y : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu ci s y h
  have hix : ∀ fu, SExpr.evalF newDefs fu ci vwIx = ((k * W + i : Nat) : ℂ) := fun fu ↦
    evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x "k" k rfl fu) (x "wMul" W rfl fu))
      (x "i" i rfl fu)
  refine evalF_mul_nat _ _ _ _ _ _ _ ?_
    (valN_pow _ _ _ _ _ 2 i (evalF_lit_any _ _ _ _) (x "i" i rfl _))
  refine valN_if_lt _ _ _ _ _ _ _ (k * W + i) _ _ (hix _)
    (vwWidth_value (F + 1) ci _ _ _ bits G L hb hg (x "bits" bits rfl _) (x "gSep" G rfl _)
      (x "pieceLen" L rfl _)) (fun h ↦ ?_) (fun h ↦ ?_)
  · rw [ite_eq_left h]
    exact bit_value_gen newDefs new_bit_lookup (F + 4) ci _ _ z _ (x "z" z rfl _)
      (vwPos_value F ci _ _ _ _ _ bits G L R _ hb hg (x "bits" bits rfl _) (x "gSep" G rfl _)
        (x "pieceLen" L rfl _) (x "R" R rfl _) (hix _))
  · rw [ite_eq_right h]; exact evalF_lit_any _ _ _ _

theorem xorReg_value (F : Nat) (c : Ctx) (Ze Be Ne Ve : SExpr) (z base n v : Nat)
    (hZ : SExpr.evalF newDefs (F + 2) c Ze = (z : ℂ))
    (hB : SExpr.evalF newDefs (F + 2) c Be = (base : ℂ))
    (hN : SExpr.evalF newDefs (F + 2) c Ne = (n : ℂ))
    (hV : SExpr.evalF newDefs (F + 2) c Ve = (v : ℂ)) :
    SExpr.evalF newDefs (F + 3) c (.app "xorReg" [Ze, Be, Ne, Ve]) = (xorRegN z base n v : ℂ) := by
  rw [evalF_app_any newDefs (F + 2) c "xorReg" "xorReg" _ _ new_xorReg_lookup]
  simp only [List.map_cons, List.map_nil, hZ, hB, hN, hV, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("z", (z : ℂ)) :: ("base", (base : ℂ)) :: ("n", (n : ℂ)) ::
    ("v", (v : ℂ)) :: c.vars }
  have x := fun (s : String) (y : Nat) (h : c'.lookupVar s = (y : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s y h
  unfold xorRegBody xorRegN
  exact setReg_value newDefs new_setReg_lookup (F + 1) c' _ _ _ _ z base n _ (x "z" z rfl _)
    (x "base" base rfl _) (x "n" n rfl _)
    (valN_xor _ _ _ _ _ _ _ (getReg_value newDefs new_getReg_lookup F c' _ _ _ z base n
      (x "z" z rfl _) (x "base" base rfl _) (x "n" n rfl _)) (x "v" v rfl _))

/-! ### The row -/

def cfE : SExpr :=
  .app "xorReg" [.var "z", .var "addrBase", .var "wMul",
    .app "vwWindow" [.var "bits", .var "gSep", .var "pieceLen", .var "R", .var "wMul", .var "k",
      .var "z"]]

theorem cf_binders : rwCopy.binders = [("α", none)] := rfl
theorem cf_assumes : rwCopy.assumes = some { ket := fullKet (.var "z") } := rfl
theorem cf_ensures : rwCopy.ensures = some { ket := fullKet cfE } := rfl

abbrev cfBinds (dim bits G L R W k addr : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("gSep", G), ("pieceLen", L), ("R", R), ("wMul", W), ("k", k),
    ("addrBase", addr)]

structure CFGeom (dim bits G L R W addr : Nat) : Prop where
  hb : 0 < bits
  hG : 0 < G
  hGL : G ≤ L
  hW : 0 < W
  hsep : R + (bits + G - 1) / G * (L + 1) ≤ addr
  hfit : addr + W ≤ dim

theorem cfE_value (F : Nat) {c : Ctx} {dim bits G L R W k addr : Nat}
    (hc : Binds c (cfBinds dim bits G L R W k addr)) (hb : 0 < bits) (hg : 0 < G) (g : Nat → ℂ)
    (z : Nat) :
    SExpr.evalF newDefs (F + 7) ((ampCtx c g).withVar "z" (z : ℂ)) cfE =
      (xorRegN z addr W (vwWindowN ((bits + G - 1) / G) G L R W k z) : ℂ) := by
  have h := hc.word (by simp) g z
  have x := fun (s : String) (y : Nat) (hs : ((ampCtx c g).withVar "z" (z : ℂ)).lookupVar s =
    (y : ℂ)) (fu : Nat) ↦ valN_var newDefs fu _ s y hs
  exact xorReg_value (F + 4) _ _ _ _ _ z addr W _ (x "z" z (wordVar c g z) _)
    (x _ _ (h.get "addrBase" addr) _) (x _ _ (h.get "wMul" W) _)
    (vwWindow_value F _ _ _ _ _ _ _ _ bits G L R W k z hb hg (x _ _ (h.get "bits" bits) _)
      (x _ _ (h.get "gSep" G) _) (x _ _ (h.get "pieceLen" L) _) (x _ _ (h.get "R" R) _)
      (x _ _ (h.get "wMul" W) _) (x _ _ (h.get "k" k) _) (x "z" z (wordVar c g z) _))

theorem cf_geom (F : Nat) (c : Ctx) {dim bits G L R W k addr : Nat}
    (hc : Binds c (cfBinds dim bits G L R W k addr))
    (hr : SProp'.holds newDefs (F + 3) c rwCopy.requires) : CFGeom dim bits G L R W addr := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c s x hs
  have hG := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ (hc.get "gSep" G) _) h1
  exact ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ (hc.get "bits" bits) _) h0, hG,
    le_of_holds _ _ _ _ _ _ _ (v _ _ (hc.get "gSep" G) _) (v _ _ (hc.get "pieceLen" L) _) h2,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ (hc.get "wMul" W) _) h3,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (hc.get "R" R) _)
      (slotWidth_value newDefs "regWidth" new_regWidth_lookup new_pieceCount_lookup
        new_ceilDiv_lookup F c _ _ _ bits G L (v _ _ (hc.get "bits" bits) _)
        (v _ _ (hc.get "gSep" G) _)
        (v _ _ (hc.get "pieceLen" L) _) hG)) (v _ _ (hc.get "addrBase" addr) _) h4,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (hc.get "addrBase" addr) _)
      (v _ _ (hc.get "wMul" W) _)) (v _ _ (hc.get "dim" dim) _) h5⟩

theorem cf_req (F : Nat) (c : Ctx) {dim bits G L R W k addr : Nat}
    (hc : Binds c (cfBinds dim bits G L R W k addr)) (Gc : CFGeom dim bits G L R W addr) :
    SProp'.holds newDefs (F + 3) c rwCopy.requires := by
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c s x hs
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ (hc.get "bits" bits) _) Gc.hb,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ (hc.get "gSep" G) _) Gc.hG,
    holds_le _ _ _ _ _ _ _ (v _ _ (hc.get "gSep" G) _) (v _ _ (hc.get "pieceLen" L) _) Gc.hGL,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ (hc.get "wMul" W) _) Gc.hW,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (hc.get "R" R) _)
      (slotWidth_value newDefs "regWidth" new_regWidth_lookup new_pieceCount_lookup
        new_ceilDiv_lookup F c _ _ _ bits G L (v _ _ (hc.get "bits" bits) _)
        (v _ _ (hc.get "gSep" G) _)
        (v _ _ (hc.get "pieceLen" L) _) Gc.hG)) (v _ _ (hc.get "addrBase" addr) _) Gc.hsep,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (hc.get "addrBase" addr) _)
      (v _ _ (hc.get "wMul" W) _)) (v _ _ (hc.get "dim" dim) _) Gc.hfit⟩

/-- **`geCopyFoldedWindow` from its own gates.** -/
theorem cf_parsedCall (F dim bits G L R W k addr : Nat) (c : Ctx)
    (hc : Binds c (cfBinds dim bits G L R W k addr)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 5) env
        (Circ.call "geCopyFoldedWindow" [GExpr.lit bits, GExpr.lit G, GExpr.lit L, GExpr.lit R,
          GExpr.lit W, GExpr.lit k, GExpr.lit addr] MapExpr.idM)).toBaseCom aenv dim venv 0 =
        some C
      ∧ Block rwCopy newDefs (F + 7) c dim C := by
  refine ⟨_, cf_lower F dim bits G L R W k addr aenv env venv, ?_⟩
  apply block_of_pairActionR rwCopy newDefs (F + 7) dim c _ (.var "z") _ id
    (fun z ↦ word dim (xorRegN z addr W (vwWindowN ((bits + G - 1) / G) G L R W k z)))
    cf_binders cf_assumes cf_ensures (hc.get "dim" dim) (fun g _ z ↦ cpc_P _ c g z)
    (fun g hr ↦ by
      have Gc := cf_geom (F + 4) _ (hc.amp g) hr
      exact fullKet_out1 newDefs (F + 7) dim c cfE _ (hc.get "dim" dim) g (fun z ↦
        cfE_value F hc Gc.hb Gc.hG g z))
    (fun g _ ↦ fullKet_wires newDefs (F + 7) dim _ cfE (hc.get "dim" dim))
  intro g hreq
  have Gc := cf_geom (F + 4) _ (hc.amp g) hreq
  exact cf_pair Gc.hb Gc.hG Gc.hGL Gc.hsep Gc.hfit

/-- the `geCopyFoldedWindow` row's action, read from the row alone -/
theorem cf_rowAction (F dim bits G L R W k addr : Nat) (c : Ctx)
    (hc : Binds c (cfBinds dim bits G L R W k addr)) (Gc : CFGeom dim bits G L R W addr)
    (C : BaseCom dim) (hrow : Block rwCopy newDefs (F + 7) c dim C) :
    PairAction C id
      (fun z ↦ word dim (xorRegN z addr W (vwWindowN ((bits + G - 1) / G) G L R W k z))) :=
  pairAction_of_blockR rwCopy newDefs (F + 7) dim c C (.var "z") _ _ _ cf_binders cf_assumes
    cf_ensures (hc.get "dim" dim) (fun g _ z ↦ cpc_P _ c g z)
    (fun g _ ↦ fullKet_out1 newDefs (F + 7) dim c cfE _ (hc.get "dim" dim) g (fun z ↦
      cfE_value F hc Gc.hb Gc.hG g z))
    (fun g _ ↦ fullKet_wires newDefs (F + 7) dim _ cfE (hc.get "dim" dim))
    (fun g ↦ cf_req (F + 4) _ (hc.amp g) Gc) hrow

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.cf_parsedCall
