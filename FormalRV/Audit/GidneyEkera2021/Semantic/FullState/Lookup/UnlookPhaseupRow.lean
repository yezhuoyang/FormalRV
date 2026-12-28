import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookPhaseup
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.UnlookPhaseupRow

/-!
# The parsed row of `ge2021UnlookPhaseup`

This module states the row of `ge2021UnlookPhaseup`: the `phaseBits` define
(`new_phaseBits_lookup`), the input, output and cleared words (`uppPreE`, `uppQE`, `uppHI`), and the
binders, assumes and ensures. It derives the α-row from the `maskedPhaseParity` row (`upp_blockA`,
`upp_callAction`) and reads the row's marginal action from the row alone (`upp_rowAction`).

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.UnlookPhaseupRow`.
-/

set_option autoImplicit false

/-! ### The `ge2021UnlookPhaseup` row -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Audit.SharedGadgets.FullState
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.SharedGadgets.SemanticProof (posOf tripOff)
open FormalRV.Audit.GidneyEkera2021.WordContract FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract
open Matrix

def phaseBitsParams : List String := ["W", "kL", "kH", "ppLow", "ppHigh", "tOff", "z"]

def phaseBitsBody : SExpr :=
  .sum "i" (.var "W")
    (((SExpr.app "maskedPhase" [.var "kL", .var "kH", .var "ppLow", .var "ppHigh",
        ((SExpr.var "tOff").mul ((SExpr.var "W").mul ((SExpr.lit 2).pow (.var "kL")))).add
          ((SExpr.var "i").mul ((SExpr.lit 2).pow (.var "kL"))), .var "z"]).mod (.lit 2)).mul
      ((SExpr.lit 2).pow (.var "i")))

theorem new_phaseBits_lookup : newDefs.find? (fun p => p.1 == "phaseBits") =
    some ("phaseBits", { params := phaseBitsParams, body := phaseBitsBody }) := rfl

theorem phaseBits_value (G : Nat) (c : Ctx) (A1 A2 A3 A4 A5 A6 A7 : SExpr)
    (W kL kH pl ph tv z : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (h1 : SExpr.evalF newDefs (G + 2) c A1 = (W : ℂ))
    (h2 : SExpr.evalF newDefs (G + 2) c A2 = (kL : ℂ))
    (h3 : SExpr.evalF newDefs (G + 2) c A3 = (kH : ℂ))
    (h4 : SExpr.evalF newDefs (G + 2) c A4 = (pl : ℂ))
    (h5 : SExpr.evalF newDefs (G + 2) c A5 = (ph : ℂ))
    (h6 : SExpr.evalF newDefs (G + 2) c A6 = (tv : ℂ))
    (h7 : SExpr.evalF newDefs (G + 2) c A7 = (z : ℂ)) :
    SExpr.evalF newDefs (G + 3) c (.app "phaseBits" [A1, A2, A3, A4, A5, A6, A7]) =
      (phaseBitsN W kL kH pl ph tv tb z : ℂ) := by
  rw [evalF_app_any newDefs (G + 2) c "phaseBits" "phaseBits" _ _ new_phaseBits_lookup]
  simp only [List.map_cons, List.map_nil, h1, h2, h3, h4, h5, h6, h7, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append, phaseBitsParams]
  set c' : Ctx := { c with vars := [("W", (W : ℂ)), ("kL", (kL : ℂ)), ("kH", (kH : ℂ)),
    ("ppLow", (pl : ℂ)), ("ppHigh", (ph : ℂ)), ("tOff", (tv : ℂ)), ("z", (z : ℂ))] ++ c.vars }
  refine (evalF_sum_nat newDefs (G + 2) c' "i" (.var "W") _ W
    (fun i ↦ mpfCount kL kH pl ph (tripOff W kL tv i) tb z % 2 * 2 ^ i)
    (by rw [evalF_var_any]; exact toN_natCast W) (fun i _ ↦ ?_)).trans ?_
  · have vr : ∀ (s : String) (x : Nat), (c'.withVar "i" (i : ℂ)).lookupVar s = (x : ℂ) → ∀ fu,
        SExpr.evalF newDefs fu (c'.withVar "i" (i : ℂ)) (.var s) = (x : ℂ) :=
      fun s x h fu ↦ valN_var _ _ _ _ _ h
    have hv : ∀ (s : String) (x : Nat), c'.lookupVar s = (x : ℂ) → s ≠ "i" → ∀ fu,
        SExpr.evalF newDefs fu (c'.withVar "i" (i : ℂ)) (.var s) = (x : ℂ) :=
      fun s x h hs fu ↦ vr s x (lk_ne _ (Ne.symm hs) h) fu
    have hi := vr "i" i (lookupVar_withVar_shadows _ _ _)
    have hkL := hv "kL" kL rfl (by decide)
    have hW := hv "W" W rfl (by decide)
    exact evalF_mul_nat _ _ _ _ _ _ _
      (valN_mod _ _ _ _ _ _ 2
        (maskedPhase_valueD newDefs new_maskedPhase_lookup new_bit_lookup G _ _ _ _ _ _ _ kL kH pl
          ph (tripOff W kL tv i) z tb harr
          (hkL _) (hv "kH" kH rfl (by decide) _) (hv "ppLow" pl rfl (by decide) _)
          (hv "ppHigh" ph rfl (by decide) _)
          (evalF_add_nat _ _ _ _ _ _ _
            (evalF_mul_nat _ _ _ _ _ _ _ (hv "tOff" tv rfl (by decide) _)
              (evalF_mul_nat _ _ _ _ _ _ _ (hW _)
              (valN_pow _ _ _ _ _ 2 kL (evalF_lit_any _ _ _ _) (hkL _))))
            (evalF_mul_nat _ _ _ _ _ _ _ (hi _)
              (valN_pow _ _ _ _ _ 2 kL (evalF_lit_any _ _ _ _) (hkL _))))
          (hv "z" z rfl (by decide) _))
        (evalF_lit_any _ _ _ _) (by decide))
      (valN_pow _ _ _ _ _ 2 i (evalF_lit_any _ _ _ _) (hi _))
  · unfold phaseBitsN maskN
    congr 2
    apply List.map_congr_left
    intro i _
    simp

def uppPreE : SExpr :=
  .app "posSet" [.var "W", .app "setReg" [.var "z", .var "cb", .var "W", .lit 0], .var "posBase",
    .var "posStride", .var "segLen", .var "segStride",
    .app "phaseBits" [.var "W", .var "kL", .var "kH", .var "ppLow", .var "ppHigh", .var "tOff",
      .var "z"]]

def uppQE : SExpr :=
  .app "posSet" [.var "W", .var "z", .var "posBase", .var "posStride", .var "segLen",
    .var "segStride", .lit 0]

def uppHI : SExpr := (SExpr.var "cb").add (.var "W")

/-- the row at one record index: its α binder alone -/
def uppA : SpecBlock := { newUPP with binders := [("α", none)] }

theorem upp_binders : newUPP.binders = [("i", some (.var "W")), ("α", none)] := rfl
theorem uppA_binders : uppA.binders = [("α", none)] := rfl
theorem upp_assumes : newUPP.assumes = some { ket := fullKet uppPreE } := rfl
theorem upp_ensures : newUPP.ensures = some { ket := gapKet (.var "cb") uppHI uppQE } := rfl

abbrev uppBinds (dim W pb ps sl ss kL kH pl ph tv cb : Nat) : List (String × Nat) :=
  [("dim", dim), ("W", W), ("posBase", pb), ("posStride", ps), ("segLen", sl),
    ("segStride", ss), ("kL", kL), ("kH", kH), ("ppLow", pl), ("ppHigh", ph), ("tOff", tv),
    ("cb", cb)]

theorem uppPreE_value (F : Nat) (cc : Ctx) {dim W pb ps sl ss kL kH pl ph tv cb z : Nat}
    {tb : Nat → Nat} (h : Binds cc (uppBinds dim W pb ps sl ss kL kH pl ph tv cb))
    (harr : ∀ j, cc.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hsl : 0 < sl) :
    SExpr.evalF newDefs (F + 2 * W + 5) cc uppPreE =
      (uppPreN W pb ps sl ss kL kH pl ph tv cb tb z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  exact posSet_value F cc _ _ _ _ _ _ _ W (setRegN z cb W 0) pb ps sl ss _ hsl
    (v _ _ (h.get "W" W) _)
    (setReg_value newDefs new_setReg_lookup (F + 2 * W + 3) cc _ _ _ _ z cb W 0 (v _ _ hz _)
      (v _ _ (h.get "cb" cb) _) (v _ _ (h.get "W" W) _) (evalF_lit_any _ _ _ _))
    (v _ _ (h.get "posBase" pb) _) (v _ _ (h.get "posStride" ps) _)
    (v _ _ (h.get "segLen" sl) _) (v _ _ (h.get "segStride" ss) _)
    (phaseBits_value (F + 2 * W + 1) cc _ _ _ _ _ _ _ W kL kH pl ph tv z tb harr
      (v _ _ (h.get "W" W) _) (v _ _ (h.get "kL" kL) _) (v _ _ (h.get "kH" kH) _)
      (v _ _ (h.get "ppLow" pl) _) (v _ _ (h.get "ppHigh" ph) _) (v _ _ (h.get "tOff" tv) _)
      (v _ _ hz _))

theorem uppQE_value (F : Nat) (cc : Ctx) {dim W pb ps sl ss kL kH pl ph tv cb z : Nat}
    (h : Binds cc (uppBinds dim W pb ps sl ss kL kH pl ph tv cb))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hsl : 0 < sl) :
    SExpr.evalF newDefs (F + 2 * W + 5) cc uppQE = (uppQN W pb ps sl ss z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  exact posSet_value F cc _ _ _ _ _ _ _ W z pb ps sl ss 0 hsl (v _ _ (h.get "W" W) _)
    (v _ _ hz _) (v _ _ (h.get "posBase" pb) _) (v _ _ (h.get "posStride" ps) _)
    (v _ _ (h.get "segLen" sl) _) (v _ _ (h.get "segStride" ss) _) (evalF_lit_any _ _ _ _)

/-- the requires, decoded -/
theorem upp_geom (F : Nat) (c : Ctx) {dim W pb ps sl ss kL kH pl ph tv cb : Nat}
    (hc : Binds c (uppBinds dim W pb ps sl ss kL kH pl ph tv cb))
    (hr : SProp'.holds newDefs (F + 1) c newUPP.requires) :
    UPPGeom dim W pb ps sl ss kL kH pl ph cb := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hsl := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "segLen" sl) _) h2
  have hW : toN (SExpr.evalF newDefs (F + 1) c (.var "W")) = W :=
    valN_toN (v _ _ _ (hc.get "W" W) _)
  -- the position wire at a context binding one more variable
  have pw : ∀ (c' : Ctx) (m : String) (i : Nat),
      Binds c' (uppBinds dim W pb ps sl ss kL kH pl ph tv cb) →
      c'.lookupVar m = (i : ℂ) →
      SExpr.evalF newDefs (F + 1) c' (.app "posWire" [.var "posBase", .var "posStride",
        .var "segLen", .var "segStride", .var m]) = (posWireN pb ps sl ss i : ℂ) := by
    intro c' m i hc' hm
    exact posWire_valueN F c' _ _ _ _ _ pb ps sl ss i hsl (v _ _ _ (hc'.get "posBase" pb) _)
      (v _ _ _ (hc'.get "posStride" ps) _) (v _ _ _ (hc'.get "segLen" sl) _)
      (v _ _ _ (hc'.get "segStride" ss) _) (v _ _ _ hm _)
  have hb : ∀ (c' : Ctx) (s : String), Binds c' (uppBinds dim W pb ps sl ss kL kH pl ph tv cb) →
      s ∉ ["dim", "W", "posBase", "posStride", "segLen", "segStride", "kL", "kH", "ppLow",
        "ppHigh", "tOff", "cb"] → ∀ x : ℂ, Binds (c'.withVar s x)
          (uppBinds dim W pb ps sl ss kL kH pl ph tv cb) := by
    intro c' s hc' hs x
    exact hc'.bind s (fun p hp he ↦ hs (by rw [← he]; exact List.mem_map_of_mem hp)) x
  refine ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) h1, hsl,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "posStride" ps) _) h3,
    ?_, ?_, ?_, ?_,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppLow" pl) _)
      (valN_pow _ _ _ _ _ 2 kL (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "kL" kL) _)))
      (v _ _ _ (hc.get "ppHigh" ph) _) h8,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _)
      (valN_pow _ _ _ _ _ 2 kH (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "kH" kH) _)))
      (v _ _ _ (hc.get "dim" dim) _) h9,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _)
      (valN_pow _ _ _ _ _ 2 kH (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "kH" kH) _)))
      (v _ _ _ (hc.get "cb" cb) _) h10, ?_,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "cb" cb) _)
      (v _ _ _ (hc.get "W" W) _)) (v _ _ _ (hc.get "dim" dim) _) h12⟩
  · intro i j hi hj hij
    have hcm := hb _ "m" hc (by decide) (i : ℂ)
    have hcn := hb _ "n" hcm (by decide) (j : ℂ)
    have hm : ((c.withVar "m" (i : ℂ)).withVar "n" (j : ℂ)).lookupVar "m" = (i : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have hn : ((c.withVar "m" (i : ℂ)).withVar "n" (j : ℂ)).lookupVar "n" = (j : ℂ) :=
      lookupVar_withVar_shadows _ _ _
    have h := h4 i (by rw [hW]; exact hi) j
      (by rw [valN_toN (v _ _ _ (hcm.get "W" W) _)]; exact hj)
      (holds_ne _ _ _ _ _ _ _ (v _ _ _ hm _) (v _ _ _ hn _) hij)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "m" i hcn hm) (pw _ "n" j hcn hn) h
  · intro m hm S hS
    have hcm := hb _ "m" hc (by decide) (m : ℂ)
    have hcS := hb _ "S" hcm (by decide) (S : ℂ)
    have hmv : ((c.withVar "m" (m : ℂ)).withVar "S" (S : ℂ)).lookupVar "m" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have h := h5 m (by rw [hW]; exact hm) S
      (by rw [valN_toN (valN_pow _ _ _ _ _ 2 kL (evalF_lit_any _ _ _ _)
        (v _ _ _ (hcm.get "kL" kL) _))]; exact hS)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "m" m hcS hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcS.get "ppLow" pl) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) h
  · intro m hm S hS
    have hcm := hb _ "m" hc (by decide) (m : ℂ)
    have hcS := hb _ "S" hcm (by decide) (S : ℂ)
    have hmv : ((c.withVar "m" (m : ℂ)).withVar "S" (S : ℂ)).lookupVar "m" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have h := h6 m (by rw [hW]; exact hm) S
      (by rw [valN_toN (valN_pow _ _ _ _ _ 2 kH (evalF_lit_any _ _ _ _)
        (v _ _ _ (hcm.get "kH" kH) _))]; exact hS)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "m" m hcS hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcS.get "ppHigh" ph) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) h
  · intro m hm
    have hcm := hb _ "m" hc (by decide) (m : ℂ)
    exact lt_of_holds _ _ _ _ _ _ _ (pw _ "m" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "dim" dim) _) (h7 m (by rw [hW]; exact hm))
  · intro m hm
    have hcm := hb _ "m" hc (by decide) (m : ℂ)
    exact lt_of_holds _ _ _ _ _ _ _ (pw _ "m" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "cb" cb) _) (h11 m (by rw [hW]; exact hm))

/-- the requires, from the geometry -/
theorem upp_req (F : Nat) (c : Ctx) {dim W pb ps sl ss kL kH pl ph tv cb : Nat}
    (hc : Binds c (uppBinds dim W pb ps sl ss kL kH pl ph tv cb))
    (G : UPPGeom dim W pb ps sl ss kL kH pl ph cb) :
    SProp'.holds newDefs (F + 1) c newUPP.requires := by
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hW : toN (SExpr.evalF newDefs (F + 1) c (.var "W")) = W :=
    valN_toN (v _ _ _ (hc.get "W" W) _)
  have pw : ∀ (c' : Ctx) (m : String) (i : Nat),
      Binds c' (uppBinds dim W pb ps sl ss kL kH pl ph tv cb) →
      c'.lookupVar m = (i : ℂ) →
      SExpr.evalF newDefs (F + 1) c' (.app "posWire" [.var "posBase", .var "posStride",
        .var "segLen", .var "segStride", .var m]) = (posWireN pb ps sl ss i : ℂ) := by
    intro c' m i hc' hm
    exact posWire_valueN F c' _ _ _ _ _ pb ps sl ss i G.hsl (v _ _ _ (hc'.get "posBase" pb) _)
      (v _ _ _ (hc'.get "posStride" ps) _) (v _ _ _ (hc'.get "segLen" sl) _)
      (v _ _ _ (hc'.get "segStride" ss) _) (v _ _ _ hm _)
  have hb : ∀ (c' : Ctx) (s : String), Binds c' (uppBinds dim W pb ps sl ss kL kH pl ph tv cb) →
      s ∉ ["dim", "W", "posBase", "posStride", "segLen", "segStride", "kL", "kH", "ppLow",
        "ppHigh", "tOff", "cb"] → ∀ x : ℂ, Binds (c'.withVar s x)
          (uppBinds dim W pb ps sl ss kL kH pl ph tv cb) := by
    intro c' s hc' hs x
    exact hc'.bind s (fun p hp he ↦ hs (by rw [← he]; exact List.mem_map_of_mem hp)) x
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) G.hW,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "segLen" sl) _) G.hsl,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "posStride" ps) _) G.hps,
    ?_, ?_, ?_, ?_,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppLow" pl) _)
      (valN_pow _ _ _ _ _ 2 kL (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "kL" kL) _)))
      (v _ _ _ (hc.get "ppHigh" ph) _) G.hlh,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _)
      (valN_pow _ _ _ _ _ 2 kH (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "kH" kH) _)))
      (v _ _ _ (hc.get "dim" dim) _) G.hhd,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _)
      (valN_pow _ _ _ _ _ 2 kH (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "kH" kH) _)))
      (v _ _ _ (hc.get "cb" cb) _) G.hhc, ?_,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "cb" cb) _)
      (v _ _ _ (hc.get "W" W) _)) (v _ _ _ (hc.get "dim" dim) _) G.hcbd⟩
  · intro i hi j hj hij
    rw [hW] at hi
    have hcm := hb _ "m" hc (by decide) (i : ℂ)
    rw [valN_toN (v _ _ _ (hcm.get "W" W) _)] at hj
    have hcn := hb _ "n" hcm (by decide) (j : ℂ)
    have hm : ((c.withVar "m" (i : ℂ)).withVar "n" (j : ℂ)).lookupVar "m" = (i : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have hn : ((c.withVar "m" (i : ℂ)).withVar "n" (j : ℂ)).lookupVar "n" = (j : ℂ) :=
      lookupVar_withVar_shadows _ _ _
    exact holds_ne _ _ _ _ _ _ _ (pw _ "m" i hcn hm) (pw _ "n" j hcn hn)
      (G.hinj i j hi hj (ne_of_holds _ _ _ _ _ _ _ (v _ _ _ hm _) (v _ _ _ hn _) hij))
  · intro m hm S hS
    rw [hW] at hm
    have hcm := hb _ "m" hc (by decide) (m : ℂ)
    rw [valN_toN (valN_pow _ _ _ _ _ 2 kL (evalF_lit_any _ _ _ _)
      (v _ _ _ (hcm.get "kL" kL) _))] at hS
    have hcS := hb _ "S" hcm (by decide) (S : ℂ)
    have hmv : ((c.withVar "m" (m : ℂ)).withVar "S" (S : ℂ)).lookupVar "m" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    exact holds_ne _ _ _ _ _ _ _ (pw _ "m" m hcS hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcS.get "ppLow" pl) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) (G.hlo m hm S hS)
  · intro m hm S hS
    rw [hW] at hm
    have hcm := hb _ "m" hc (by decide) (m : ℂ)
    rw [valN_toN (valN_pow _ _ _ _ _ 2 kH (evalF_lit_any _ _ _ _)
      (v _ _ _ (hcm.get "kH" kH) _))] at hS
    have hcS := hb _ "S" hcm (by decide) (S : ℂ)
    have hmv : ((c.withVar "m" (m : ℂ)).withVar "S" (S : ℂ)).lookupVar "m" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    exact holds_ne _ _ _ _ _ _ _ (pw _ "m" m hcS hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcS.get "ppHigh" ph) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) (G.hhi m hm S hS)
  · intro m hm
    rw [hW] at hm
    have hcm := hb _ "m" hc (by decide) (m : ℂ)
    exact holds_lt _ _ _ _ _ _ _ (pw _ "m" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "dim" dim) _) (G.hdim m hm)
  · intro m hm
    rw [hW] at hm
    have hcm := hb _ "m" hc (by decide) (m : ℂ)
    exact holds_lt _ _ _ _ _ _ _ (pw _ "m" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "cb" cb) _) (G.hcb m hm)

/-- the α-row of `ge2021UnlookPhaseup`, from `maskedPhaseParity`'s row -/
theorem upp_blockA (F dim W pb ps sl ss kL kH pl ph tv cb : Nat) (tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (uppBinds dim W pb ps sl ss kL kH pl ph tv cb))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (Cq : BaseCom dim)
    (hCq : UPPGeom dim W pb ps sl ss kL kH pl ph cb → ∀ r, r < 2 ^ W →
      PairAction Cq (fun z ↦ setRegN z cb W r)
        (fun z ↦ ((-1 : ℂ) ^ parN W kL kH pl ph tv tb r z) • word dim (setRegN z cb W r))) :
    Block uppA newDefs (F + 2 * W + 5) c dim
      (Com.useq (relLoop0 (posOf pb ps sl ss) cb W) Cq) := by
  have hx := fun g z ↦ hc.word (by simp) g z
  by_cases hG : UPPGeom dim W pb ps sl ss kL kH pl ph cb
  · exact block_of_margAction uppA newDefs (F + 2 * W + 5) dim c _ uppPreE (.var "cb") uppHI
      uppQE (uppPreN W pb ps sl ss kL kH pl ph tv cb tb) (uppQN W pb ps sl ss) cb (cb + W)
      uppA_binders upp_assumes upp_ensures (hc.get "dim" dim) (by omega) hG.hcbd
      (fun g _ z ↦ uppPreE_value F _ (hx g z) harr (wordVar c g z) hG.hsl)
      (fun g _ z ↦ uppQE_value F _ (hx g z) (wordVar c g z) hG.hsl)
      (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
      (fun g _ z ↦ evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
        (valN_var _ _ _ _ _ ((hx g z).get "W" W)))
      (fun _ _ ↦ upp_margAction hG Cq (hCq hG))
  · exact block_of_not_req uppA newDefs (F + 2 * W + 5) dim c _ uppA_binders
      (fun g hr ↦ hG (upp_geom (F + 2 * W + 4) _ (hc.amp g) hr))

/-- the parity call's row, as the pair actions the phaseup reads -/
theorem upp_callAction (F dim W pb ps sl ss kL kH pl ph tv cb : Nat) (tb : Nat → Nat) (c : Ctx)
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (Cq : BaseCom dim)
    (hrow : Block newMPP newDefs (F + 3) (bindCtx c (mppBinds dim W kL kH pl ph tv cb)) dim Cq) :
    UPPGeom dim W pb ps sl ss kL kH pl ph cb → ∀ r, r < 2 ^ W →
      PairAction Cq (fun z ↦ setRegN z cb W r)
        (fun z ↦ ((-1 : ℂ) ^ parN W kL kH pl ph tv tb r z) • word dim (setRegN z cb W r)) :=
  fun G r hr ↦ mpp_rowAction F dim W kL kH pl ph tv cb tb _ (mppCtx_binds c dim W kL kH pl ph tv cb)
    harr G.hlh G.hhc G.hcbd Cq hrow r hr

/-- the `ge2021UnlookPhaseup` row's marginal action, read from the row alone -/
theorem upp_rowAction (F dim W pb ps sl ss kL kH pl ph tv cb : Nat) (tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (uppBinds dim W pb ps sl ss kL kH pl ph tv cb))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : UPPGeom dim W pb ps sl ss kL kH pl ph cb)
    (hreq : ∀ g, SProp'.holds newDefs (F + 2 * W + 5)
      (ampCtx (c.withVar "i" ((0 : Nat) : ℂ)) g) newUPP.requires)
    (C : BaseCom dim) (hrow : Block newUPP newDefs (F + 2 * W + 5) c dim C) :
    MargAction C (uppPreN W pb ps sl ss kL kH pl ph tv cb tb)
      (restWires dim (gapWires dim cb (cb + W)))
      (fun z ↦ setRegN (uppQN W pb ps sl ss z) cb (cb + W - cb) 0) := by
  have hc0 := hc.bind "i" (by simp) ((0 : Nat) : ℂ)
  have hx := fun g z ↦ hc0.word (by simp) g z
  have hW : toN (SExpr.evalF newDefs (F + 2 * W + 5) c (.var "W")) = W :=
    valN_toN (valN_var _ _ _ _ _ (hc.get "W" W))
  have hrow0 := (block_idx upp_binders).mp hrow 0 (by rw [hW]; exact G.hW)
  exact margAction_of_gapBlock uppA newDefs (F + 2 * W + 5) dim _ C uppPreE (.var "cb") uppHI
    uppQE (uppPreN W pb ps sl ss kL kH pl ph tv cb tb) (uppQN W pb ps sl ss) cb (cb + W)
    uppA_binders upp_assumes upp_ensures (hc0.get "dim" dim) (by omega) G.hcbd
    (fun g _ z ↦ uppPreE_value F _ (hx g z) harr (wordVar _ g z) G.hsl)
    (fun g _ z ↦ uppQE_value F _ (hx g z) (wordVar _ g z) G.hsl)
    (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
    (fun g _ z ↦ evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
      (valN_var _ _ _ _ _ ((hx g z).get "W" W)))
    hreq hrow0

#verify_clean upp_req
#verify_clean upp_blockA
#verify_clean upp_callAction
#verify_clean upp_rowAction

end FormalRV.Audit.GidneyEkera2021.FullState
