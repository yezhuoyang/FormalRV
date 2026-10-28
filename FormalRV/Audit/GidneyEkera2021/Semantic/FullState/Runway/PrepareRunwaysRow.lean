import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.PrepareRunways
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.Row

/-!
# The parsed row of `gePrepareRunways`

This module states the row of `gePrepareRunways` (`prPE`, `prE`, `prQk`, with its binders, assumes and
ensures), decodes its `requires` (`pr_geom`, `pr_req`), and proves the parsed call from its two calls'
rows (`pr_parsedCall`) with the output column `prOut` and the row's action `pr_rowAction`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `gePrepareRunways`: the parsed row, from its two calls' rows -/

namespace GERunway

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open CxGenvCongr FormalRV.QParamSpec.QParamSpec.DefCongr
open GEFullStatePilot GEWordContract

open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
/-! ### Pins -/

def prZW : SExpr :=
  .app "prepZeroWord" [(SExpr.var "bits").add (.var "cm"), .var "regBase", .var "accBase",
    .var "addBase", .var "z"]

def prWidth : SExpr := pieceCountE.mul ((SExpr.var "gSep").add (.var "cm"))

def prPE : SExpr := .app "setReg" [prZW, .var "regBase", prWidth, .lit 0]

def prN : SExpr := pieceCountE.mul (.var "cm")

def prE : SExpr :=
  .app "setReg" [prZW, .var "regBase", prWidth,
    .app "rwEnc" [.var "bits", .var "gSep", .var "cm",
      (SExpr.var "k").add ((SExpr.mod (.var "t") ((SExpr.lit 2).pow (.var "cm"))).mul (.var "N")),
      SExpr.shr (.var "t") (.var "cm")]]

def prQk : Ket := .sum "z" ((SExpr.lit 2).pow (.var "dim")) (fullKet2Body "t" prN (ampE prN) prE)

theorem pr_binders : rwPrep.binders = [("α", none)] := rfl
theorem pr_assumes : rwPrep.assumes = some { ket := fullKet prPE } := rfl
theorem pr_ensures : rwPrep.ensures = some { ket := prQk } := rfl

abbrev prBinds (dim bits cm N Ninv k gSep reg acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("cm", cm), ("N", N), ("Ninv", Ninv), ("k", k),
    ("gSep", gSep), ("regBase", reg), ("accBase", acc), ("addBase", add)]

structure PrLk (cc : Ctx) (bits cm N Ninv k gSep reg acc add : Nat) : Prop where
  bits : cc.lookupVar "bits" = (bits : ℂ)
  cm : cc.lookupVar "cm" = (cm : ℂ)
  N : cc.lookupVar "N" = (N : ℂ)
  Ninv : cc.lookupVar "Ninv" = (Ninv : ℂ)
  k : cc.lookupVar "k" = (k : ℂ)
  gSep : cc.lookupVar "gSep" = (gSep : ℂ)
  reg : cc.lookupVar "regBase" = (reg : ℂ)
  acc : cc.lookupVar "accBase" = (acc : ℂ)
  add : cc.lookupVar "addBase" = (add : ℂ)

theorem prLk_of {c : Ctx} {dim bits cm N Ninv k gSep reg acc add : Nat}
    (hc : Binds c (prBinds dim bits cm N Ninv k gSep reg acc add)) :
    PrLk c bits cm N Ninv k gSep reg acc add :=
  ⟨hc.get "bits" bits, hc.get "cm" cm, hc.get "N" N, hc.get "Ninv" Ninv, hc.get "k" k,
    hc.get "gSep" gSep, hc.get "regBase" reg, hc.get "accBase" acc, hc.get "addBase" add⟩

theorem PrLk.bind {cc : Ctx} {bits cm N Ninv k gSep reg acc add : Nat}
    (h : PrLk cc bits cm N Ninv k gSep reg acc add) (v : String)
    (hv : v ∉ ["bits", "cm", "N", "Ninv", "k", "gSep", "regBase", "accBase", "addBase"])
    (x : ℂ) : PrLk (cc.withVar v x) bits cm N Ninv k gSep reg acc add := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  exact ⟨lk_ne _ hv.1 h.bits, lk_ne _ hv.2.1 h.cm, lk_ne _ hv.2.2.1 h.N, lk_ne _ hv.2.2.2.1 h.Ninv,
    lk_ne _ hv.2.2.2.2.1 h.k, lk_ne _ hv.2.2.2.2.2.1 h.gSep, lk_ne _ hv.2.2.2.2.2.2.1 h.reg,
    lk_ne _ hv.2.2.2.2.2.2.2.1 h.acc, lk_ne _ hv.2.2.2.2.2.2.2.2 h.add⟩

/-! ### Values -/

section Values

variable {cc : Ctx} {bits cm N Ninv k gSep reg acc add : Nat}
  (h : PrLk cc bits cm N Ninv k gSep reg acc add) (hg : 0 < gSep)
include h hg

omit hg in
theorem prZW_value (F : Nat) {z : Nat} (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 4) cc prZW = (prepZeroN (bits + cm) reg acc add z : ℂ) := by
  unfold prZW
  rw [evalF_app_any newDefs (F + 3) cc "prepZeroWord" "prepZeroWord" _ _ new_prepZero_lookup]
  simp only [List.map_cons, List.map_nil,
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.cm),
    valN_var _ _ _ _ _ h.reg, valN_var _ _ _ _ _ h.acc, valN_var _ _ _ _ _ h.add,
    valN_var _ _ _ _ _ hz, prepZeroParams, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  set c' : Ctx := { cc with vars := ("bits", ((bits + cm : Nat) : ℂ)) :: ("regBase", (reg : ℂ)) ::
    ("accBase", (acc : ℂ)) :: ("addBase", (add : ℂ)) :: ("z", (z : ℂ)) :: cc.vars }
  have v := fun (s : String) (x : Nat) (h : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x h
  unfold prepZeroBody prepZeroN
  exact setReg_value newDefs new_setReg_lookup (F + 2) c' _ _ _ _ _ add (bits + cm + 1) 0
    (setReg_value newDefs new_setReg_lookup (F + 1) c' _ _ _ _ _ acc (bits + cm) 0
      (setReg_value newDefs new_setReg_lookup F c' _ _ _ _ z reg (bits + cm) 0
        (v "z" z rfl _) (v "regBase" reg rfl _) (v "bits" (bits + cm) rfl _) (evalF_lit_any _ _ _ _))
      (v "accBase" acc rfl _) (v "bits" (bits + cm) rfl _) (evalF_lit_any _ _ _ _))
    (v "addBase" add rfl _) (evalF_add_nat _ _ _ _ _ _ _ (v "bits" (bits + cm) rfl _)
      (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _)

theorem prWidth_value (F : Nat) :
    SExpr.evalF newDefs (F + 2) cc prWidth =
      (((bits + gSep - 1) / gSep * (gSep + cm) : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ _ _ (pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup F cc
    _ _ bits gSep (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.gSep) hg)
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.gSep) (valN_var _ _ _ _ _ h.cm))

theorem prN_value (F : Nat) :
    SExpr.evalF newDefs (F + 2) cc prN = (((bits + gSep - 1) / gSep * cm : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ _ _ (pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup F cc
    _ _ bits gSep (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.gSep) hg)
    (valN_var _ _ _ _ _ h.cm)

theorem prPE_value (F : Nat) {z : Nat} (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 5) cc prPE = (prZ0N bits cm gSep reg acc add z : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 4) cc _ _ _ _ _ reg _ 0 (prZW_value h F hz)
    (valN_var _ _ _ _ _ h.reg) (prWidth_value h hg (F + 2)) (evalF_lit_any _ _ _ _)

theorem prE_value (F : Nat) {z t : Nat} (hz : cc.lookupVar "z" = (z : ℂ))
    (ht : cc.lookupVar "t" = (t : ℂ)) :
    SExpr.evalF newDefs (F + 9) cc prE = (prOutN bits cm gSep N k reg acc add z t : ℂ) := by
  have hc2 : SExpr.evalF newDefs (F + 7) cc ((SExpr.lit 2).pow (.var "cm")) = ((2 ^ cm : Nat) :
      ℂ) :=
    valN_pow _ _ _ _ _ 2 cm (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.cm)
  have hg' : SExpr.evalF newDefs (F + 7) cc
      ((SExpr.var "k").add ((SExpr.mod (.var "t") ((SExpr.lit 2).pow (.var "cm"))).mul
        (.var "N"))) = ((k + t % 2 ^ cm * N : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.k) (evalF_mul_nat _ _ _ _ _ _ _
      (valN_mod _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ht) hc2 (Nat.two_pow_pos _))
      (valN_var _ _ _ _ _ h.N))
  have hsh : SExpr.evalF newDefs (F + 7) cc (SExpr.shr (.var "t") (.var "cm")) =
      ((t / 2 ^ cm : Nat) : ℂ) := valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ht)
        (valN_var _ _ _ _ _ h.cm)
  exact setReg_value newDefs new_setReg_lookup (F + 8) cc _ _ _ _ _ reg _ _
    (prZW_value h (F + 4) hz) (valN_var _ _ _ _ _ h.reg) (prWidth_value h hg (F + 6))
    (rwEnc_value newDefs new_rwEnc_lookup new_rwPiece_lookup new_rwUpper_lookup new_rwDigit_lookup
      new_pieceCount_lookup new_ceilDiv_lookup F cc _ _ _ _ _ bits gSep cm _ _ hg
      (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.gSep) (valN_var _ _ _ _ _ h.cm) hg' hsh)

end Values

theorem pr_geom (F : Nat) (c : Ctx) {dim bits cm N Ninv k gSep reg acc add : Nat}
    (hc : Binds c (prBinds dim bits cm N Ninv k gSep reg acc add))
    (hr : SProp'.holds newDefs (F + 2) c rwPrep.requires) :
    PrGeom dim bits cm gSep N Ninv k reg acc add := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hr
  have h := prLk_of hc
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦
    valN_var newDefs (F + 2) c s x hs
  have vb := v _ _ h.bits
  have vc := v _ _ h.cm
  have vN := v _ _ h.N
  have vi := v _ _ h.Ninv
  have vg := v _ _ h.gSep
  have hcm := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vc h1
  have hcg := lt_of_holds _ _ _ _ _ _ _ vc vg h2
  have vM := valN_pow newDefs (F + 2) c _ _ 2 (bits + cm) (evalF_lit_any _ _ _ _)
    (evalF_add_nat _ _ _ _ _ _ _ vb vc)
  exact ⟨hcm, hcg, lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vb h3,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ h.k) vN h4,
    eq_of_holds _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ vN (evalF_lit_any _ _ _ _) (by decide))
      (evalF_lit_any _ _ _ _) h5,
    lt_of_holds _ _ _ _ _ _ _ vN (valN_pow _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) vb) h6,
    eq_of_holds _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vN vi) vM
      (Nat.two_pow_pos _)) (evalF_lit_any _ _ _ _) h7,
    lt_of_holds _ _ _ _ _ _ _ vi vM h8,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.reg) (prWidth_value h (by omega) F))
      (v _ _ h.acc) h9,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.acc) vb) vc)
      (v _ _ h.add) h10,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.add) vb) vc) (evalF_lit_any _ _ _ _))
      (v _ _ (hc.get "dim" dim)) h11⟩

theorem pr_req (F : Nat) (c : Ctx) {dim bits cm N Ninv k gSep reg acc add : Nat}
    (hc : Binds c (prBinds dim bits cm N Ninv k gSep reg acc add))
    (G : PrGeom dim bits cm gSep N Ninv k reg acc add) :
    SProp'.holds newDefs (F + 2) c rwPrep.requires := by
  have h := prLk_of hc
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦
    valN_var newDefs (F + 2) c s x hs
  have vb := v _ _ h.bits
  have vc := v _ _ h.cm
  have vN := v _ _ h.N
  have vi := v _ _ h.Ninv
  have vg := v _ _ h.gSep
  have vM := valN_pow newDefs (F + 2) c _ _ 2 (bits + cm) (evalF_lit_any _ _ _ _)
    (evalF_add_nat _ _ _ _ _ _ _ vb vc)
  have hgp : 0 < gSep := by have := G.hcm; have := G.hcg; omega
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vc G.hcm, holds_lt _ _ _ _ _ _ _ vc vg G.hcg,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vb G.hb, holds_lt _ _ _ _ _ _ _ (v _ _ h.k) vN G.hk,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ vN (evalF_lit_any _ _ _ _) (by decide))
      (evalF_lit_any _ _ _ _) G.hodd,
    holds_lt _ _ _ _ _ _ _ vN (valN_pow _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) vb) G.hN,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vN vi) vM
      (Nat.two_pow_pos _)) (evalF_lit_any _ _ _ _) G.hinv,
    holds_lt _ _ _ _ _ _ _ vi vM G.hNi,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.reg) (prWidth_value h hgp F))
      (v _ _ h.acc) G.hra,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.acc) vb) vc)
      (v _ _ h.add) G.hac,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.add) vb) vc) (evalF_lit_any _ _ _ _))
      (v _ _ (hc.get "dim" dim)) G.hfit⟩

/-- the output column of the row -/
noncomputable def prOut (dim bits cm gSep N k reg acc add : Nat) (z : Nat) : Vec dim :=
  hadS ((bits + gSep - 1) / gSep * cm) •
    ∑ t ∈ Finset.range (2 ^ ((bits + gSep - 1) / gSep * cm)),
      word dim (prOutN bits cm gSep N k reg acc add z t)

theorem pr_Q (F : Nat) (c : Ctx) {dim bits cm N Ninv k gSep reg acc add : Nat}
    (hc : Binds c (prBinds dim bits cm N Ninv k gSep reg acc add)) (g : Nat → ℂ)
    (hg : 0 < gSep) :
    Ket.toVec newDefs (F + 9) (ampCtx c g) dim prQk = outKet dim (prOut dim bits cm gSep N k reg
      acc add) g := by
  have ha := hc.amp g
  unfold prQk
  rw [fullKet2_toVec newDefs (F + 9) dim _ "t" prN (ampE prN) prE _
    (hadS ((bits + gSep - 1) / gSep * cm))
    (fun z t ↦ prOutN bits cm gSep N k reg acc add z t) (by decide)
    (ha.get "dim" dim) (fun z ↦ prN_value (prLk_of (hc.word (by simp) g z)) hg (F + 7))
    (fun z t ↦ ampE_value newDefs _ _ prN _ z (prN_value ((prLk_of (hc.word (by simp) g z)).bind
      "t" (by simp) _) hg (F + 7)) (lk_ne _ (by decide) (wordVar c g z)))
    (fun z t ↦ prE_value ((prLk_of (hc.word (by simp) g z)).bind "t" (by simp) _) hg F
      (lk_ne _ (by decide) (wordVar c g z)) (lookupVar_withVar_shadows _ _ _))]
  exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp]; rfl)

theorem pr_Qw (F : Nat) (c : Ctx) {dim bits cm N Ninv k gSep reg acc add : Nat}
    (hc : Binds c (prBinds dim bits cm N Ninv k gSep reg acc add)) (g : Nat → ℂ)
    (hg : 0 < gSep) :
    restWires dim (Ket.wires newDefs (F + 9) (ampCtx c g) prQk) = [] := by
  have hN := prN_value (prLk_of (hc.word (by simp) g 0)) hg (F + 7)
  rw [Nat.cast_zero] at hN
  exact fullKet2_wires newDefs (F + 9) dim _ "t" _ _ prE _ (by decide) ((hc.amp g).get "dim" dim) hN

theorem pr_gpos {dim bits cm gSep N Ninv k reg acc add : Nat}
    (G : PrGeom dim bits cm gSep N Ninv k reg acc add) : 0 < gSep := by
  have := G.hcm; have := G.hcg; omega

/-- **`gePrepareRunways` FROM ITS TWO CALLS' ROWS.** -/
theorem pr_parsedCall (F dim bits cm N Ninv k gSep reg acc add : Nat) (c : Ctx)
    (hc : Binds c (prBinds dim bits cm N Ninv k gSep reg acc add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 22) env
        (Circ.call "gePrepareRunways" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N, GExpr.lit Ninv,
          GExpr.lit k, GExpr.lit gSep, GExpr.lit reg, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block rwPrep newDefs (F + 9) c dim C := by
  have h1 : Binds (bindCtx c (cosetBinds dim (bits + cm) cm N Ninv k reg acc add))
      (cosetBinds dim (bits + cm) cm N Ninv k reg acc add) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have h2 : Binds (bindCtx c (irBinds dim bits cm gSep reg add)) (irBinds dim bits cm gSep reg
      add) :=
    by simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C₁, hl₁, hr₁⟩ := (coset_parsedCall F dim (bits + cm) cm N Ninv k reg acc add _ h1 aenv
      env venv)
  obtain ⟨C₂, hl₂, hr₂⟩ := ir_parsedCall (F + 2) dim bits cm gSep reg add _ h2 aenv env venv
  refine ⟨Com.useq C₁ C₂, ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (F + 22) env
        (Circ.call "gePrepareRunways" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N, GExpr.lit Ninv,
          GExpr.lit k, GExpr.lit gSep, GExpr.lit reg, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (F + 20) env
            (Circ.call "cosetPrepFromZero" [GExpr.lit (bits + cm), GExpr.lit cm, GExpr.lit N,
              GExpr.lit Ninv, GExpr.lit k, GExpr.lit reg, GExpr.lit acc, GExpr.lit add]
              MapExpr.idM))
          (elabAt geGadgets aenv (F + 2 + 18) env
            (Circ.call "geInsertRunways" [GExpr.lit bits, GExpr.lit cm, GExpr.lit gSep,
              GExpr.lit reg, GExpr.lit add] MapExpr.idM)) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ hl₁ hl₂
  · apply block_of_pairActionR rwPrep newDefs (F + 9) dim c _ prPE _
      (fun z ↦ prZ0N bits cm gSep reg acc add z) (prOut dim bits cm gSep N k reg acc add)
      pr_binders pr_assumes pr_ensures (hc.get "dim" dim)
      (fun g hr z ↦ prPE_value (prLk_of (hc.word (by simp) g z))
        (pr_gpos (pr_geom (F + 7) _ (hc.amp g) hr)) (F + 4) (wordVar c g z))
      (fun g hr ↦ pr_Q F c hc g (pr_gpos (pr_geom (F + 7) _ (hc.amp g) hr)))
      (fun g hr ↦ pr_Qw F c hc g (pr_gpos (pr_geom (F + 7) _ (hc.amp g) hr)))
    intro g hreq
    have G := pr_geom (F + 7) _ (hc.amp g) hreq
    have hPL := pr_PL G
    exact pr_action G
      (coset_rowAction F dim (bits + cm) cm N Ninv k reg acc add _ h1
        ⟨⟨by have := G.hb; omega, by have := G.hac; omega, by have := G.hfit; omega⟩, G.hcm,
          by have := G.hb; omega, G.hk, G.hodd, G.hinv, G.hNi,
          lt_of_lt_of_le G.hN (Nat.pow_le_pow_right (by omega) (by omega)),
          by have := G.hra; omega⟩ C₁ hr₁)
      (ir_rowAction (F + 2) dim bits cm gSep reg add _ h2
        ⟨G.hcm, G.hcg, G.hb, by have := G.hra; have := G.hac; omega, G.hfit⟩ C₂ hr₂)

/-- the `gePrepareRunways` row's action, read from the row alone -/
theorem pr_rowAction (F dim bits cm N Ninv k gSep reg acc add : Nat) (c : Ctx)
    (hc : Binds c (prBinds dim bits cm N Ninv k gSep reg acc add))
    (G : PrGeom dim bits cm gSep N Ninv k reg acc add) (C : BaseCom dim)
    (hrow : Block rwPrep newDefs (F + 9) c dim C) :
    PairAction C (fun z ↦ prZ0N bits cm gSep reg acc add z)
      (prOut dim bits cm gSep N k reg acc add) :=
  pairAction_of_blockR rwPrep newDefs (F + 9) dim c C prPE _ _ _ pr_binders pr_assumes pr_ensures
    (hc.get "dim" dim)
    (fun g _ z ↦ prPE_value (prLk_of (hc.word (by simp) g z)) (pr_gpos G) (F + 4) (wordVar c g z))
    (fun g _ ↦ pr_Q F c hc g (pr_gpos G))
    (fun g _ ↦ pr_Qw F c hc g (pr_gpos G))
    (fun g ↦ pr_req (F + 7) _ (hc.amp g) G) hrow

end GERunway

#verify_clean GERunway.pr_parsedCall
