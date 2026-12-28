import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.InsertRunway
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.InsertRunwayRow

/-!
# The parsed row of `geInsertRunway`

This module states the row of `geInsertRunway` (`insP`, `insE`, `insQk`, with its binders, assumes
and ensures), decodes its `requires` (`ins_geom`, `ins_req`), and proves the parsed call from its
three calls' rows (`ins_parsedCall`) with the row's action read from the row alone
(`ins_rowAction`).

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.InsertRunwayRow`.
-/

set_option autoImplicit false

/-! ## `geInsertRunway`: the parsed row -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.SharedGadgets.Runway
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.SharedGadgets.HoareCoherentPrepRows (amplitudeOver)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.Shared.FullState
  FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract

open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
/-! ### The row -/

def iB : SExpr :=
  ((SExpr.var "regBase").add ((SExpr.var "p").mul ((SExpr.var "gSep").add (.var "cm")))).add
    (.var "gSep")
def iM : SExpr := ((pieceCountE.sub (.var "p")).sub (.lit 1)).mul (.var "gSep")
def iWE : SExpr := iM.add (.var "cm")
def iTop : SExpr := (iB.add iM).add (.var "cm")

def insP : SExpr :=
  .app "setReg" [.app "setReg" [.var "z", iTop, .var "cm", .lit 0], .var "addBase",
    iWE.add (.lit 1), .lit 0]

def insLen : SExpr := ((SExpr.var "cm").add iM).add (.var "cm")

def insV : SExpr :=
  (SExpr.var "d").add (((SExpr.lit 2).pow (.var "cm")).mul
    (SExpr.mod (SExpr.sub (.app "getReg" [.var "z", iB, iWE]) (.var "d")) ((SExpr.lit 2).pow iWE)))

def insE : SExpr := .app "setReg" [insP, iB, insLen, insV]

theorem ins_binders : rwIns.binders = [("α", none)] := rfl
theorem ins_assumes : rwIns.assumes = some { ket := fullKet insP } := rfl
def insQk : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (fullKet2Body "d" (.var "cm") (amplitudeOver "cm") insE)

theorem ins_ensures : rwIns.ensures = some { ket := insQk } := rfl

abbrev insBinds (dim bits cm gSep p reg add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("cm", cm), ("gSep", gSep), ("p", p), ("regBase", reg),
    ("addBase", add)]

theorem _root_.FormalRV.Audit.SharedGadgets.Runway.InsLk.bind {cc : Ctx} {bits cm gSep p reg add :
    Nat} (h : InsLk cc bits cm gSep p reg add)
    (v : String) (hv : v ∉ ["bits", "cm", "gSep", "p", "regBase", "addBase"]) (x : ℂ) :
    InsLk (cc.withVar v x) bits cm gSep p reg add := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  exact ⟨lk_ne _ hv.1 h.bits, lk_ne _ hv.2.1 h.cm, lk_ne _ hv.2.2.1 h.gSep,
    lk_ne _ hv.2.2.2.1 h.p, lk_ne _ hv.2.2.2.2.1 h.reg, lk_ne _ hv.2.2.2.2.2 h.add⟩

theorem insLk_of {c : Ctx} {dim bits cm gSep p reg add : Nat}
    (hc : Binds c (insBinds dim bits cm gSep p reg add)) : InsLk c bits cm gSep p reg add :=
  ⟨hc.get "bits" bits, hc.get "cm" cm, hc.get "gSep" gSep, hc.get "p" p, hc.get "regBase" reg,
    hc.get "addBase" add⟩

section Values

variable {cc : Ctx} {bits cm gSep p reg add : Nat} (h : InsLk cc bits cm gSep p reg add)
  (hg : 0 < gSep) (hp : p + 1 < (bits + gSep - 1) / gSep)
include h hg

theorem pc_value (F : Nat) :
    SExpr.evalF newDefs (F + 2) cc pieceCountE = (((bits + gSep - 1) / gSep : Nat) : ℂ) :=
  pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup F cc _ _ bits gSep
    (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.gSep) hg

include hp

theorem iM_value (F : Nat) :
    SExpr.evalF newDefs (F + 2) cc iM = ((((bits + gSep - 1) / gSep - p - 1) * gSep : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (pc_value h hg F)
    (valN_var _ _ _ _ _ h.p) (by omega)) (evalF_lit_any _ _ _ _) (by omega))
    (valN_var _ _ _ _ _ h.gSep)

theorem iW_value (F : Nat) :
    SExpr.evalF newDefs (F + 2) cc iWE = (insW bits cm gSep p : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (iM_value h hg hp F) (valN_var _ _ _ _ _ h.cm)

omit hg hp in
theorem iB_value (F : Nat) : SExpr.evalF newDefs F cc iB = (insB cm gSep p reg : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.reg)
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.p) (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ h.gSep) (valN_var _ _ _ _ _ h.cm)))) (valN_var _ _ _ _ _ h.gSep)

theorem iTop_value (F : Nat) :
    SExpr.evalF newDefs (F + 2) cc iTop = ((insB cm gSep p reg + insW bits cm gSep p : Nat) : ℂ) :=
        by
  have e := evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (iB_value h (F + 2))
    (iM_value h hg hp F)) (valN_var _ _ _ _ _ h.cm)
  unfold iTop; rw [e]; unfold insW; push_cast; ring

theorem insP_value (F : Nat) {z : Nat} (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 4) cc insP = (insZ0N bits cm gSep p reg add z : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 3) cc _ _ _ _ _ add (insW bits cm gSep p + 1) 0
    (setReg_value newDefs new_setReg_lookup (F + 2) cc _ _ _ _ z _ cm 0 (valN_var _ _ _ _ _ hz)
      (iTop_value h hg hp F) (valN_var _ _ _ _ _ h.cm) (evalF_lit_any _ _ _ _))
    (valN_var _ _ _ _ _ h.add) (evalF_add_nat _ _ _ _ _ _ _ (iW_value h hg hp (F + 1))
      (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _)

theorem insE_value (F : Nat) {z d : Nat} (hz : cc.lookupVar "z" = (z : ℂ))
    (hd : cc.lookupVar "d" = (d : ℂ)) :
    SExpr.evalF newDefs (F + 5) cc insE = (insOutN bits cm gSep p reg add z d : ℂ) := by
  have hlen : SExpr.evalF newDefs (F + 4) cc insLen =
      ((cm + insW bits cm gSep p : Nat) : ℂ) := by
    have e := evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.cm)
      (iM_value h hg hp (F + 2))) (valN_var _ _ _ _ _ h.cm)
    show SExpr.evalF newDefs (F + 2 + 2) cc (((SExpr.var "cm").add iM).add (SExpr.var "cm")) = _
    rw [e]; unfold insW; push_cast; ring
  have hv : SExpr.evalF newDefs (F + 4) cc insV = ((d + 2 ^ cm *
      ((getRegN z (insB cm gSep p reg) (insW bits cm gSep p) +
        2 ^ insW bits cm gSep p * d - d) % 2 ^ insW bits cm gSep p) : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hd)
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 cm (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ h.cm))
        (valN_modSubAny _ _ _ _ _ _ _ _ _
          (getReg_value newDefs new_getReg_lookup (F + 3) cc _ _ _ z _ _ (valN_var _ _ _ _ _ hz)
            (iB_value h (F + 3)) (iW_value h hg hp (F + 1)))
          (valN_var _ _ _ _ _ hd)
          (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (iW_value h hg hp (F + 2)))
          (Nat.two_pow_pos _)))
  exact setReg_value newDefs new_setReg_lookup (F + 4) cc _ _ _ _ _ _ _ _
    (insP_value h hg hp F hz) (iB_value h (F + 4)) hlen hv

end Values

theorem ins_geom (F : Nat) (c : Ctx) {dim bits cm gSep p reg add : Nat}
    (hc : Binds c (insBinds dim bits cm gSep p reg add))
    (hr : SProp'.holds newDefs (F + 2) c rwIns.requires) : InsGeom dim bits cm gSep p reg add := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  have h := insLk_of hc
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦
    valN_var newDefs (F + 2) c s x hs
  have vc := v _ _ h.cm
  have vg := v _ _ h.gSep
  have hcm := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vc h1
  have hcg := lt_of_holds _ _ _ _ _ _ _ vc vg h2
  have hgp : 0 < gSep := by omega
  have vpc := pc_value h hgp F
  exact ⟨hcm, hcg,
    lt_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.p) (evalF_lit_any _ _ _ _)) vpc
    h3, le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.reg)
      (evalF_mul_nat _ _ _ _ _ _ _ vpc (evalF_add_nat _ _ _ _ _ _ _ vg vc))) (v _ _ h.add) h4,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.add) (v _ _ h.bits)) vc) (evalF_lit_any _ _ _ _))
      (v _ _ (hc.get "dim" dim)) h5⟩

theorem ins_req (F : Nat) (c : Ctx) {dim bits cm gSep p reg add : Nat}
    (hc : Binds c (insBinds dim bits cm gSep p reg add)) (G : InsGeom dim bits cm gSep p reg add) :
    SProp'.holds newDefs (F + 2) c rwIns.requires := by
  have h := insLk_of hc
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦
    valN_var newDefs (F + 2) c s x hs
  have vc := v _ _ h.cm
  have vg := v _ _ h.gSep
  have hgp : 0 < gSep := by have := G.hcm; have := G.hcg; omega
  have vpc := pc_value h hgp F
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vc G.hcm,
    holds_lt _ _ _ _ _ _ _ vc vg G.hcg,
    holds_lt _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.p) (evalF_lit_any _ _ _ _))
    vpc G.hp, holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.reg)
      (evalF_mul_nat _ _ _ _ _ _ _ vpc (evalF_add_nat _ _ _ _ _ _ _ vg vc))) (v _ _ h.add) G.hreg,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.add) (v _ _ h.bits)) vc) (evalF_lit_any _ _ _ _))
      (v _ _ (hc.get "dim" dim)) G.hfit⟩

theorem ins_Q (F : Nat) (c : Ctx) {dim bits cm gSep p reg add : Nat}
    (hc : Binds c (insBinds dim bits cm gSep p reg add)) (g : Nat → ℂ)
    (G : InsGeom dim bits cm gSep p reg add) :
    Ket.toVec newDefs (F + 5) (ampCtx c g) dim insQk =
      outKet dim (fun z ↦ hadS cm • ∑ d ∈ Finset.range (2 ^ cm),
        word dim (insOutN bits cm gSep p reg add z d)) g := by
  have ha := hc.amp g
  have hgp : 0 < gSep := by have := G.hcm; have := G.hcg; omega
  unfold insQk
  rw [fullKet2_toVec newDefs (F + 5) dim _ "d" (.var "cm") (amplitudeOver "cm") insE cm (hadS cm)
    (fun z d ↦ insOutN bits cm gSep p reg add z d) (by decide) (ha.get "dim" dim)
    (fun z ↦ valN_var _ _ _ _ _ ((hc.word (by simp) g z).get "cm" cm))
    (fun z d ↦ amp_value _ _ "cm" cm z (lk_ne _ (by decide) ((hc.word (by simp) g z).get "cm" cm))
      (lk_ne _ (by decide) (wordVar c g z)))
    (fun z d ↦ insE_value ((insLk_of (hc.word (by simp) g z)).bind "d" (by simp) _) hgp G.hp F
      (lk_ne _ (by decide) (wordVar c g z)) (lookupVar_withVar_shadows _ _ _))]
  exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp])

/-- **`geInsertRunway` from its three calls' rows.** -/
theorem ins_parsedCall (F dim bits cm gSep p reg add : Nat) (c : Ctx)
    (hc : Binds c (insBinds dim bits cm gSep p reg add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 16) env
        (Circ.call "geInsertRunway" [GExpr.lit bits, GExpr.lit cm, GExpr.lit gSep, GExpr.lit p,
          GExpr.lit reg, GExpr.lit add] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block rwIns newDefs (F + 5) c dim C := by
  set B := insB cm gSep p reg
  set W := insW bits cm gSep p
  have h1 : Binds (bindCtx c (shBinds dim W cm B)) (shBinds dim W cm B) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have h2 : Binds (bindCtx c (hadBinds dim B cm)) (hadBinds dim B cm) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have h3 : Binds (bindCtx c (subBinds dim W cm B (reg + (p + 1) * (gSep + cm)) add))
      (subBinds dim W cm B (reg + (p + 1) * (gSep + cm)) add) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C₁, hl₁, hr₁⟩ := sh_parsedCall (F + 6) dim W cm B _ h1 aenv env venv
  obtain ⟨C₂, hl₂, hr₂⟩ := (had_parsedCall F (F + 10) dim B cm _ h2 aenv env venv)
  obtain ⟨C₃, hl₃, hr₃⟩ := sub_parsedCall F dim W cm B (reg + (p + 1) * (gSep + cm)) add _ h3
    aenv env venv
  refine ⟨Com.useq C₁ (Com.useq C₂ C₃), ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (F + 16) env
        (Circ.call "geInsertRunway" [GExpr.lit bits, GExpr.lit cm, GExpr.lit gSep, GExpr.lit p,
          GExpr.lit reg, GExpr.lit add] MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (F + 6 + 8) env
            (Circ.call "geShiftUp" [GExpr.lit W, GExpr.lit cm, GExpr.lit B] MapExpr.idM))
          (Circ.seq
            (elabAt geGadgets aenv (F + 10 + 3) env
              (Circ.call "hadamards" [GExpr.lit B, GExpr.lit cm] MapExpr.idM))
            (elabAt geGadgets aenv (F + 13) env
              (Circ.call "geSubRunway" [GExpr.lit W, GExpr.lit cm, GExpr.lit B,
                GExpr.lit (reg + (p + 1) * (gSep + cm)), GExpr.lit add] MapExpr.idM))) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ hl₁ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₂ hl₃)
  · apply block_of_pairActionR rwIns newDefs (F + 5) dim c _ insP _
      (fun z ↦ insZ0N bits cm gSep p reg add z)
      (fun z ↦ hadS cm • ∑ d ∈ Finset.range (2 ^ cm),
        word dim (insOutN bits cm gSep p reg add z d))
      ins_binders ins_assumes ins_ensures (hc.get "dim" dim)
      (fun g hr z ↦ by
        have G := ins_geom (F + 3) _ (hc.amp g) hr
        have hgp : 0 < gSep := by have := G.hcm; have := G.hcg; omega
        exact insP_value (insLk_of (hc.word (by simp) g z)) hgp G.hp (F + 1) (wordVar c g z))
      (fun g hr ↦ ins_Q F c hc g (ins_geom (F + 3) _ (hc.amp g) hr))
      (fun g _ ↦ fullKet2_wires newDefs (F + 5) dim _ "d" _ _ insE cm (by decide)
        ((hc.amp g).get "dim" dim)
        (valN_var _ _ _ _ _ (((hc.amp g).word (by simp) g 0).get "cm" cm)))
    intro g hreq
    have G := ins_geom (F + 3) _ (hc.amp g) hreq
    have hl := ins_layout G
    have hfit := G.hfit; have hcm := G.hcm
    exact ins_action G
      (sh_rowAction (F + 6) dim W cm B _ h1 ⟨hcm, by omega⟩ C₁ hr₁)
      (had_rowAction F dim B cm _ h2 hcm (by omega) C₂ hr₂)
      (sub_rowAction F dim W cm B (reg + (p + 1) * (gSep + cm)) add _ h3
        ⟨hcm, by omega, by omega, by omega, by omega⟩ C₃ hr₃)

/-- the `geInsertRunway` row's action, read from the row alone -/
theorem ins_rowAction (F dim bits cm gSep p reg add : Nat) (c : Ctx)
    (hc : Binds c (insBinds dim bits cm gSep p reg add)) (G : InsGeom dim bits cm gSep p reg add)
    (C : BaseCom dim) (hrow : Block rwIns newDefs (F + 5) c dim C) :
    PairAction C (fun z ↦ insZ0N bits cm gSep p reg add z)
      (fun z ↦ hadS cm • ∑ d ∈ Finset.range (2 ^ cm),
        word dim (insOutN bits cm gSep p reg add z d)) := by
  have hgp : 0 < gSep := by have := G.hcm; have := G.hcg; omega
  exact pairAction_of_blockR rwIns newDefs (F + 5) dim c C insP _ _ _ ins_binders ins_assumes
    ins_ensures (hc.get "dim" dim)
    (fun g _ z ↦ insP_value (insLk_of (hc.word (by simp) g z)) hgp G.hp (F + 1) (wordVar c g z))
    (fun g _ ↦ ins_Q F c hc g G)
    (fun g _ ↦ fullKet2_wires newDefs (F + 5) dim _ "d" _ _ insE cm (by decide)
      ((hc.amp g).get "dim" dim)
      (valN_var _ _ _ _ _ (((hc.amp g).word (by simp) g 0).get "cm" cm)))
    (fun g ↦ ins_req (F + 3) _ (hc.amp g) G) hrow

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.ins_parsedCall
