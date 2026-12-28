import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Preparation.Hadamards
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Preparation.Coset

/-!
# Full-state row of `cosetPrepFromZero` from its callees' rows

This module parses the `cosetPrepFromZero` gadget of `GE2021.prog` and proves its row from its three
callees' rows only. The `hadamards` row turns the clear register into a uniform superposition, and
the `mulFromLowConst` and `addConstInto` rows act on each branch (`PairAction.seqSum`), giving
`k + x*N` (`coset_branch`, `coset_action`). The output column holds the register `k + j*N` in every
branch `j` (`coset_Q`), and `coset_parsedCall` is the parsed call with its row.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.Preparation.Coset`.
-/

set_option autoImplicit false

/-! ## `cosetPrepFromZero` from its three callees' rows only

The `hadamards` row turns the clear register into `Σ x<2^cm |x⟩/√2^cm`; the `mulFromLowConst`
and `addConstInto` rows act on each branch (`PairAction.seqSum`), giving `k + x*N`. -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Audit.SharedGadgets.FullState
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.SharedGadgets.HoareCoherentPrepRows (amplitudeOver)
open FormalRV.Audit.SharedGadgets.RelocMajRow (Layout)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def newCoset from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "cosetPrepFromZero"

/-! ### The row -/

theorem new_prepZero_lookup : newDefs.find? (fun p => p.1 == "prepZeroWord") =
    some ("prepZeroWord", { params := prepZeroParams, body := prepZeroBody }) := rfl

theorem prepZeroBody_value (F : Nat) (c' : Ctx) {bits reg acc add z : Nat}
    (hb : c'.lookupVar "bits" = (bits : ℂ)) (hr : c'.lookupVar "regBase" = (reg : ℂ))
    (ha : c'.lookupVar "accBase" = (acc : ℂ)) (hd : c'.lookupVar "addBase" = (add : ℂ))
    (hz : c'.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 3) c' prepZeroBody = (prepZeroN bits reg acc add z : ℂ) := by
  have v := fun (s : String) (x : Nat) (h : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x h
  have s1 := setReg_value newDefs new_setReg_lookup F c' _ _ _ _ z reg bits 0
    (v _ _ hz _) (v _ _ hr _) (v _ _ hb _) (evalF_lit_any _ _ _ _)
  have s2 := setReg_value newDefs new_setReg_lookup (F + 1) c' _ _ _ _ _ acc bits 0 s1
    (v _ _ ha _) (v _ _ hb _) (evalF_lit_any _ _ _ _)
  exact setReg_value newDefs new_setReg_lookup (F + 2) c' _ _ _ _ _ add (bits + 1) 0 s2
    (v _ _ hd _) (evalF_add_nat _ _ _ _ _ _ _ (v _ _ hb _) (evalF_lit_any _ _ _ _))
    (evalF_lit_any _ _ _ _)

def cosetE : SExpr :=
  .app "setReg" [cosetP, .var "regBase", .var "bits",
    (SExpr.var "k").add ((SExpr.var "j").mul (.var "N"))]

def cosetQk : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim"))
    (fullKet2Body "j" (.var "cm") (amplitudeOver "cm") cosetE)

theorem coset_binders : newCoset.binders = [("α", none)] := rfl
theorem coset_assumes : newCoset.assumes = some { ket := fullKet cosetP } := rfl
theorem coset_ensures : newCoset.ensures = some { ket := cosetQk } := rfl

theorem cosetP_value (F : Nat) (cc : Ctx) {bits reg acc add z : Nat}
    (hb : cc.lookupVar "bits" = (bits : ℂ)) (hr : cc.lookupVar "regBase" = (reg : ℂ))
    (ha : cc.lookupVar "accBase" = (acc : ℂ)) (hd : cc.lookupVar "addBase" = (add : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 4) cc cosetP = (prepZeroN bits reg acc add z : ℂ) := by
  rw [cosetP, evalF_app_any newDefs (F + 3) _ "prepZeroWord" "prepZeroWord" _ _
    new_prepZero_lookup]
  apply prepZeroBody_value <;>
    simp [Ctx.lookupVar, prepZeroParams, valN_var _ _ _ _ _ hb, valN_var _ _ _ _ _ hr,
      valN_var _ _ _ _ _ ha, valN_var _ _ _ _ _ hd, valN_var _ _ _ _ _ hz]

/-- the value of the output column: every branch `j`, the register `k + j*N` -/
theorem coset_Q (F : Nat) (c : Ctx) {dim bits cm N Ninv k reg acc add : Nat}
    (hc : Binds c (cosetBinds dim bits cm N Ninv k reg acc add)) (g : Nat → ℂ) :
    Ket.toVec newDefs (F + 5) (ampCtx c g) dim cosetQk =
      outKet dim (fun z ↦ Shared.FullState.hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN bits reg acc add z) reg bits (k + j * N))) g := by
  have ha := hc.amp g
  have hw := fun z ↦ ha.word (by simp) g z
  rw [cosetQk, fullKet2_toVec newDefs (F + 5) dim _ "j" (.var "cm") (amplitudeOver "cm") cosetE
    cm (Shared.FullState.hadS cm) (fun z j ↦ setRegN (prepZeroN bits reg acc add z) reg bits
      (k + j * N))
    (by decide) (ha.get "dim" dim)
    (fun z ↦ valN_var _ _ _ _ _ ((hw z).get "cm" cm))
    (fun z j ↦ amp_value _ _ "cm" cm z (lk_ne _ (by decide) ((hw z).get "cm" cm))
      (lk_ne _ (by decide) (wordVar c g z)))
    (fun z j ↦ setReg_value newDefs new_setReg_lookup (F + 4) _ _ _ _ _ _ reg bits _
      (cosetP_value F _ (lk_ne _ (by decide) ((hw z).get "bits" bits))
        (lk_ne _ (by decide) ((hw z).get "regBase" reg))
        (lk_ne _ (by decide) ((hw z).get "accBase" acc))
        (lk_ne _ (by decide) ((hw z).get "addBase" add))
        (lk_ne _ (by decide) (wordVar c g z)))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((hw z).get "regBase" reg)))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((hw z).get "bits" bits)))
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((hw z).get "k" k)))
        (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
          (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((hw z).get "N" N))))))]
  exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp])

theorem coset_geom (F : Nat) (c : Ctx) {dim bits cm N Ninv k reg acc add : Nat}
    (hc : Binds c (cosetBinds dim bits cm N Ninv k reg acc add))
    (hr : SProp'.holds newDefs F c newCoset.requires) :
    CosetGeom dim bits cm N Ninv k reg acc add := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦ valN_var newDefs F c s x hs
  have vb := v _ _ (hc.get "bits" bits)
  have vc := v _ _ (hc.get "cm" cm)
  have vN := v _ _ (hc.get "N" N)
  have vi := v _ _ (hc.get "Ninv" Ninv)
  have vk := v _ _ (hc.get "k" k)
  have vr := v _ _ (hc.get "regBase" reg)
  have va := v _ _ (hc.get "accBase" acc)
  have vd := v _ _ (hc.get "addBase" add)
  have vm := v _ _ (hc.get "dim" dim)
  have vM := valN_pow newDefs F c _ _ 2 bits (evalF_lit_any _ _ _ _) vb
  have hcm0 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vc h1
  have hcm := le_of_holds _ _ _ _ _ _ _ vc vb h2
  exact ⟨⟨by omega,
      le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd h9,
      le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb)
        (evalF_lit_any _ _ _ _)) vm h10⟩,
    hcm0, hcm, lt_of_holds _ _ _ _ _ _ _ vk vN h3,
    eq_of_holds _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ vN (evalF_lit_any _ _ _ _) (by decide))
      (evalF_lit_any _ _ _ _) h4,
    eq_of_holds _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vN vi) vM
      (Nat.two_pow_pos _)) (evalF_lit_any _ _ _ _) h5,
    lt_of_holds _ _ _ _ _ _ _ vi vM h6, lt_of_holds _ _ _ _ _ _ _ vN vM h7,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vr vb) va h8⟩

theorem coset_req (F : Nat) (c : Ctx) {dim bits cm N Ninv k reg acc add : Nat}
    (hc : Binds c (cosetBinds dim bits cm N Ninv k reg acc add))
    (G : CosetGeom dim bits cm N Ninv k reg acc add) :
    SProp'.holds newDefs F c newCoset.requires := by
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦ valN_var newDefs F c s x hs
  have vb := v _ _ (hc.get "bits" bits)
  have vc := v _ _ (hc.get "cm" cm)
  have vN := v _ _ (hc.get "N" N)
  have vi := v _ _ (hc.get "Ninv" Ninv)
  have vk := v _ _ (hc.get "k" k)
  have vr := v _ _ (hc.get "regBase" reg)
  have va := v _ _ (hc.get "accBase" acc)
  have vd := v _ _ (hc.get "addBase" add)
  have vm := v _ _ (hc.get "dim" dim)
  have vM := valN_pow newDefs F c _ _ 2 bits (evalF_lit_any _ _ _ _) vb
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vc G.hcm0,
    holds_le _ _ _ _ _ _ _ vc vb G.hcm, holds_lt _ _ _ _ _ _ _ vk vN G.hk,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ vN (evalF_lit_any _ _ _ _) (by decide))
      (evalF_lit_any _ _ _ _) G.hodd,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vN vi) vM
      (Nat.two_pow_pos _)) (evalF_lit_any _ _ _ _) G.hinv,
    holds_lt _ _ _ _ _ _ _ vi vM G.hNi, holds_lt _ _ _ _ _ _ _ vN vM G.hN,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vr vb) va G.hra,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd G.L.sep,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb)
      (evalF_lit_any _ _ _ _)) vm G.L.fits⟩

theorem coset_Qw (F : Nat) (c : Ctx) {dim bits cm N Ninv k reg acc add : Nat}
    (hc : Binds c (cosetBinds dim bits cm N Ninv k reg acc add)) (g : Nat → ℂ) :
    restWires dim (Ket.wires newDefs (F + 5) (ampCtx c g) cosetQk) = [] :=
  fullKet2_wires newDefs (F + 5) dim _ "j" _ _ _ cm (by decide) ((hc.amp g).get "dim" dim)
    (valN_var _ _ _ _ _ (((hc.amp g).word (by simp) g 0).get "cm" cm))

/-- **`cosetPrepFromZero` from its three calls' rows.** -/
theorem coset_parsedCall (F dim bits cm N Ninv k reg acc add : Nat) (c : Ctx)
    (hc : Binds c (cosetBinds dim bits cm N Ninv k reg acc add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 20) env
        (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
          GExpr.lit Ninv, GExpr.lit k, GExpr.lit reg, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newCoset newDefs (F + 5) c dim C := by
  have h1 : Binds (bindCtx c (hadBinds dim reg cm)) (hadBinds dim reg cm) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have h2 : Binds (bindCtx c (mflBinds dim bits cm N Ninv reg acc add))
      (mflBinds dim bits cm N Ninv reg acc add) := by simp [Binds, bindCtx, Ctx.lookupVar]
  have h3 : Binds (bindCtx c (aciBinds dim bits k reg add)) (aciBinds dim bits k reg add) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C₁, hl₁, hr₁⟩ := had_parsedCall F (F + 15) dim reg cm _ h1 aenv env venv
  obtain ⟨C₂, hl₂, hr₂⟩ := mfl_parsedCall F dim bits cm N Ninv reg acc add _ h2 aenv env venv
  obtain ⟨C₃, hl₃, hr₃⟩ := aci_parsedCall (F + 5) dim bits k reg add _ h3 aenv env venv
  refine ⟨Com.useq C₁ (Com.useq C₂ C₃), ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (F + 20) env
        (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
          GExpr.lit Ninv, GExpr.lit k, GExpr.lit reg, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (F + 18) env
            (Circ.call "hadamards" [GExpr.lit reg, GExpr.lit cm] MapExpr.idM))
          (Circ.seq
            (elabAt geGadgets aenv (F + 17) env
              (Circ.call "mulFromLowConst" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
                GExpr.lit Ninv, GExpr.lit reg, GExpr.lit acc, GExpr.lit add] MapExpr.idM))
            (elabAt geGadgets aenv (F + 17) env
              (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit k, GExpr.lit reg,
                GExpr.lit add] MapExpr.idM))) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ hl₁ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₂ hl₃)
  · apply block_of_pairActionK newCoset newDefs (F + 5) dim c _ cosetP _
      (fun z ↦ prepZeroN bits reg acc add z) _ coset_binders coset_assumes coset_ensures
      (hc.get "dim" dim)
      (fun g z ↦ by
        have h := hc.word (by simp) g z
        have := cosetP_value (F + 1) _ (h.get "bits" bits) (h.get "regBase" reg)
          (h.get "accBase" acc) (h.get "addBase" add) (wordVar c g z)
        rwa [show F + 1 + 4 = F + 5 by omega] at this)
      (coset_Q F c hc) (coset_Qw F c hc)
    intro g hreq
    have G := coset_geom _ _ (hc.amp g) hreq
    have hsep := G.L.sep; have hfit := G.L.fits; have hra := G.hra; have hcm := G.hcm
    exact coset_action G
      (had_rowAction F dim reg cm _ h1 G.hcm0 (by omega) C₁ hr₁)
      (mfl_rowAction F dim bits cm N Ninv reg acc add _ h2
        ⟨G.L, G.hcm0, G.hcm, G.hinv, G.hNi, G.hN, G.hra⟩ C₂ hr₂)
      (aci_rowAction (F + 5) dim bits k reg add _ h3 ⟨G.L.positive, by omega, by omega⟩ C₃ hr₃)

#verify_clean coset_action
#verify_clean coset_parsedCall

end FormalRV.Audit.GidneyEkera2021.FullState
