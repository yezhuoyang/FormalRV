import FormalRV.Audit.CainXu2026.Semantic.FullState.Shared.Transport
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Preparation.Hadamards

/-!
# Cain–Xu `cosetPrepFromZero` row from the generic coset lemmas

This module states the row of `cosetPrepFromZero` for any name of the offset parameter and any
define table carrying the shared texts (`CosetLk`), with the define values `prepZeroBody_value`,
`cosetP_value` and `amp_value`, the spec words (`cosetE`, `cosetQk`, `cosetReq`) and the output
column (`coset_Q`, `coset_Qw`); GE2021's statements are the instances with the offset named `k`. It
then proves Cain–Xu's row from its three calls' rows on Cain–Xu's tables: `cx_coset_lk`, the parsed
spec's fields (`sCoset_binders`, `sCoset_assumes`, `sCoset_ensures`, `sCoset_requires`) and
`coset_parsedCall`.
-/

set_option autoImplicit false

/-! ## `cosetPrepFromZero`'s row, for any name of the offset parameter and any define table

GE2021's gadget calls its offset parameter `k`, and CainXu2026's calls it `kOff`. The bodies
are otherwise identical. These lemmas generalise GE2021's `coset.part` over that name `kN`
and over the define table (`CosetLk`). GE2021's statements are the `kN := "k"` instances at
`newDefs` (`ge_coset_*` below). The composite itself is GE2021's `coset_action`, which never
reads the name. -/

namespace FormalRV.Audit.CainXu2026.CxCoset

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr (evalF_defEnv_congr)
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.SharedGadgets.HoareCoherentPrepRows (amplitudeOver)
open FormalRV.Audit.GidneyEkera2021.HoareCoherentPrepRows (amplitudeOver_eval)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (prepZeroN prepZeroBody prepZeroParams cosetP CosetGeom
  fullKet2Body fullKet2_toVec fullKet2_wires)
open FormalRV.Audit.Shared.FullState (hadS)

/-! ### The define table -/

def setD : Defn := { params := ["z", "base", "n", "v"], body := setRegBody }
def prepD : Defn := { params := prepZeroParams, body := prepZeroBody }

/-- a define table carrying `setReg` and `prepZeroWord` with the shared texts -/
structure CosetLk (de : DefEnv) : Prop where
  set : de.find? (fun p => p.1 == "setReg") = some ("setReg", setD)
  prep : de.find? (fun p => p.1 == "prepZeroWord") = some ("prepZeroWord", prepD)

theorem prepZeroBody_value {de : DefEnv} (L : CosetLk de) (F : Nat) (c' : Ctx)
    {bits reg acc add z : Nat}
    (hb : c'.lookupVar "bits" = (bits : ℂ)) (hr : c'.lookupVar "regBase" = (reg : ℂ))
    (ha : c'.lookupVar "accBase" = (acc : ℂ)) (hd : c'.lookupVar "addBase" = (add : ℂ))
    (hz : c'.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF de (F + 3) c' prepZeroBody = (prepZeroN bits reg acc add z : ℂ) := by
  have v := fun (s : String) (x : Nat) (h : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var de fu c' s x h
  have s1 := setReg_value de L.set F c' _ _ _ _ z reg bits 0
    (v _ _ hz _) (v _ _ hr _) (v _ _ hb _) (evalF_lit_any _ _ _ _)
  have s2 := setReg_value de L.set (F + 1) c' _ _ _ _ _ acc bits 0 s1
    (v _ _ ha _) (v _ _ hb _) (evalF_lit_any _ _ _ _)
  exact setReg_value de L.set (F + 2) c' _ _ _ _ _ add (bits + 1) 0 s2
    (v _ _ hd _) (evalF_add_nat _ _ _ _ _ _ _ (v _ _ hb _) (evalF_lit_any _ _ _ _))
    (evalF_lit_any _ _ _ _)

theorem cosetP_value {de : DefEnv} (L : CosetLk de) (F : Nat) (cc : Ctx)
    {bits reg acc add z : Nat}
    (hb : cc.lookupVar "bits" = (bits : ℂ)) (hr : cc.lookupVar "regBase" = (reg : ℂ))
    (ha : cc.lookupVar "accBase" = (acc : ℂ)) (hd : cc.lookupVar "addBase" = (add : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF de (F + 4) cc cosetP = (prepZeroN bits reg acc add z : ℂ) := by
  rw [cosetP, evalF_app_any de (F + 3) _ "prepZeroWord" "prepZeroWord" _ _ L.prep]
  apply prepZeroBody_value L <;>
    simp [Ctx.lookupVar, prepD, prepZeroParams, valN_var _ _ _ _ _ hb, valN_var _ _ _ _ _ hr,
      valN_var _ _ _ _ _ ha, valN_var _ _ _ _ _ hd, valN_var _ _ _ _ _ hz]

/-- GE2021's `amp_value`, at any define table (the amplitude calls no define) -/
theorem amp_value {de : DefEnv} (F : Nat) (cc : Ctx) (v : String) (m zv : Nat)
    (hm : cc.lookupVar v = (m : ℂ)) (hz : cc.lookupVar "z" = (zv : ℂ)) :
    SExpr.evalF de F cc (amplitudeOver v) =
      cc.lookupAmp "α" zv * (Real.sqrt 2 / 2 : ℂ) ^ m := by
  rw [← evalF_defEnv_congr FormalRV.Audit.GidneyEkera2021.SemanticProof.geDefs de []
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) F _
    (by intro nm hnm; simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf,
      amplitudeOver] at hnm) cc]
  exact amplitudeOver_eval F cc v m zv hm hz

/-! ### The spec, with the offset named `kN` -/

def cosetE (kN : String) : SExpr :=
  .app "setReg" [cosetP, .var "regBase", .var "bits",
    (SExpr.var kN).add ((SExpr.var "j").mul (.var "N"))]

def cosetQk (kN : String) : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim"))
    (fullKet2Body "j" (.var "cm") (amplitudeOver "cm") (cosetE kN))

def cosetReq (kN : String) : SProp' :=
  (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "cm")).and
  ((SProp'.cmp CmpOp.le (SExpr.var "cm") (SExpr.var "bits")).and
  ((SProp'.cmp CmpOp.lt (SExpr.var kN) (SExpr.var "N")).and
  ((SProp'.cmp CmpOp.eq ((SExpr.var "N").mod (SExpr.lit 2)) (SExpr.lit 1)).and
  ((SProp'.cmp CmpOp.eq (((SExpr.var "N").mul (SExpr.var "Ninv")).mod
      ((SExpr.lit 2).pow (SExpr.var "bits"))) (SExpr.lit 1)).and
  ((SProp'.cmp CmpOp.lt (SExpr.var "Ninv") ((SExpr.lit 2).pow (SExpr.var "bits"))).and
  ((SProp'.cmp CmpOp.lt (SExpr.var "N") ((SExpr.lit 2).pow (SExpr.var "bits"))).and
  ((SProp'.cmp CmpOp.le ((SExpr.var "regBase").add (SExpr.var "bits"))
      (SExpr.var "accBase")).and
  ((SProp'.cmp CmpOp.le ((SExpr.var "accBase").add (SExpr.var "bits"))
      (SExpr.var "addBase")).and
    (SProp'.cmp CmpOp.le (((SExpr.var "addBase").add (SExpr.var "bits")).add (SExpr.lit 1))
      (SExpr.var "dim"))))))))))

abbrev cosetBinds (kN : String) (dim bits cm N Ninv k reg acc add : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("cm", cm), ("N", N), ("Ninv", Ninv), (kN, k),
    ("regBase", reg), ("accBase", acc), ("addBase", add)]

section Row

variable {de : DefEnv} (kN : String) (hjk : "j" ≠ kN) (hkz : kN ≠ "z")

include hjk hkz in
/-- the value of the output column: every branch `j`, the register `k + j*N` -/
theorem coset_Q (L : CosetLk de) (F : Nat) (c : Ctx) {dim bits cm N Ninv k reg acc add : Nat}
    (hc : Binds c (cosetBinds kN dim bits cm N Ninv k reg acc add)) (g : Nat → ℂ) :
    Ket.toVec de (F + 5) (ampCtx c g) dim (cosetQk kN) =
      outKet dim (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN bits reg acc add z) reg bits (k + j * N))) g := by
  have ha := hc.amp g
  have hw := fun z ↦ ha.word (by simp [hkz]) g z
  rw [cosetQk, fullKet2_toVec de (F + 5) dim _ "j" (.var "cm") (amplitudeOver "cm") (cosetE kN)
    cm (hadS cm) (fun z j ↦ setRegN (prepZeroN bits reg acc add z) reg bits (k + j * N))
    (by decide) (ha.get "dim" dim)
    (fun z ↦ valN_var _ _ _ _ _ ((hw z).get "cm" cm))
    (fun z j ↦ amp_value _ _ "cm" cm z (lk_ne _ (by decide) ((hw z).get "cm" cm))
      (lk_ne _ (by decide) (wordVar c g z)))
    (fun z j ↦ setReg_value de L.set (F + 4) _ _ _ _ _ _ reg bits _
      (cosetP_value L F _ (lk_ne _ (by decide) ((hw z).get "bits" bits))
        (lk_ne _ (by decide) ((hw z).get "regBase" reg))
        (lk_ne _ (by decide) ((hw z).get "accBase" acc))
        (lk_ne _ (by decide) ((hw z).get "addBase" add))
        (lk_ne _ (by decide) (wordVar c g z)))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((hw z).get "regBase" reg)))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((hw z).get "bits" bits)))
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (lk_ne _ hjk ((hw z).get kN k)))
        (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
          (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((hw z).get "N" N))))))]
  exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp])

include hkz in
theorem coset_Qw (F : Nat) (c : Ctx) {dim bits cm N Ninv k reg acc add : Nat}
    (hc : Binds c (cosetBinds kN dim bits cm N Ninv k reg acc add)) (g : Nat → ℂ) :
    restWires dim (Ket.wires de (F + 5) (ampCtx c g) (cosetQk kN)) = [] :=
  fullKet2_wires de (F + 5) dim _ "j" _ _ _ cm (by decide) ((hc.amp g).get "dim" dim)
    (valN_var _ _ _ _ _ (((hc.amp g).word (by simp [hkz]) g 0).get "cm" cm))

theorem coset_geom (b : SpecBlock) (hR : b.requires = cosetReq kN) (F : Nat) (c : Ctx)
    {dim bits cm N Ninv k reg acc add : Nat}
    (hc : Binds c (cosetBinds kN dim bits cm N Ninv k reg acc add))
    (hr : SProp'.holds de F c b.requires) :
    CosetGeom dim bits cm N Ninv k reg acc add := by
  rw [hR] at hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦ valN_var de F c s x hs
  have vb := v _ _ (hc.get "bits" bits)
  have vc := v _ _ (hc.get "cm" cm)
  have vN := v _ _ (hc.get "N" N)
  have vi := v _ _ (hc.get "Ninv" Ninv)
  have vk := v _ _ (hc.get kN k)
  have vr := v _ _ (hc.get "regBase" reg)
  have va := v _ _ (hc.get "accBase" acc)
  have vd := v _ _ (hc.get "addBase" add)
  have vm := v _ _ (hc.get "dim" dim)
  have vM := valN_pow de F c _ _ 2 bits (evalF_lit_any _ _ _ _) vb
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

theorem coset_req (b : SpecBlock) (hR : b.requires = cosetReq kN) (F : Nat) (c : Ctx)
    {dim bits cm N Ninv k reg acc add : Nat}
    (hc : Binds c (cosetBinds kN dim bits cm N Ninv k reg acc add))
    (G : CosetGeom dim bits cm N Ninv k reg acc add) :
    SProp'.holds de F c b.requires := by
  rw [hR]
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦ valN_var de F c s x hs
  have vb := v _ _ (hc.get "bits" bits)
  have vc := v _ _ (hc.get "cm" cm)
  have vN := v _ _ (hc.get "N" N)
  have vi := v _ _ (hc.get "Ninv" Ninv)
  have vk := v _ _ (hc.get kN k)
  have vr := v _ _ (hc.get "regBase" reg)
  have va := v _ _ (hc.get "accBase" acc)
  have vd := v _ _ (hc.get "addBase" add)
  have vm := v _ _ (hc.get "dim" dim)
  have vM := valN_pow de F c _ _ 2 bits (evalF_lit_any _ _ _ _) vb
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

end Row

/-! ### GE2021's statements are the `kN := "k"` instances -/

#verify_clean coset_Q
#verify_clean coset_geom
#verify_clean coset_req

end FormalRV.Audit.CainXu2026.CxCoset

/-! ## CainXu2026's `cosetPrepFromZero` row, from the generic coset lemmas -/

namespace FormalRV.Audit.CainXu2026.CxCoset

open FormalRV.Audit.CainXu2026 FormalRV.Audit.GidneyEkera2021
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (prepZeroN cosetP)

qparmspec_def sCoset from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "cosetPrepFromZero"

theorem cx_coset_lk : CosetLk FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs := ⟨rfl, rfl⟩

theorem sCoset_binders : sCoset.binders = [("α", none)] := rfl
theorem sCoset_assumes : sCoset.assumes = some { ket := fullKet cosetP } := rfl
theorem sCoset_ensures : sCoset.ensures = some { ket := cosetQk "kOff" } := rfl
theorem sCoset_requires : sCoset.requires = cosetReq "kOff" := rfl

open FormalRV.Audit.SharedGadgets.FullState (hadBinds mflBinds aciBinds) in
/-- **`cosetPrepFromZero` from its three calls' rows**, on CainXu's tables -/
theorem coset_parsedCall (F dim bits cm N Ninv k reg acc add : Nat) (c : Ctx)
    (hc : Binds c (cosetBinds "kOff" dim bits cm N Ninv k reg acc add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt FormalRV.Audit.CainXu2026.SemanticProof.cxGadgets aenv (F + 20) env
        (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
          GExpr.lit Ninv, GExpr.lit k, GExpr.lit reg, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sCoset FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 5) c dim C := by
  have h1 : Binds (bindCtx c (hadBinds dim reg cm)) (hadBinds dim reg cm) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have h2 : Binds (bindCtx c (mflBinds dim bits cm N Ninv reg acc add))
      (mflBinds dim bits cm N Ninv reg acc add) := by simp [Binds, bindCtx, Ctx.lookupVar]
  have h3 : Binds (bindCtx c (aciBinds dim bits k reg add)) (aciBinds dim bits k reg add) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C₁, hl₁, hr₁⟩ := Transport.had_parsedCall F (F + 15) dim reg cm _ h1 aenv env venv
  obtain ⟨C₂, hl₂, hr₂⟩ := Transport.mfl_parsedCall F dim bits cm N Ninv reg acc add _ h2 aenv
    env venv
  obtain ⟨C₃, hl₃, hr₃⟩ := Transport.aci_parsedCall (F + 5) dim bits k reg add _ h3 aenv env venv
  refine ⟨Com.useq C₁ (Com.useq C₂ C₃), ?_, ?_⟩
  · have hseq : elabAt FormalRV.Audit.CainXu2026.SemanticProof.cxGadgets aenv (F + 20) env
        (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
          GExpr.lit Ninv, GExpr.lit k, GExpr.lit reg, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM) =
        Circ.seq
          (elabAt FormalRV.Audit.CainXu2026.SemanticProof.cxGadgets aenv (F + 18) env
            (Circ.call "hadamards" [GExpr.lit reg, GExpr.lit cm] MapExpr.idM))
          (Circ.seq
            (elabAt FormalRV.Audit.CainXu2026.SemanticProof.cxGadgets aenv (F + 17) env
              (Circ.call "mulFromLowConst" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
                GExpr.lit Ninv, GExpr.lit reg, GExpr.lit acc, GExpr.lit add] MapExpr.idM))
            (elabAt FormalRV.Audit.CainXu2026.SemanticProof.cxGadgets aenv (F + 17) env
              (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit k, GExpr.lit reg,
                GExpr.lit add] MapExpr.idM))) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ hl₁ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₂ hl₃)
  · apply block_of_pairActionK sCoset FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 5) dim c
      _ cosetP _
      (fun z ↦ prepZeroN bits reg acc add z) _ sCoset_binders sCoset_assumes sCoset_ensures
      (hc.get "dim" dim)
      (fun g z ↦ by
        have h := hc.word (by simp) g z
        have := cosetP_value cx_coset_lk (F + 1) _ (h.get "bits" bits) (h.get "regBase" reg)
          (h.get "accBase" acc) (h.get "addBase" add) (wordVar c g z)
        rwa [show F + 1 + 4 = F + 5 by omega] at this)
      (coset_Q "kOff" (by decide) (by decide) cx_coset_lk F c hc)
      (coset_Qw "kOff" (by decide) F c hc)
    intro g hreq
    have G := coset_geom "kOff" _ sCoset_requires _ _ (hc.amp g) hreq
    have hsep := G.L.sep; have hfit := G.L.fits; have hra := G.hra; have hcm := G.hcm
    exact FormalRV.Audit.SharedGadgets.FullState.coset_action G
      (FormalRV.Audit.GidneyEkera2021.FullState.had_rowAction F dim reg cm _ h1 G.hcm0 (by omega) C₁
        (Transport.shared_back (b1 := FullState.newHad) (b2 := Transport.sHad)
          ⟨rfl, rfl, rfl, rfl⟩ (by apps_ok FormalRV.Audit.CainXu2026.Transport.sHad)
          (by apps_ok FormalRV.Audit.CainXu2026.Transport.sHad) hr₁))
      (FormalRV.Audit.GidneyEkera2021.FullState.mfl_rowAction F dim bits cm N Ninv reg acc add _ h2
        ⟨G.L, G.hcm0, G.hcm, G.hinv, G.hNi, G.hN, G.hra⟩ C₂
        (Transport.shared_back (b1 := FullState.newMFL) (b2 := Transport.sMFL)
          ⟨rfl, rfl, rfl, rfl⟩ (by apps_ok FormalRV.Audit.CainXu2026.Transport.sMFL)
          (by apps_ok FormalRV.Audit.CainXu2026.Transport.sMFL) hr₂))
      (FormalRV.Audit.GidneyEkera2021.FullState.aci_rowAction (F + 5) dim bits k reg add _ h3
        ⟨G.L.positive, by omega, by omega⟩ C₃
        (Transport.shared_back (b1 := FullState.newACI) (b2 := Transport.sACI)
          ⟨rfl, rfl, rfl, rfl⟩ (by apps_ok FormalRV.Audit.CainXu2026.Transport.sACI)
          (by apps_ok FormalRV.Audit.CainXu2026.Transport.sACI) hr₃))

#verify_clean coset_parsedCall

end FormalRV.Audit.CainXu2026.CxCoset
