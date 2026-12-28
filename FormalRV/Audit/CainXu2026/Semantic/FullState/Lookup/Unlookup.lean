import FormalRV.Audit.CainXu2026.Semantic.FullState.Lookup.PhaseFixup
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LookupAddSupport

/-!
# Cain–Xu `cxUnlookup`: the phase fixup's row, then the two releases

This module finishes `cxPhaseFixup` and proves the row of `cxUnlookup`. `pf_req` derives the fixup's
`requires` from the unlookup geometry and the packed table law, and `pf_rowAction` is the fixup
row's marginal action. For `cxUnlookup` it shows that the fixup admits the unlookup's input
(`unlx_pfAdm`, `unlx_pfOut`), that the three rows compose (`unlx_chain`), and proves the row from
its three calls' rows only (`unlx_parsedCall`), with its marginal action `unlx_rowAction`.
-/

set_option autoImplicit false

/-! ## `cxPhaseFixup`: the requires from the geometry, and the row's action for its callers -/

namespace FormalRV.Audit.CainXu2026.CxFixup

open FormalRV.Audit.GidneyEkera2021
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (unlBinds readsAt_var UNLGeom UNLTable)
open FormalRV.Audit.GidneyEkera2021.FullState (posWire_valueN halfLo_new halfHi_new tbar_encode)
open FormalRV.QParamSpec.GenvCongr (block_defEnv_congr)

/-- the unlookup geometry and the packed table law give the fixup's requires -/
theorem pf_req (F : Nat) (c : Ctx) {dim W pb ps sl ss w ab pl ph tv cb : Nat}
    {T tb : Nat → Nat} (hc : Binds c (unlBinds dim W pb ps sl ss w ab pl ph tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : UNLGeom dim W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph cb)
    (hT : UNLTable W (w / 2) (w - w / 2) tv T tb) :
    SProp'.holds FormalRV.Audit.GidneyEkera2021.FullState.newDefs (F + 4) c sPF.requires := by
  have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
    G
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.GidneyEkera2021.FullState.newDefs fu c' s x hs
  have hW' : toN (SExpr.evalF FullState.newDefs (F + 4) c (.var "W")) = W :=
    valN_toN (v _ _ _ (hc.get "W" W) _)
  have pw : ∀ (c' : Ctx) (m : String) (i : Nat),
      Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      c'.lookupVar m = (i : ℂ) →
      SExpr.evalF FullState.newDefs (F + 4) c' (.app "posWire" [.var "posBase",
        .var "posStride", .var "segLen", .var "segStride", .var m]) =
        (posWireN pb ps sl ss i : ℂ) := by
    intro c' m i hc' hm
    exact posWire_valueN (F + 3) c' _ _ _ _ _ pb ps sl ss i hsl
      (v _ _ _ (hc'.get "posBase" pb) _) (v _ _ _ (hc'.get "posStride" ps) _)
      (v _ _ _ (hc'.get "segLen" sl) _) (v _ _ _ (hc'.get "segStride" ss) _) (v _ _ _ hm _)
  have hb : ∀ (c' : Ctx) (s : String), Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      s ∉ ["dim", "W", "posBase", "posStride", "segLen", "segStride", "w", "addrBase", "ppLow",
        "ppHigh", "tOff", "cb"] → ∀ x : ℂ, Binds (c'.withVar s x)
          (unlBinds dim W pb ps sl ss w ab pl ph tv cb) := by
    intro c' s hc' hs x
    exact hc'.bind s (fun p hp he ↦ hs (by rw [← he]; exact List.mem_map_of_mem hp)) x
  have pL : ∀ (c' : Ctx), Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      SExpr.evalF FormalRV.Audit.GidneyEkera2021.FullState.newDefs (F + 4) c'
        ((SExpr.lit 2).pow (.app "halfLo" [.var "w"])) = ((2 ^ (w / 2) : Nat) : ℂ) :=
    fun c' hc' ↦ valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (halfLo_new (F + 3) c' (hc'.get "w" w))
  have pH : ∀ (c' : Ctx), Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      SExpr.evalF FormalRV.Audit.GidneyEkera2021.FullState.newDefs (F + 4) c'
        ((SExpr.lit 2).pow (.app "halfHi" [.var "w"])) = ((2 ^ (w - w / 2) : Nat) : ℂ) :=
    fun c' hc' ↦ valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (halfHi_new (F + 3) c' (hc'.get "w" w))
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) hW,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "w" w) _) (by omega),
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "segLen" sl) _) hsl,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "posStride" ps) _) hps,
    ?_, ?_, ?_, ?_, ?_,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrBase" ab) _)
      (v _ _ _ (hc.get "w" w) _)) (v _ _ _ (hc.get "ppLow" pl) _) hal,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppLow" pl) _) (pL c hc))
      (v _ _ _ (hc.get "ppHigh" ph) _) hlh,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _) (pH c hc))
      (v _ _ _ (hc.get "dim" dim) _) hhd,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _) (pH c hc))
      (v _ _ _ (hc.get "cb" cb) _) hhc, ?_,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "cb" cb) _)
      (v _ _ _ (hc.get "W" W) _)) (v _ _ _ (hc.get "dim" dim) _) (by omega),
    tbar_encode F c (hc.get "W" W) (readsAt_var (hc.get "w" w) (by decide) (by decide))
      (readsAt_var (hc.get "tOff" tv) (by decide) (by decide)) harrT harr hT⟩
  · intro i hi j hj hij
    rw [hW'] at hi
    have hcm := hb _ "u" hc (by decide) (i : ℂ)
    rw [valN_toN (v _ _ _ (hcm.get "W" W) _)] at hj
    have hcn := hb _ "v" hcm (by decide) (j : ℂ)
    have hm : ((c.withVar "u" (i : ℂ)).withVar "v" (j : ℂ)).lookupVar "u" = (i : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have hn : ((c.withVar "u" (i : ℂ)).withVar "v" (j : ℂ)).lookupVar "v" = (j : ℂ) :=
      lookupVar_withVar_shadows _ _ _
    exact holds_ne _ _ _ _ _ _ _ (pw _ "u" i hcn hm) (pw _ "v" j hcn hn)
      (hinj i j hi hj (ne_of_holds _ _ _ _ _ _ _ (v _ _ _ hm _) (v _ _ _ hn _) hij))
  · intro m hm S hS
    rw [hW'] at hm
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    rw [valN_toN (pL _ hcm)] at hS
    have hcS := hb _ "S" hcm (by decide) (S : ℂ)
    have hmv : ((c.withVar "u" (m : ℂ)).withVar "S" (S : ℂ)).lookupVar "u" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    exact holds_ne _ _ _ _ _ _ _ (pw _ "u" m hcS hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcS.get "ppLow" pl) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) (hlo m hm S hS)
  · intro m hm S hS
    rw [hW'] at hm
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    rw [valN_toN (pH _ hcm)] at hS
    have hcS := hb _ "S" hcm (by decide) (S : ℂ)
    have hmv : ((c.withVar "u" (m : ℂ)).withVar "S" (S : ℂ)).lookupVar "u" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    exact holds_ne _ _ _ _ _ _ _ (pw _ "u" m hcS hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcS.get "ppHigh" ph) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) (hhi m hm S hS)
  · intro m hm j hj
    rw [hW'] at hm
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    rw [valN_toN (v _ _ _ (hcm.get "w" w) _)] at hj
    have hcj := hb _ "j" hcm (by decide) (j : ℂ)
    have hmv : ((c.withVar "u" (m : ℂ)).withVar "j" (j : ℂ)).lookupVar "u" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    exact holds_ne _ _ _ _ _ _ _ (pw _ "u" m hcj hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcj.get "addrBase" ab) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) (hadr m hm j hj)
  · intro m hm
    rw [hW'] at hm
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    exact holds_lt _ _ _ _ _ _ _ (pw _ "u" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "dim" dim) _) (hdim m hm)
  · intro m hm
    rw [hW'] at hm
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    exact holds_lt _ _ _ _ _ _ _ (pw _ "u" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "cb" cb) _) (hcb m hm)

/-- the `cxPhaseFixup` row's marginal action, read from the row alone -/
theorem pf_rowAction (F dim W pb ps sl ss w ab pl ph tv cb : Nat) (T : Nat → Nat) (c : Ctx)
    (hc : Binds c (unlBinds dim W pb ps sl ss w ab pl ph tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) (hsl : 0 < sl) (hcbd : cb + W ≤ dim)
    (hreq : ∀ g, SProp'.holds FullState.newDefs (F + 2 * W + 6) (ampCtx c g)
      sPF.requires)
    (C : BaseCom dim) (hrow : Block sPF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    (F + 2 * W + 6) c dim C) :
    MargAction C (pfPreN W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T)
      (restWires dim (gapWires dim cb (cb + W)))
      (fun z ↦ setRegN (pfQN W pb ps sl ss (w / 2) (w - w / 2) ab pl ph z) cb (cb + W - cb) 0) := by
  have hx := fun g z ↦ hc.word (by simp) g z
  have hB := (block_defEnv_congr FormalRV.Audit.GidneyEkera2021.FullState.newDefs
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs pfDefs pf_agree
    pf_closed (F + 2 * W + 6) sPF
    (by delta sPF; simp [SpecBlock.appsOf, bindersAppsOf, Assertion.appsOf, Ket.appsOf,
      Writer.appsOf, Band.appsOf, SExpr.appsOf, pfDefs])
    (by delta sPF; simp [SProp'.appsOf, SExpr.appsOf, pfDefs]) dim C c).mpr hrow
  exact margAction_of_gapBlock sPF FullState.newDefs (F + 2 * W + 6) dim c C pfPreE
    (.var "cb") pfHI pfQE (pfPreN W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T)
    (pfQN W pb ps sl ss (w / 2) (w - w / 2) ab pl ph) cb (cb + W) sPF_binders sPF_assumes
    sPF_ensures (hc.get "dim" dim) (by omega) hcbd
    (fun g _ z ↦ pfPreE_value F _ (hx g z) (wordVar c g z) hsl harrT)
    (fun g _ z ↦ pfQE_value F _ (hx g z) (wordVar c g z) hsl)
    (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
    (fun g _ z ↦ evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
      (valN_var _ _ _ _ _ ((hx g z).get "W" W)))
    hreq hB

#verify_clean pf_req
#verify_clean pf_rowAction

end FormalRV.Audit.CainXu2026.CxFixup

/-! ## `cxUnlookup`: the phase fixup's row, then the two releases

CainXu's unlookup calls `cxPhaseFixup` where GE2021's inlines its five calls. Its contract is
GE2021's `ge2021Unlookup` text verbatim, so the words along the way are GE2021's: the fixup's
row takes the input to the word GE2021 reaches after its phase-up, and GE2021's release tail
(both `powerProductRelease` rows) finishes. Each call enters only through its row. -/

namespace FormalRV.Audit.CainXu2026.Unlookup

open FormalRV.Audit.CainXu2026 FormalRV.Audit.GidneyEkera2021
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam FormalRV.QParam.GateLang
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (unlBinds pprBinds pprM pprPreN pprQ ppPostN uppQN
  UNLGeom UNLTable unlPreN unlQN unlU1 unlU2 unlU3 unl_regions unlP_pos unlP_band unlP_other
  unlP_getRegN unl_lt unl_release_tail unlPreE unlQE unlHI)
open FormalRV.Audit.GidneyEkera2021.FullState (unlPreE_value unlQE_value unlHI_value unl_geom
  unlA_binders unl_assumes unl_ensures ppr_rowAction unl_req)
open FormalRV.Audit.CainXu2026.CxFixup (sPF pfPreN pfQN pfDefs pf_agree pf_closed)
open FormalRV.Audit.CainXu2026.CxFullLeaves (fuel_cast)
open FormalRV.QParamSpec.GenvCongr (block_defEnv_congr)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some)
open Matrix

/-! ### The spec -/

qparmspec_def sUNLx from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "cxUnlookup"

theorem unlx_same : Transport.SameRow FullState.unlA sUNLx := ⟨rfl, rfl, rfl, rfl⟩

/-! ### The words -/

section Words

variable {dim W pb ps sl ss w kL kH ab pl ph tOff cb : Nat} {T : Nat → Nat}

/-- the fixup admits the unlookup's input -/
theorem unlx_pfAdm (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) (z : Nat) :
    pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T
        (unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z) =
      unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z := by
  have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
    G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : ∃ j, j < W ∧ q = posWireN pb ps sl ss j
  · obtain ⟨j, hj, rfl⟩ := hq
    rw [pfPreN, testBit_posSetN_at _ _ _ _ _ _ _ _ hinj hj, unlP_pos G z hj,
      unlP_getRegN G z (Nat.le_refl ab) (Nat.le_refl (ab + w))]
  · push Not at hq
    rcases unl_regions G q with h | h | h | h | h | h <;>
      simp (disch := omega) only [pfPreN, testBit_setRegN_out, testBit_setRegN_in,
        Nat.zero_testBit, testBit_posSetN_off _ _ _ _ _ _ _ q hq, unlP_band G z,
        unlP_other G z hq]

/-- the fixup's output on the unlookup's input is GE2021's word after its phase-up -/
theorem unlx_pfOut (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) (z : Nat) :
    setRegN (pfQN W pb ps sl ss kL kH ab pl ph
        (unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z)) cb (cb + W - cb) 0 =
      unlU3 W pb ps sl ss w kL kH ab pl ph tOff cb T z := by
  have hlh := G.hlh
  have hal := G.hal
  have hk := G.hk
  have := Nat.two_pow_pos kL
  simp only [unlU3, unlU2, unlU1, ppPostN, uppQN, pfQN]
  rw [getRegN_setRegN_off (z := unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z)
    (b := pl) (n := 2 ^ kL) (b' := ab + kL) (n' := kH) (by omega)]

/-- **The three rows compose**: the retained state of the command on every admitted
superposition. Each call enters only through its row's action. -/
theorem unlx_chain (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) (C3 C4 C5 : BaseCom dim)
    (h3 : MargAction C3 (pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T)
      (restWires dim (gapWires dim cb (cb + W)))
      (fun z ↦ setRegN (pfQN W pb ps sl ss kL kH ab pl ph z) cb (cb + W - cb) 0))
    (h4 : MargAction C4 (pprPreN ab pl kL (cb + W))
      (restWires dim (gapWires dim (cb + W) (cb + W + pprM kL)))
      (fun z ↦ setRegN (pprQ pl kL z) (cb + W) (cb + W + pprM kL - (cb + W)) 0))
    (h5 : MargAction C5 (pprPreN (ab + kL) ph kH (cb + W + pprM kL))
      (restWires dim (gapWires dim (cb + W + pprM kL) (cb + W + pprM kL + pprM kH)))
      (fun z ↦ setRegN (pprQ ph kH z) (cb + W + pprM kL)
        (cb + W + pprM kL + pprM kH - (cb + W + pprM kL)) 0))
    (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + W + pprM kL + pprM kH)))
      (c_eval (Com.useq C3 (Com.useq C4 C5))
        (wordKet dim (unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T) α *
          (wordKet dim (unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T) α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (unlQN W pb ps sl ss kL kH pl ph z) cb
          (cb + W + pprM kL + pprM kH - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (unlQN W pb ps sl ss kL kH pl ph z) cb
          (cb + W + pprM kL + pprM kH - cb) 0) α)ᴴ := by
  have hcbd := G.hcbd
  have hR3 : ∀ w' ∈ restWires dim (gapWires dim cb (cb + W)), cb ≤ w' ∧ w' < cb + W :=
    fun w' hw' ↦ (mem_gapRest (by omega) w').mp hw'
  have s3 := h3.on_wordKet (gapRest_lt (by omega))
    (unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T) α
    (fun z hz ↦ ⟨(unl_lt G hz).1, unlx_pfAdm G z⟩) (fun z _ w' hw' ↦ by
      have := hR3 w' hw'
      simp (disch := omega) only [testBit_setRegN_in, Nat.zero_testBit])
  have e : (fun z ↦ setRegN (pfQN W pb ps sl ss kL kH ab pl ph
      (unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z)) cb (cb + W - cb) 0) =
      unlU3 W pb ps sl ss w kL kH ab pl ph tOff cb T := funext (unlx_pfOut G)
  rw [e] at s3
  have hρ := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C3 _
    (wordKet_posSemidef dim (unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T) α)
  rw [c_eval_useq, c_eval_useq]
  exact unl_release_tail G C4 C5 h4 h5 _ hρ α s3

end Words

/-! ### The lowering -/

theorem unlx_lower (dim fuel W pb ps sl ss w ab pl ph tv cb : Nat) (aenv : ArrEnv)
    (env venv : VarEnv) (C3 C4 C5 : BaseCom dim)
    (h3 : (elabAt cxGadgets aenv (fuel + 16) env
      (.call "cxPhaseFixup" [.lit W, .lit pb, .lit ps, .lit sl, .lit ss,
        .lit w, .lit ab, .lit pl, .lit ph, .lit tv, .lit cb] .idM)).toBaseCom aenv dim venv 0 =
        some C3)
    (h4 : (elabAt cxGadgets aenv (fuel + 15) env
      (.call "powerProductRelease" [.lit (w / 2), .lit ab, .lit pl, .lit (cb + W)] .idM)).toBaseCom
        aenv dim venv 0 = some C4)
    (h5 : (elabAt cxGadgets aenv (fuel + 15) env
      (.call "powerProductRelease" [.lit (w - w / 2), .lit (ab + w / 2), .lit ph,
        .lit (cb + W + pprM (w / 2))] .idM)).toBaseCom aenv dim venv 0 = some C5) :
    (elabAt cxGadgets aenv (fuel + 18) env
      (.call "cxUnlookup" [.lit W, .lit pb, .lit ps, .lit sl, .lit ss,
        .lit w, .lit ab, .lit pl, .lit ph, .lit tv, .lit cb] .idM)).toBaseCom aenv dim venv 0 =
      some (Com.useq C3 (Com.useq C4 C5)) := by
  have he : elabAt cxGadgets aenv (fuel + 18) env
      (.call "cxUnlookup" [.lit W, .lit pb, .lit ps, .lit sl, .lit ss,
        .lit w, .lit ab, .lit pl, .lit ph, .lit tv, .lit cb] .idM) =
      .seq (elabAt cxGadgets aenv (fuel + 16) env
        (.call "cxPhaseFixup" [.lit W, .lit pb, .lit ps, .lit sl, .lit ss,
          .lit w, .lit ab, .lit pl, .lit ph, .lit tv, .lit cb] .idM))
        (.seq (elabAt cxGadgets aenv (fuel + 15) env
          (.call "powerProductRelease" [.lit (w / 2), .lit ab, .lit pl, .lit (cb + W)] .idM))
          (elabAt cxGadgets aenv (fuel + 15) env
            (.call "powerProductRelease" [.lit (w - w / 2), .lit (ab + w / 2), .lit ph,
              .lit (cb + W + 2 ^ (w / 2) - w / 2 - 1)] .idM))) := rfl
  have hc : cb + W + 2 ^ (w / 2) - w / 2 - 1 = cb + W + pprM (w / 2) := by
    have hp := (w / 2).lt_two_pow_self
    simp only [pprM]
    omega
  rw [he, hc]
  exact toBaseCom_seq_some aenv dim venv 0 _ _ _ _ h3
    (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ h4 h5)

/-! ### The parsed call and its row -/

/-- **`cxUnlookup`, the parsed call and its row**, from its three calls' rows only. -/
theorem unlx_parsedCall (F G dim W pb ps sl ss w ab pl ph tv cb : Nat) (T tb : Nat → Nat)
    (c : Ctx) (hc : Binds c (unlBinds dim W pb ps sl ss w ab pl ph tv cb)) (aenv : ArrEnv)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 18) eenv
        (Circ.call "cxUnlookup"
          [GExpr.lit W, GExpr.lit pb, GExpr.lit ps, GExpr.lit sl, GExpr.lit ss, GExpr.lit w,
            GExpr.lit ab, GExpr.lit pl, GExpr.lit ph, GExpr.lit tv, GExpr.lit cb]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sUNLx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * W + 6) c dim C := by
  have b4 : Binds (bindCtx c (pprBinds dim (w / 2) ab pl (cb + W)))
      (pprBinds dim (w / 2) ab pl (cb + W)) := by simp [Binds, bindCtx, Ctx.lookupVar]
  have b5 : Binds (bindCtx c (pprBinds dim (w - w / 2) (ab + w / 2) ph (cb + W + pprM (w / 2))))
      (pprBinds dim (w - w / 2) (ab + w / 2) ph (cb + W + pprM (w / 2))) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C3, l3, r3⟩ := FormalRV.Audit.CainXu2026.CxFixup.pf_parsedCall F G dim W pb ps sl ss w ab
    pl ph tv cb T tb c hc aenv htb harrT harr eenv venv
  obtain ⟨C4, l4, r4⟩ := Transport.ppr_parsedCall F (G + 5) dim (w / 2) ab pl (cb + W) _ b4 aenv
    eenv venv
  obtain ⟨C5, l5, r5⟩ := Transport.ppr_parsedCall F (G + 5) dim (w - w / 2) (ab + w / 2) ph
    (cb + W + pprM (w / 2)) _ b5 aenv eenv venv
  refine ⟨_, unlx_lower dim G W pb ps sl ss w ab pl ph tv cb aenv eenv venv C3 C4 C5 l3 l4 l5, ?_⟩
  have hx := fun g z ↦ hc.word (by simp) g z
  have hB : Block FullState.unlA FullState.newDefs (F + 2 * W + 6) c dim
      (Com.useq C3 (Com.useq C4 C5)) := by
    by_cases hG : UNLGeom dim W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph cb ∧
        UNLTable W (w / 2) (w - w / 2) tv T tb
    · obtain ⟨G0, hT⟩ := hG
      have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb,
        hcbd⟩ := G0
      have := Nat.two_pow_pos (w / 2)
      have := Nat.two_pow_pos (w - w / 2)
      exact block_of_gapState FullState.unlA FullState.newDefs (F + 2 * W + 6)
        dim c _ unlPreE (.var "cb") unlHI unlQE
        (unlPreN W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T)
        (unlQN W pb ps sl ss (w / 2) (w - w / 2) pl ph) cb
        (cb + W + pprM (w / 2) + pprM (w - w / 2)) unlA_binders unl_assumes unl_ensures
        (hc.get "dim" dim) (by omega) hcbd
        (fun g _ z ↦ fuel_cast (unlPreE_value (F + 1) _ (hx g z) harrT (wordVar c g z) hsl)
          (by omega))
        (fun g _ z ↦ fuel_cast (unlQE_value (F + 1) _ (hx g z) (wordVar c g z) hsl) (by omega))
        (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
        (fun g _ z ↦ unlHI_value (F + 2 * W + 5) _ (hx g z))
        (fun g _ ↦ unlx_chain G0 C3 C4 C5
          (FormalRV.Audit.CainXu2026.CxFixup.pf_rowAction F dim W pb ps sl ss w ab pl ph tv cb T c
          hc harrT hsl (by omega)
            (fun g' ↦ FormalRV.Audit.CainXu2026.CxFixup.pf_req (F + 2 * W + 2) _ (hc.amp g') harrT
            harr G0 hT) C3 r3)
          (ppr_rowAction F dim (w / 2) ab pl (cb + W) _ b4
            ⟨by omega, by omega, by omega, by omega⟩ C4
            (Transport.shared_back (b1 := FullState.newPPR) (b2 := Transport.sPPR)
              ⟨rfl, rfl, rfl, rfl⟩ (by apps_ok Transport.sPPR) (by apps_ok Transport.sPPR) r4))
          (ppr_rowAction F dim (w - w / 2) (ab + w / 2) ph (cb + W + pprM (w / 2)) _ b5
            ⟨by omega, by omega, by omega, by omega⟩ C5
            (Transport.shared_back (b1 := FullState.newPPR) (b2 := Transport.sPPR)
              ⟨rfl, rfl, rfl, rfl⟩ (by apps_ok Transport.sPPR) (by apps_ok Transport.sPPR) r5))
          g)
    · exact block_of_not_req FullState.unlA FullState.newDefs (F + 2 * W + 6)
        dim c _ unlA_binders
        (fun g hr ↦ hG (unl_geom (F + 2 * W + 2) _ (hc.amp g) harrT harr hr))
  exact (block_defEnv_congr FormalRV.Audit.GidneyEkera2021.FullState.newDefs
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs pfDefs pf_agree
    pf_closed (F + 2 * W + 6) sUNLx
    (by delta sUNLx; simp [SpecBlock.appsOf, bindersAppsOf, Assertion.appsOf, Ket.appsOf,
      Writer.appsOf, Band.appsOf, SExpr.appsOf, pfDefs])
    (by delta sUNLx; simp [SProp'.appsOf, SExpr.appsOf, pfDefs]) dim _ c).mp
    (unlx_same.block.mp hB)

/-- the row's marginal action, read from CainXu's row alone -/
theorem unlx_rowAction (F dim W pb ps sl ss w ab pl ph tv cb : Nat) (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (unlBinds dim W pb ps sl ss w ab pl ph tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : UNLGeom dim W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph cb)
    (hT : UNLTable W (w / 2) (w - w / 2) tv T tb)
    (C : BaseCom dim) (hrow : Block sUNLx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    (F + 2 * W + 6) c dim C) :
    MargAction C (unlPreN W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T)
      (restWires dim (gapWires dim cb (cb + W + pprM (w / 2) + pprM (w - w / 2))))
      (fun z ↦ setRegN (unlQN W pb ps sl ss (w / 2) (w - w / 2) pl ph z) cb
        (cb + W + pprM (w / 2) + pprM (w - w / 2) - cb) 0) := by
  have hB := (block_defEnv_congr FormalRV.Audit.GidneyEkera2021.FullState.newDefs
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs pfDefs pf_agree
    pf_closed (F + 2 * W + 6) sUNLx
    (by delta sUNLx; simp [SpecBlock.appsOf, bindersAppsOf, Assertion.appsOf, Ket.appsOf,
      Writer.appsOf, Band.appsOf, SExpr.appsOf, pfDefs])
    (by delta sUNLx; simp [SProp'.appsOf, SExpr.appsOf, pfDefs]) dim C c).mpr hrow
  have hB' : Block FullState.unlA FullState.newDefs (F + 1 + 2 * W + 5) c dim C
      := by
    rw [show F + 1 + 2 * W + 5 = F + 2 * W + 6 by omega]
    exact unlx_same.block.mpr hB
  have hx := fun g z ↦ hc.word (by simp) g z
  exact margAction_of_gapBlock FullState.unlA FullState.newDefs (F + 1 + 2 * W + 5)
    dim c C unlPreE (.var "cb") unlHI unlQE (unlPreN W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph
      tv cb T) (unlQN W pb ps sl ss (w / 2) (w - w / 2) pl ph) cb
    (cb + W + pprM (w / 2) + pprM (w - w / 2)) unlA_binders unl_assumes unl_ensures
    (hc.get "dim" dim) (by omega) G.hcbd
    (fun g _ z ↦ unlPreE_value (F + 1) _ (hx g z) harrT (wordVar _ g z) G.hsl)
    (fun g _ z ↦ unlQE_value (F + 1) _ (hx g z) (wordVar _ g z) G.hsl)
    (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
    (fun g _ z ↦ unlHI_value (F + 1 + 2 * W + 4) _ (hx g z))
    (fun g ↦ unl_req (F + 1 + 2 * W + 1) _ (hc.amp g) harrT harr G hT) hB'

#verify_clean unlx_pfAdm
#verify_clean unlx_pfOut
#verify_clean unlx_chain
#verify_clean unlx_lower
#verify_clean unlx_parsedCall
#verify_clean unlx_rowAction

end FormalRV.Audit.CainXu2026.Unlookup
