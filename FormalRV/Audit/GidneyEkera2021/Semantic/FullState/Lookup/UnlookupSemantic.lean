import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookupRow
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookPhaseupSemantic

/-!
# `ge2021Unlookup` with its fair-record outcomes

This module proves the authored row of `ge2021Unlookup`, its fair-record `outcomes` included, for
any five commands meeting the calls' rows (`unl_semantic`). After the two products the state is a
superposition that meets the phase-up row's `assumes` with trace one (`unl_pre_of_U2`), so the
phase-up row's own semantics supplies the record outcomes. `unl_parsedCall` gives the parsed call
and its row from the five calls' rows.
-/

set_option autoImplicit false

/-! ## `ge2021Unlookup`: `SemanticAt`, its fair-record `outcomes` included

On a valid input the row's `assumes` is one superposition of admitted words. After the two
products it is a superposition that meets the phase-up row's `assumes` (its amplitudes summed
per word, `wordKet_reindex`), with trace one (`unl_pre_of_U2`: the product maps have the same
fibres). So the phase-up row's own `SemanticAt` gives its record `i` probability `1/2`. Each
release row is injective on its admitted words and keeps the phase-up records
(`ppr_out_inj`), so it keeps that probability (`MargAction.bornWeight`). The output has trace
one because the row's pre and post word maps have the same fibres (`unl_pre_of_out`,
`unl_out_of_pre`). Every call enters through its row only: the products and releases through
their actions, the phase-up through its action and its `SemanticAt`. -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Audit.SharedGadgets.FullState
open scoped ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.SharedGadgets.SemanticProof (posOf tripOff)
open FormalRV.Audit.GidneyEkera2021.WordContract FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract
open Matrix

theorem unl_outcomes :
    newUNL.outcomes = .prCmp (.one .c (.var "i")) (.lit 1) .eq ((SExpr.lit 1).div (.lit 2)) :=
  rfl

section UnlWords

variable {dim W pb ps sl ss w kL kH ab pl ph tOff cb : Nat} {T : Nat → Nat}

/-- the input word, from the word after the two products -/
theorem unl_pre_of_U2 (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) (z : Nat) :
    unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z =
      setRegN (setRegN (unlU2 W pb ps sl ss w kL kH ab pl ph tOff cb T z) pl (2 ^ kL) 0) ph
        (2 ^ kH) 0 := by
  have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
    G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases h1 : pl ≤ q ∧ q < pl + 2 ^ kL
  · rw [unlP_band G z (Or.inl h1)]
    simp (disch := omega) only [testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit]
  · by_cases h2 : ph ≤ q ∧ q < ph + 2 ^ kH
    · rw [unlP_band G z (Or.inr (Or.inl h2))]
      simp (disch := omega) only [testBit_setRegN_in, Nat.zero_testBit]
    · simp (disch := omega) only [unlU2, unlU1, ppPostN, testBit_setRegN_out]

/-- the output word, from the input word -/
theorem unl_out_of_pre (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) (z : Nat) :
    setRegN (unlQN W pb ps sl ss kL kH pl ph z) cb (cb + W + pprM kL + pprM kH - cb) 0 =
      setRegN (posSetN pb ps sl ss (unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z) W 0) cb
        (cb + W + pprM kL + pprM kH - cb) 0 := by
  have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
    G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : ∃ j, j < W ∧ q = posWireN pb ps sl ss j
  · obtain ⟨j, hj, rfl⟩ := hq
    have o3 := hcb j hj
    simp (disch := omega) only [unlQN, testBit_setRegN_out,
      testBit_posSetN_at _ _ _ _ _ _ _ _ hinj hj]
  · push Not at hq
    rcases unl_regions G q with h | h | h | h | h | h <;>
      simp (disch := omega) only [unlQN, testBit_setRegN_out, testBit_setRegN_in,
        Nat.zero_testBit, testBit_posSetN_off _ _ _ _ _ _ _ q hq, unlP_band G z,
        unlP_other G z hq]

/-- the input word, from the output word -/
theorem unl_pre_of_out (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) (z : Nat) :
    unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z =
      posSetN pb ps sl ss
        (setRegN (unlQN W pb ps sl ss kL kH pl ph z) cb (cb + W + pprM kL + pprM kH - cb) 0) W
        (T (tOff + getRegN (setRegN (unlQN W pb ps sl ss kL kH pl ph z) cb
          (cb + W + pprM kL + pprM kH - cb) 0) ab w)) := by
  have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
    G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  have hga : getRegN (setRegN (unlQN W pb ps sl ss kL kH pl ph z) cb
      (cb + W + pprM kL + pprM kH - cb) 0) ab w = getRegN z ab w := by
    rw [getRegN_setRegN_off (by omega)]
    unfold unlQN
    exact getRegN_congr (fun j hj ↦ by
      rw [testBit_posSetN_off _ _ _ _ _ _ _ _ (fun i hi he ↦ hadr i hi j hj he.symm),
        testBit_setRegN_out (by omega), testBit_setRegN_out (by omega)])
  rw [hga]
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : ∃ j, j < W ∧ q = posWireN pb ps sl ss j
  · obtain ⟨j, hj, rfl⟩ := hq
    rw [unlPreN, testBit_posSetN_at _ _ _ _ _ _ _ _ hinj hj,
      testBit_posSetN_at _ _ _ _ _ _ _ _ hinj hj]
  · push Not at hq
    rw [unlPreN, testBit_posSetN_off _ _ _ _ _ _ _ q hq, testBit_posSetN_off _ _ _ _ _ _ _ q hq]
    rcases unl_regions G q with h | h | h | h | h | h <;>
      simp (disch := omega) only [unlQN, testBit_setRegN_out, testBit_setRegN_in,
        Nat.zero_testBit, testBit_posSetN_off _ _ _ _ _ _ _ q hq]

end UnlWords

/-- a release row's output map is injective on its admitted words -/
theorem ppr_out_inj {ab pp k cb : Nat} (hsep : ab + k ≤ pp) (hcb : pp + 2 ^ k ≤ cb) {x x' : Nat}
    (hx : pprPreN ab pp k cb x = x) (hx' : pprPreN ab pp k cb x' = x')
    (h : setRegN (pprQ pp k x) cb (cb + pprM k - cb) 0 =
      setRegN (pprQ pp k x') cb (cb + pprM k - cb) 0) : x = x' := by
  have hb : ∀ q, ¬ (pp ≤ q ∧ q < pp + 2 ^ k) → ¬ (cb ≤ q ∧ q < cb + pprM k) →
      x.testBit q = x'.testBit q := by
    have := Nat.two_pow_pos k
    intro q h1 h2
    have := congrArg (fun y ↦ y.testBit q) h
    simpa (disch := omega) only [pprQ, testBit_setRegN_out] using this
  have := Nat.two_pow_pos k
  have ha : getRegN x ab k = getRegN x' ab k :=
    getRegN_congr (fun j hj ↦ hb _ (by omega) (by omega))
  rw [← hx, ← hx']
  apply Nat.eq_of_testBit_eq
  intro q
  unfold pprPreN
  rw [testBit_setRegN, testBit_setRegN, testBit_setRegN, testBit_setRegN, ha]
  split_ifs with h1 h2 <;> first | rfl | exact hb q h2 h1

/-- **`ge2021Unlookup`'s authored row, fair-record `outcomes` included**, for any five
commands meeting the calls' rows, the phase-up's `SemanticAt` included. -/
theorem unl_semantic (F dim W pb ps sl ss w ab pl ph tv cb : Nat) (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (unlBinds dim W pb ps sl ss w ab pl ph tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (hrb : c.recBase = cb)
    (C1 C2 C3 C4 C5 : BaseCom dim)
    (hr : UNLGeom dim W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph cb →
      UNLTable W (w / 2) (w - w / 2) tv T tb →
        UnlRows dim W pb ps sl ss w ab pl ph tv cb tb C1 C2 C3 C4 C5)
    (s3 : underBinders newDefs (F + 2 * W + 5) newUPP.binders
      (bindCtx c (uppBinds dim W pb ps sl ss (w / 2) (w - w / 2) pl ph tv cb)) (fun cc ↦
        SProp'.holds newDefs (F + 2 * W + 5) cc newUPP.requires →
          SemanticAt newUPP newDefs (F + 2 * W + 5) cc dim C3)) :
    underBinders newDefs (F + 2 * W + 5) newUNL.binders c (fun cc ↦
      SProp'.holds newDefs (F + 2 * W + 5) cc newUNL.requires →
        SemanticAt newUNL newDefs (F + 2 * W + 5) cc dim
          (Com.useq C1 (Com.useq C2 (Com.useq C3 (Com.useq C4 C5))))) := by
  rw [unl_binders]
  intro j hj g hreq
  have hW : toN (SExpr.evalF newDefs (F + 2 * W + 5) c (.var "W")) = W :=
    valN_toN (valN_var _ _ _ _ _ (hc.get "W" W))
  rw [hW] at hj
  set cc := ampCtx (c.withVar "i" ((j : Nat) : ℂ)) g with hccd
  replace hreq : SProp'.holds newDefs (F + 2 * W + 5) cc newUNL.requires := hreq
  show SemanticAt newUNL newDefs (F + 2 * W + 5) cc dim _
  have hci := hc.bind "i" (by simp) ((j : Nat) : ℂ)
  obtain ⟨G0, hT⟩ := unl_geom (F + 2 * W + 1) cc (hci.amp g) harrT harr hreq
  have R := hr G0 hT
  have ⟨hW0, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
    G0
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  have hBA : BlockAt unlA newDefs (F + 2 * W + 5) cc dim
      (Com.useq C1 (Com.useq C2 (Com.useq C3 (Com.useq C4 C5)))) := by
    have hB := unl_blockA F dim W pb ps sl ss w ab pl ph tv cb T tb _ hci harrT harr
      C1 C2 C3 C4 C5 hr
    unfold Block at hB
    rw [unlA_binders] at hB
    exact hB g hreq
  have hx := fun z ↦ hci.word (by simp) g z
  have hR3 : ∀ w' ∈ restWires dim (gapWires dim cb (cb + W)), cb ≤ w' ∧ w' < cb + W :=
    fun w' hw' ↦ (mem_gapRest (by omega) w').mp hw'
  have hR4 : ∀ w' ∈ restWires dim (gapWires dim (cb + W) (cb + W + pprM (w / 2))),
      cb + W ≤ w' ∧ w' < cb + W + pprM (w / 2) :=
    fun w' hw' ↦ (mem_gapRest (by omega) w').mp hw'
  have hR5 : ∀ w' ∈ restWires dim (gapWires dim (cb + W + pprM (w / 2))
      (cb + W + pprM (w / 2) + pprM (w - w / 2))),
      cb + W + pprM (w / 2) ≤ w' ∧ w' < cb + W + pprM (w / 2) + pprM (w - w / 2) :=
    fun w' hw' ↦ (mem_gapRest (by omega) w').mp hw'
  have hlt := fun z (hz : z < 2 ^ dim) ↦ unl_lt (T := T) (tOff := tv) G0 hz
  refine ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, fun ρ hρ ↦ ?_⟩
  have hρ0 := fullKet_state newDefs (F + 2 * W + 5) dim (c.withVar "i" ((j : Nat) : ℂ)) g unlPreE
    (unlPreN W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T) (hci.get "dim" dim)
    (fun z ↦ unlPreE_value F _ (hx z) harrT (wordVar _ g z) hsl) ρ hρ.2.1
  -- after the two products: a valid state meeting the phase-up row's `assumes`
  obtain ⟨ρ2, hρ2⟩ : ∃ ρ2, ρ2 = c_eval C2 (c_eval C1 ρ) := ⟨_, rfl⟩
  have s2 : ρ2 = wordKet dim (unlU2 W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T) g *
      (wordKet dim (unlU2 W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T) g)ᴴ := by
    rw [hρ2, hρ0]
    exact unl_products G0 C1 C2 R.r1 R.r2 g
  have hv2 : ValidState ρ2 := by
    refine ⟨by rw [s2]; exact wordKet_posSemidef dim _ g, ?_⟩
    rw [s2, ← trace_wordKet_congr dim
      (unlPreN W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T)
      (unlU2 W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T) g
      (fun z hz ↦ (hlt z hz).1) (fun z hz ↦ (hlt z hz).2.2.1)
      (fun z z' _ _ ↦ fibres_of_maps
        (fun y ↦ setRegN (setRegN y pl (2 ^ (w / 2)) 0) ph (2 ^ (w - w / 2)) 0)
        (fun y ↦ ppPostN (ab + w / 2) ph (w - w / 2) (ppPostN ab pl (w / 2) y))
        (fun z ↦ unl_pre_of_U2 G0 z) (fun z ↦ rfl) z z'), ← hρ0]
    exact hρ.1.2
  have hb3 : Binds (bindCtx c (uppBinds dim W pb ps sl ss (w / 2) (w - w / 2) pl ph tv cb))
      (uppBinds dim W pb ps sl ss (w / 2) (w - w / 2) pl ph tv cb) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have hb3i := hb3.bind "i" (by simp) ((j : Nat) : ℂ)
  have UG : UPPGeom dim W pb ps sl ss (w / 2) (w - w / 2) pl ph cb :=
    ⟨hW0, hsl, hps, hinj, hlo, hhi, hdim, hlh, hhd, hhc, hcb, by omega⟩
  set α3 : Nat → ℂ := fun y ↦ ∑ z ∈ Finset.range (2 ^ dim),
    if unlU2 W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T z = y then g z else 0
    with hα3d
  set c3 := ampCtx ((bindCtx c (uppBinds dim W pb ps sl ss (w / 2) (w - w / 2) pl ph tv cb)
    ).withVar "i" ((j : Nat) : ℂ)) α3 with hc3d
  have hW3 : toN (SExpr.evalF newDefs (F + 2 * W + 5)
      (bindCtx c (uppBinds dim W pb ps sl ss (w / 2) (w - w / 2) pl ph tv cb)) (.var "W")) = W :=
    valN_toN (valN_var _ _ _ _ _ (hb3.get "W" W))
  have sem3 : SemanticAt newUPP newDefs (F + 2 * W + 5) c3 dim C3 := by
    have h := s3
    rw [upp_binders] at h
    exact h j (by rw [hW3]; exact hj) α3 (upp_req (F + 2 * W + 4) c3 (hb3i.amp α3) UG)
  have hA3 : StateAssertionHolds newDefs (F + 2 * W + 5) c3 dim newUPP.assumes ρ2 := by
    refine ⟨?_, by
      rw [upp_assumes]
      simp only [cregHolds, List.not_mem_nil, false_implies, implies_true]⟩
    rw [s2, ← wordKet_reindex dim (uppPreN W pb ps sl ss (w / 2) (w - w / 2) pl ph tv cb tb)
      (unlU2 W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T) g
      (fun z hz ↦ (hlt z hz).2.2.1) (fun z _ ↦ unl_adm3 G0 hT z)]
    exact fullKet_holds newDefs (F + 2 * W + 5) dim _ α3 uppPreE _ (hb3i.get "dim" dim)
      (fun z ↦ uppPreE_value F _ (hb3i.word (by simp) α3 z) harr (wordVar _ α3 z) hsl)
  have out3 := (sem3.2.2 ρ2 ⟨hv2, hA3⟩).2.2
  -- the phase-up's records, kept by both releases
  obtain ⟨ρ3, hρ3⟩ : ∃ ρ3, ρ3 = c_eval C3 ρ2 := ⟨_, rfl⟩
  have f3 : forgetRest dim (restWires dim (gapWires dim cb (cb + W))) ρ3 =
      wordKet dim (unlU3 W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T) g *
        (wordKet dim (unlU3 W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T) g)ᴴ := by
    rw [hρ3]; exact unl_upp_step G0 hT C3 R.r3 g ρ2 s2
  have hρ3p : ρ3.PosSemidef := by rw [hρ3]; exact c_eval_psd_preserving _ _ hv2.1
  obtain ⟨ρ4, hρ4⟩ : ∃ ρ4, ρ4 = c_eval C4 ρ3 := ⟨_, rfl⟩
  have f4 : forgetRest dim (restWires dim (gapWires dim (cb + W) (cb + W + pprM (w / 2))) ++
      restWires dim (gapWires dim cb (cb + W))) ρ4 =
      wordKet dim (unlU4 W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T) g *
        (wordKet dim (unlU4 W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T) g)ᴴ := by
    rw [hρ4]; exact unl_release_low G0 C4 R.r4 ρ3 hρ3p g f3
  have hρ4p : ρ4.PosSemidef := by rw [hρ4]; exact c_eval_psd_preserving _ _ hρ3p
  have hs3 : setProj dim (fun x ↦ pprPreN ab pl (w / 2) (cb + W) x = x) * ρ3 *
      (setProj dim (fun x ↦ pprPreN ab pl (w / 2) (cb + W) x = x))ᴴ = ρ3 :=
    setSupport_of_forgetRest _ (restWires dim (gapWires dim cb (cb + W))) (gapRest_lt (by omega))
      (fun w' hw' ↦ by
        have := hR3 w' hw'
        exact pprPre_frame (fun j hj ↦ by omega) (by omega) (by omega)) ρ3 hρ3p
      (by rw [f3]; exact setProj_wordKet _ _ g (fun z hz ↦ ⟨(hlt z hz).2.2.2.1, unl_adm4 G0 z⟩))
  have hs4 : setProj dim (fun x ↦
        pprPreN (ab + w / 2) ph (w - w / 2) (cb + W + pprM (w / 2)) x = x) * ρ4 *
      (setProj dim (fun x ↦
        pprPreN (ab + w / 2) ph (w - w / 2) (cb + W + pprM (w / 2)) x = x))ᴴ = ρ4 :=
    setSupport_of_forgetRest _ (restWires dim (gapWires dim (cb + W) (cb + W + pprM (w / 2))) ++
      restWires dim (gapWires dim cb (cb + W)))
      (fun w' hw' ↦ by
        rcases List.mem_append.mp hw' with h | h
        · have := hR4 w' h; omega
        · have := hR3 w' h; omega)
      (fun w' hw' ↦ by
        have hw : cb ≤ w' ∧ w' < cb + W + pprM (w / 2) := by
          rcases List.mem_append.mp hw' with h | h
          · have := hR4 w' h; omega
          · have := hR3 w' h; omega
        exact pprPre_frame (fun j hj ↦ by omega) (by omega) (by omega)) ρ4 hρ4p
      (by rw [f4]; exact setProj_wordKet _ _ g (fun z hz ↦ ⟨(hlt z hz).2.2.2.2, unl_adm5 G0 z⟩))
  have hq : cb + j < dim := by omega
  have bw4 := R.r4.bornWeight (gapRest_lt (by omega)) _ (fun _ _ hx ↦ hx)
    (fun x hx _ ↦ setRegN_lt (setRegN_lt hx (by omega)) (by omega))
    (fun x x' _ _ hx hx' h ↦ ppr_out_inj (by omega) (by omega) hx hx' h) hq
    (fun w' hw' ↦ by have := hR4 w' hw'; omega)
    (fun x _ _ ↦ by simp (disch := omega) only [pprQ, testBit_setRegN_out]) 1 ρ3 hs3
  have bw5 := R.r5.bornWeight (gapRest_lt (by omega)) _ (fun _ _ hx ↦ hx)
    (fun x hx _ ↦ setRegN_lt (setRegN_lt hx (by omega)) (by omega))
    (fun x x' _ _ hx hx' h ↦ ppr_out_inj (by omega) (by omega) hx hx' h) hq
    (fun w' hw' ↦ by have := hR5 w' hw'; omega)
    (fun x _ _ ↦ by simp (disch := omega) only [pprQ, testBit_setRegN_out]) 1 ρ4 hs4
  rw [← hρ4] at bw4
  have hfin := unl_chain G0 hT C1 C2 C3 C4 C5 R.r1 R.r2 R.r3 R.r4 R.r5 g
  rw [← hρ0] at hfin
  refine ⟨⟨c_eval_psd_preserving _ _ hρ.1.1, ?_⟩, ⟨⟨hBA ρ hρ.2.1, ?_⟩, ?_⟩⟩
  · rw [← FormalRV.QParamSpec.BasisForget.trace_forgetRest dim
      (restWires dim (gapWires dim cb (cb + W + pprM (w / 2) + pprM (w - w / 2))))
      (gapRest_lt (by omega)), hfin, ← trace_wordKet_congr dim
      (unlPreN W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T)
      (fun z ↦ setRegN (unlQN W pb ps sl ss (w / 2) (w - w / 2) pl ph z) cb
        (cb + W + pprM (w / 2) + pprM (w - w / 2) - cb) 0) g
      (fun z hz ↦ (hlt z hz).1)
      (fun z hz ↦ setRegN_lt (posSetN_lt (setRegN_lt (setRegN_lt hz (by omega)) (by omega))
        hdim) (by omega))
      (fun z z' _ _ ↦ fibres_of_maps
        (fun y ↦ posSetN pb ps sl ss y W (T (tv + getRegN y ab w)))
        (fun y ↦ setRegN (posSetN pb ps sl ss y W 0) cb
          (cb + W + pprM (w / 2) + pprM (w - w / 2) - cb) 0)
        (fun z ↦ unl_pre_of_out G0 z) (fun z ↦ unl_out_of_pre G0 z) z z'), ← hρ0]
    exact hρ.1.2
  · rw [unl_ensures]
    simp only [cregHolds, List.not_mem_nil, false_implies, implies_true]
  · have hv1 : ∀ cx : Ctx, toN (SExpr.evalF newDefs (F + 2 * W + 5) cx (.lit 1)) = 1 :=
      fun cx ↦ valN_toN (evalF_lit_any _ _ _ _)
    have hb2 : ∀ cx : Ctx,
        SExpr.evalF newDefs (F + 2 * W + 5) cx ((SExpr.lit 1).div (.lit 2)) = 1 / 2 :=
      fun cx ↦ by simp [SExpr.evalF]
    have hwires : ∀ (cx : Ctx), cx.recBase = cb → cx.lookupVar "i" = ((j : Nat) : ℂ) →
        Band.wires newDefs (F + 2 * W + 5) cx (.one .c (.var "i")) = [cb + j] :=
      fun cx h1 h2 ↦ by
        simp only [Band.wires, valN_toN (valN_var _ _ _ _ _ h2), h1, beq_self_eq_true, ite_true]
    unfold specOutcomes at out3 ⊢
    rw [upp_outcomes] at out3
    rw [unl_outcomes]
    simp only [outcomesHolds] at out3 ⊢
    rw [hwires c3 hrb (by simp [hc3d, ampCtx, bindCtx, Ctx.withVar, Ctx.lookupVar]), hv1, hb2,
      ← hρ3] at out3
    rw [hwires cc hrb (by simp [hccd, ampCtx, Ctx.withVar, Ctx.lookupVar]), hv1, hb2,
      c_eval_useq, c_eval_useq, c_eval_useq, c_eval_useq, ← hρ2, ← hρ3, ← hρ4, bw5, bw4]
    exact out3

/-- **`ge2021Unlookup`, the parsed call and its row**, from its five calls' rows: the `Block`
at every record index and (on its declared record base) `SemanticAt`, the fair-record `outcomes`
included. -/
theorem unl_parsedCall (F G dim W pb ps sl ss w ab pl ph tv cb : Nat) (T tb : Nat → Nat)
    (c : Ctx) (hc : Binds c (unlBinds dim W pb ps sl ss w ab pl ph tv cb)) (aenv : ArrEnv)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 16) eenv
        (Circ.call "ge2021Unlookup"
          [GExpr.lit W, GExpr.lit pb, GExpr.lit ps, GExpr.lit sl, GExpr.lit ss, GExpr.lit w,
            GExpr.lit ab, GExpr.lit pl, GExpr.lit ph, GExpr.lit tv, GExpr.lit cb]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newUNL newDefs (F + 2 * W + 5) c dim C
      ∧ (c.recBase = cb → underBinders newDefs (F + 2 * W + 5) newUNL.binders c (fun cc ↦
          SProp'.holds newDefs (F + 2 * W + 5) cc newUNL.requires →
            SemanticAt newUNL newDefs (F + 2 * W + 5) cc dim C)) := by
  have b1 : Binds (bindCtx c (ppBinds dim (w / 2) ab pl)) (ppBinds dim (w / 2) ab pl) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have b2 : Binds (bindCtx c (ppBinds dim (w - w / 2) (ab + w / 2) ph))
      (ppBinds dim (w - w / 2) (ab + w / 2) ph) := by simp [Binds, bindCtx, Ctx.lookupVar]
  have b3 : Binds (bindCtx c (uppBinds dim W pb ps sl ss (w / 2) (w - w / 2) pl ph tv cb))
      (uppBinds dim W pb ps sl ss (w / 2) (w - w / 2) pl ph tv cb) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have b4 : Binds (bindCtx c (pprBinds dim (w / 2) ab pl (cb + W)))
      (pprBinds dim (w / 2) ab pl (cb + W)) := by simp [Binds, bindCtx, Ctx.lookupVar]
  have b5 : Binds (bindCtx c (pprBinds dim (w - w / 2) (ab + w / 2) ph (cb + W + pprM (w / 2))))
      (pprBinds dim (w - w / 2) (ab + w / 2) ph (cb + W + pprM (w / 2))) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C1, l1, r1⟩ := pp_parsedCall F (G + 7) dim (w / 2) ab pl _ b1 aenv eenv venv
  obtain ⟨C2, l2, r2⟩ := pp_parsedCall F (G + 6) dim (w - w / 2) (ab + w / 2) ph _ b2 aenv
    eenv venv
  obtain ⟨C3, l3, r3, s3⟩ := upp_parsedCall F G dim W pb ps sl ss (w / 2) (w - w / 2) pl ph tv cb tb
    _ b3 aenv htb harr eenv venv
  obtain ⟨C4, l4, r4⟩ := ppr_parsedCall F (G + 1) dim (w / 2) ab pl (cb + W) _ b4 aenv eenv venv
  obtain ⟨C5, l5, r5⟩ := ppr_parsedCall F (G + 1) dim (w - w / 2) (ab + w / 2) ph
    (cb + W + pprM (w / 2)) _ b5 aenv eenv venv
  have hr : UNLGeom dim W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph cb →
      UNLTable W (w / 2) (w - w / 2) tv T tb →
        UnlRows dim W pb ps sl ss w ab pl ph tv cb tb C1 C2 C3 C4 C5 := fun G0 _ ↦ by
    have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
      G0
    have := Nat.two_pow_pos (w / 2)
    have := Nat.two_pow_pos (w - w / 2)
    have UG : UPPGeom dim W pb ps sl ss (w / 2) (w - w / 2) pl ph cb :=
      ⟨hW, hsl, hps, hinj, hlo, hhi, hdim, hlh, hhd, hhc, hcb, by omega⟩
    exact ⟨pp_rowAction F dim (w / 2) ab pl _ b1 ⟨hkL, by omega, by omega⟩ C1 r1,
      pp_rowAction F dim (w - w / 2) (ab + w / 2) ph _ b2 ⟨hkH, by omega, by omega⟩ C2 r2,
      upp_rowAction F dim W pb ps sl ss (w / 2) (w - w / 2) pl ph tv cb tb _ b3 harr UG
        (fun g' ↦ upp_req (F + 2 * W + 4) _ ((b3.bind "i" (by simp) _).amp g') UG) C3 r3,
      ppr_rowAction F dim (w / 2) ab pl (cb + W) _ b4
        ⟨by omega, by omega, by omega, by omega⟩ C4 r4,
      ppr_rowAction F dim (w - w / 2) (ab + w / 2) ph (cb + W + pprM (w / 2)) _ b5
        ⟨by omega, by omega, by omega, by omega⟩ C5 r5⟩
  refine ⟨_, unl_lower dim W pb ps sl ss w ab pl ph tv cb G aenv eenv venv C1 C2 C3 C4 C5
    l1 l2 l3 l4 l5, ?_, fun hrb ↦ unl_semantic F dim W pb ps sl ss w ab pl ph tv cb T tb c hc
      harrT harr hrb C1 C2 C3 C4 C5 hr (s3 hrb)⟩
  rw [block_idx unl_binders]
  intro j _
  exact unl_blockA F dim W pb ps sl ss w ab pl ph tv cb T tb _ (hc.bind "i" (by simp) _) harrT
    harr C1 C2 C3 C4 C5 hr

#verify_clean unl_pre_of_U2
#verify_clean unl_out_of_pre
#verify_clean unl_pre_of_out
#verify_clean ppr_out_inj
#verify_clean unl_semantic
#verify_clean unl_parsedCall

end FormalRV.Audit.GidneyEkera2021.FullState
