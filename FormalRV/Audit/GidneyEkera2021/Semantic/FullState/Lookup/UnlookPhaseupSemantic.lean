import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookPhaseupRow

/-!
# `ge2021UnlookPhaseup` with its fair-record outcomes

This module proves the authored row of `ge2021UnlookPhaseup`, its fair-record `outcomes` included
(`upp_semantic`), for the loop followed by any command meeting the `maskedPhaseParity` row. On a
valid input the loop leaves the record mixture `(1/2)^W · mix` of the uncomputed superposition
(`upp_pair`); the pre and post word maps have the same fibres (`upp_fibres`), so each record reads
`1` with probability `1/2`. `upp_parsedCall` gives the parsed call and its row from the parity
call's parsed call and row alone.
-/

set_option autoImplicit false

/-! ## `ge2021UnlookPhaseup`: `SemanticAt`, its fair-record `outcomes` included

On a valid input the row's `assumes` is one superposition of admitted words. The loop leaves the
record mixture `(1/2)^W · mix` of the uncomputed superposition (`upp_pair`). The pre and post
word maps have the same fibres (`upp_fibres`), so the output has trace one and each record reads
`1` with probability `1/2` (`bandReadsProb_mix_mem`). The `ensures` comes from the row's own
`Block`. -/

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
open FormalRV.QParamSpec.Basis (mix mix_add mix_smul)
open FormalRV.Audit.GidneyEkera2021.WordContract FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract
open Matrix

theorem upp_outcomes :
    newUPP.outcomes = .prCmp (.one .c (.var "i")) (.lit 1) .eq ((SExpr.lit 1).div (.lit 2)) :=
  rfl

/-- the bits the loop neither sets nor records -/
def UppKeep (W pb ps sl ss cb z z' : Nat) : Prop :=
  ∀ q, (∀ m, m < W → q ≠ posWireN pb ps sl ss m) → ¬ (cb ≤ q ∧ q < cb + W) →
    z.testBit q = z'.testBit q

theorem uppPreN_keep {W pb ps sl ss kL kH pl ph tv cb : Nat} {tb : Nat → Nat} {q : Nat}
    (hq : ∀ m, m < W → q ≠ posWireN pb ps sl ss m) (hc : ¬ (cb ≤ q ∧ q < cb + W)) (z : Nat) :
    (uppPreN W pb ps sl ss kL kH pl ph tv cb tb z).testBit q = z.testBit q := by
  rw [uppPreN, testBit_posSetN_off _ _ _ _ _ _ _ q hq, testBit_setRegN, ite_eq_right hc]

theorem uppOutN_keep {W pb ps sl ss cb : Nat} {q : Nat}
    (hq : ∀ m, m < W → q ≠ posWireN pb ps sl ss m) (hc : ¬ (cb ≤ q ∧ q < cb + W)) (z : Nat) :
    (uppOutN W pb ps sl ss cb z).testBit q = z.testBit q := by
  rw [uppOutN, testBit_setRegN, ite_eq_right (fun h ↦ hc ⟨h.1, by omega⟩), uppQN,
    testBit_posSetN_off _ _ _ _ _ _ _ q hq]

/-- the loop's pre and post word maps have the same fibres -/
theorem upp_fibres {dim W pb ps sl ss kL kH pl ph tv cb : Nat} {tb : Nat → Nat}
    (G : UPPGeom dim W pb ps sl ss kL kH pl ph cb) (z z' : Nat) :
    uppPreN W pb ps sl ss kL kH pl ph tv cb tb z = uppPreN W pb ps sl ss kL kH pl ph tv cb tb z' ↔
      uppOutN W pb ps sl ss cb z = uppOutN W pb ps sl ss cb z' := by
  have hpp : ∀ S, (S < 2 ^ kL → ∀ m, m < W → pl + S ≠ posWireN pb ps sl ss m) ∧
      (S < 2 ^ kH → ∀ m, m < W → ph + S ≠ posWireN pb ps sl ss m) :=
    fun S ↦ ⟨fun hS m hm he ↦ G.hlo m hm S hS he.symm, fun hS m hm he ↦ G.hhi m hm S hS he.symm⟩
  have hlc : pl + 2 ^ kL ≤ cb := by
    have := Nat.two_pow_pos kH; have := G.hhc; have := G.hlh; omega
  have hhc := G.hhc
  have pre_of : UppKeep W pb ps sl ss cb z z' →
      uppPreN W pb ps sl ss kL kH pl ph tv cb tb z =
        uppPreN W pb ps sl ss kL kH pl ph tv cb tb z' := by
    intro hk
    have hph : phaseBitsN W kL kH pl ph tv tb z = phaseBitsN W kL kH pl ph tv tb z' := by
      unfold phaseBitsN
      congr 1
      funext i
      rw [mpfCount_congr (fun S hS ↦ hk _ ((hpp S).1 hS) (by omega))
        (fun S hS ↦ hk _ ((hpp S).2 hS) (by omega))]
    apply Nat.eq_of_testBit_eq
    intro q
    by_cases hq : ∃ m, m < W ∧ q = posWireN pb ps sl ss m
    · obtain ⟨m, hm, rfl⟩ := hq
      rw [uppPreN, uppPreN, testBit_posSetN_at _ _ _ _ _ _ _ _ G.hinj hm,
        testBit_posSetN_at _ _ _ _ _ _ _ _ G.hinj hm, hph]
    · have hq' : ∀ m, m < W → q ≠ posWireN pb ps sl ss m := fun m hm he ↦ hq ⟨m, hm, he⟩
      by_cases hc : cb ≤ q ∧ q < cb + W
      · rw [uppPreN, uppPreN, testBit_posSetN_off _ _ _ _ _ _ _ q hq',
          testBit_posSetN_off _ _ _ _ _ _ _ q hq', testBit_setRegN, testBit_setRegN, ite_eq_left hc,
          ite_eq_left hc]
      · rw [uppPreN_keep hq' hc z, uppPreN_keep hq' hc z']
        exact hk q hq' hc
  have out_of : UppKeep W pb ps sl ss cb z z' →
      uppOutN W pb ps sl ss cb z = uppOutN W pb ps sl ss cb z' := by
    intro hk
    apply Nat.eq_of_testBit_eq
    intro q
    by_cases hc : cb ≤ q ∧ q < cb + W
    · rw [uppOutN, uppOutN, testBit_setRegN, testBit_setRegN, ite_eq_left ⟨hc.1, by omega⟩,
        ite_eq_left ⟨hc.1, by omega⟩]
    · by_cases hq : ∃ m, m < W ∧ q = posWireN pb ps sl ss m
      · obtain ⟨m, hm, rfl⟩ := hq
        rw [uppOutN, uppOutN, testBit_setRegN, testBit_setRegN,
          ite_eq_right (fun h ↦ hc ⟨h.1, by omega⟩), ite_eq_right (fun h ↦ hc ⟨h.1, by omega⟩),
          uppQN, uppQN, testBit_posSetN_at _ _ _ _ _ _ _ _ G.hinj hm,
          testBit_posSetN_at _ _ _ _ _ _ _ _ G.hinj hm]
      · have hq' : ∀ m, m < W → q ≠ posWireN pb ps sl ss m := fun m hm he ↦ hq ⟨m, hm, he⟩
        rw [uppOutN_keep hq' hc z, uppOutN_keep hq' hc z']
        exact hk q hq' hc
  constructor
  · intro h
    apply out_of
    intro q hq hc
    rw [← uppPreN_keep (kL := kL) (kH := kH) (pl := pl) (ph := ph) (tv := tv) (tb := tb) hq hc z,
      ← uppPreN_keep (kL := kL) (kH := kH) (pl := pl) (ph := ph) (tv := tv) (tb := tb) hq hc z', h]
  · intro h
    apply pre_of
    intro q hq hc
    rw [← uppOutN_keep hq hc z, ← uppOutN_keep hq hc z', h]

/-- **`ge2021UnlookPhaseup`'s authored row, fair-record `outcomes` included**, for the loop
followed by any command meeting `maskedPhaseParity`'s row. -/
theorem upp_semantic (F dim W pb ps sl ss kL kH pl ph tv cb : Nat) (tb : Nat → Nat)
    (c : Ctx) (hc : Binds c (uppBinds dim W pb ps sl ss kL kH pl ph tv cb))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (hrb : c.recBase = cb)
    (Cq : BaseCom dim)
    (hCq : UPPGeom dim W pb ps sl ss kL kH pl ph cb → ∀ r, r < 2 ^ W →
      PairAction Cq (fun z ↦ setRegN z cb W r)
        (fun z ↦ ((-1 : ℂ) ^ parN W kL kH pl ph tv tb r z) • word dim (setRegN z cb W r))) :
    underBinders newDefs (F + 2 * W + 5) newUPP.binders c (fun cc ↦
      SProp'.holds newDefs (F + 2 * W + 5) cc newUPP.requires →
        SemanticAt newUPP newDefs (F + 2 * W + 5) cc dim
          (Com.useq (relLoop0 (posOf pb ps sl ss) cb W) Cq)) := by
  rw [upp_binders]
  intro j hj g hreq
  have hW : toN (SExpr.evalF newDefs (F + 2 * W + 5) c (.var "W")) = W :=
    valN_toN (valN_var _ _ _ _ _ (hc.get "W" W))
  rw [hW] at hj
  set cc := ampCtx (c.withVar "i" ((j : Nat) : ℂ)) g with hccd
  replace hreq : SProp'.holds newDefs (F + 2 * W + 5) cc newUPP.requires := hreq
  show SemanticAt newUPP newDefs (F + 2 * W + 5) cc dim
    (Com.useq (relLoop0 (posOf pb ps sl ss) cb W) Cq)
  have hci := hc.bind "i" (by simp) ((j : Nat) : ℂ)
  have G := upp_geom (F + 2 * W + 4) cc (hci.amp g) hreq
  have hBA : BlockAt uppA newDefs (F + 2 * W + 5) cc dim
      (Com.useq (relLoop0 (posOf pb ps sl ss) cb W) Cq) := by
    have hB := upp_blockA F dim W pb ps sl ss kL kH pl ph tv cb tb _ hci harr Cq hCq
    unfold Block at hB
    rw [uppA_binders] at hB
    exact hB g hreq
  have hx := fun z ↦ hci.word (by simp) g z
  have hlt1 : ∀ z, z < 2 ^ dim → uppPreN W pb ps sl ss kL kH pl ph tv cb tb z < 2 ^ dim :=
    fun z hz ↦ posSetN_lt (setRegN_lt hz G.hcbd) G.hdim
  have hlt2 : ∀ z, z < 2 ^ dim → uppOutN W pb ps sl ss cb z < 2 ^ dim :=
    fun z hz ↦ setRegN_lt (posSetN_lt hz G.hdim) (by have := G.hcbd; omega)
  have hRlt : ∀ w ∈ uppRec W cb, w < dim := fun w hw ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hk
    have := G.hcbd
    omega
  have hRlen : (uppRec W cb).length = W := by simp [uppRec]
  refine ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, fun ρ hρ ↦ ?_⟩
  have hρ0 := fullKet_state newDefs (F + 2 * W + 5) dim (c.withVar "i" ((j : Nat) : ℂ)) g uppPreE
    (uppPreN W pb ps sl ss kL kH pl ph tv cb tb) (hci.get "dim" dim)
    (fun z ↦ uppPreE_value F _ (hx z) harr (wordVar _ g z) G.hsl) ρ hρ.2.1
  have hout : c_eval (Com.useq (relLoop0 (posOf pb ps sl ss) cb W) Cq) ρ =
      (1 / 2 : ℂ) ^ W • mix dim (uppRec W cb) (wordKet dim (uppOutN W pb ps sl ss cb) g *
        (wordKet dim (uppOutN W pb ps sl ss cb) g)ᴴ) := by
    rw [hρ0]
    exact c_eval_wordKet_of_pairs _ _ _ (fun A ↦ (1 / 2 : ℂ) ^ W • mix dim (uppRec W cb) A)
      (fun A B ↦ by rw [mix_add, smul_add])
      (fun k A ↦ by rw [mix_smul, smul_comm])
      (fun z z' hz hz' ↦ upp_pair G Cq (hCq G) z z' hz hz') g
  have htr : Matrix.trace (wordKet dim (uppOutN W pb ps sl ss cb) g *
      (wordKet dim (uppOutN W pb ps sl ss cb) g)ᴴ) = 1 := by
    rw [← trace_wordKet_congr dim _ _ g hlt1 hlt2 (fun z z' _ _ ↦ upp_fibres G z z'), ← hρ0]
    exact hρ.1.2
  refine ⟨⟨c_eval_psd_preserving _ _ hρ.1.1, ?_⟩, ⟨⟨hBA ρ hρ.2.1, ?_⟩, ?_⟩⟩
  · rw [hout, Matrix.trace_smul,
      FormalRV.QParamSpec.BasisRecordStateValidity.trace_mix dim _ hRlt, htr, hRlen,
      smul_eq_mul, mul_one, ← mul_pow]
    norm_num
  · rw [upp_ensures]
    simp only [cregHolds, List.not_mem_nil, false_implies, implies_true]
  · unfold specOutcomes
    rw [upp_outcomes]
    simp only [outcomesHolds]
    have hiv : cc.lookupVar "i" = ((j : Nat) : ℂ) := by
      simp [hccd, ampCtx, Ctx.withVar, Ctx.lookupVar]
    have hrb' : cc.recBase = cb := hrb
    have hwires : Band.wires newDefs (F + 2 * W + 5) cc (.one .c (.var "i")) = [cb + j] := by
      simp only [Band.wires, valN_toN (valN_var _ _ _ _ _ hiv), hrb', beq_self_eq_true, ite_true]
    have hsm : ∀ (k : ℂ) (A : DensityMat dim) (v : Nat),
        bandReadsProb dim [cb + j] v (k • A) = k * bandReadsProb dim [cb + j] v A :=
      fun k A v ↦ by simp only [bandReadsProb, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hnd : (uppRec W cb).Nodup :=
      List.Nodup.map (fun a b (h : cb + a = cb + b) ↦ Nat.add_left_cancel h) List.nodup_range
    have hmem : cb + j ∈ uppRec W cb := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    rw [hwires, hout, hsm, bandReadsProb_mix_mem dim (cb + j) _ (by have := G.hcbd; omega)
      (uppRec W cb) hnd hmem hRlt, htr, hRlen]
    have e : (1 / 2 : ℂ) ^ W * (2 ^ (W - 1) * 1) = 1 / 2 := by
      obtain ⟨k, hk⟩ : ∃ k, W = k + 1 := ⟨W - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, mul_one, pow_succ, mul_comm ((1 / 2 : ℂ) ^ k), mul_assoc,
        ← mul_pow]
      norm_num
    rw [e]
    simp [CmpOp.relR, SExpr.evalF]

/-- **`ge2021UnlookPhaseup`, the parsed call and its row**, from `maskedPhaseParity`'s parsed
call and row alone -/
theorem upp_parsedCall (F G dim W pb ps sl ss kL kH pl ph tv cb : Nat) (tb : Nat → Nat)
    (c : Ctx) (hc : Binds c (uppBinds dim W pb ps sl ss kL kH pl ph tv cb)) (aenv : ArrEnv)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (eenv venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 12) eenv
        (Circ.call "ge2021UnlookPhaseup"
          [GExpr.lit W, GExpr.lit pb, GExpr.lit ps, GExpr.lit sl, GExpr.lit ss, GExpr.lit kL,
            GExpr.lit kH, GExpr.lit pl, GExpr.lit ph, GExpr.lit tv, GExpr.lit cb]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newUPP newDefs (F + 2 * W + 5) c dim C
      ∧ (c.recBase = cb → underBinders newDefs (F + 2 * W + 5) newUPP.binders c (fun cc ↦
          SProp'.holds newDefs (F + 2 * W + 5) cc newUPP.requires →
            SemanticAt newUPP newDefs (F + 2 * W + 5) cc dim C)) := by
  obtain ⟨Cq, hlow, hrow⟩ := mpp_parsedCall F (G + 3) dim W kL kH pl ph tv cb tb
    (bindCtx c (mppBinds dim W kL kH pl ph tv cb)) (mppCtx_binds c dim W kL kH pl ph tv cb) aenv
    htb harr eenv venv
  have hCq := upp_callAction F dim W pb ps sl ss kL kH pl ph tv cb tb c harr Cq hrow
  refine ⟨Com.useq (relLoop0 (posOf pb ps sl ss) cb W) Cq,
    upp_lower dim G aenv eenv venv W pb ps sl ss kL kH pl ph tv cb Cq hlow, ?_,
    fun hrb ↦ upp_semantic F dim W pb ps sl ss kL kH pl ph tv cb tb c hc harr hrb Cq hCq⟩
  rw [block_idx upp_binders]
  intro j _
  exact upp_blockA F dim W pb ps sl ss kL kH pl ph tv cb tb _ (hc.bind "i" (by simp) _) harr
    Cq hCq


#verify_clean upp_fibres
#verify_clean upp_semantic
#verify_clean upp_parsedCall

end FormalRV.Audit.GidneyEkera2021.FullState
