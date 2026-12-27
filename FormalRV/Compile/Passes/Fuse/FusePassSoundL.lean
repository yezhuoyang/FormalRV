import FormalRV.Compile.Passes.Fuse.FusePassSound
import FormalRV.Compile.Passes.Select.SelectLayout

/-!
# The fusion passes keep the layout meaning

The layout form of `FormalRV/Compile/Passes/Fuse/FusePassSound.lean` (`vLeafL N dc lw` in place of
`vLeaf dc lw k`):
`fusePass_sound` and `veval_fusePass` at the layout semantics.  The spine walk, `SameOk` and the
gadget table are those of `FusePassSound.lean`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.FuseL

open FormalRV.Compile.Passes.Fuse
open FormalRV.Compile.Passes.Select
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamPPM.Instrument
open FormalRV.QParamQEC.Syntax (LFactor)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.PPM.Prog (PKind)
open FormalRV.Compile.AddressedPauliMatrix (Density)

section pattern

variable {N : PLayout} {dc lw : Nat} (vcall : VCallAlgebra (Density lw))

theorem operandEquiv_word {o o' : Operand} (h : operandEquivB o o' = true) (ctx : VContext) :
    vWordL N dc lw ctx o = vWordL N dc lw ctx o' := by
  cases o with
  | data f =>
      cases o' with
      | data g =>
          simp only [operandEquivB, sameF, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨hfam, hk⟩, hp⟩, hl⟩ := h
          simp only [vWordL, sameE_eval hp ctx, sameE_eval hl ctx, hk, hfam]
      | port _ _ => simp [operandEquivB] at h
  | port e kd =>
      cases o' with
      | data _ => simp [operandEquivB] at h
      | port e' kd' =>
          simp only [operandEquivB, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, he⟩ := h
          simp only [vWordL, sameE_eval he ctx]

theorem opsEquiv_words (ctx : VContext) :
    ∀ {ops ops' : List Operand}, opsEquivB ops ops' = true →
      vWordsL N dc lw ctx ops = vWordsL N dc lw ctx ops'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [opsEquivB] at h
  | _ :: _, [], h => by simp [opsEquivB] at h
  | o :: os, o' :: os', h => by
      simp only [opsEquivB, Bool.and_eq_true] at h
      have ih := opsEquiv_words ctx h.2
      simp only [vWordsL] at ih ⊢
      rw [List.mapM_cons, List.mapM_cons, operandEquiv_word h.1 ctx, ih]

/-- **A checked leaf runs as the fused leaf's.** -/
theorem leafEquiv_sound {l l' : VLeaf} (h : leafEquivB l l' = true) (ctx : VContext) :
    vLeafL N dc lw ctx l = vBaseL N dc lw ctx l' := by
  funext s
  cases l <;> cases l' <;> simp only [leafEquivB, Bool.false_eq_true] at h
  case prepare.prepare sp a sp' a' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, ha⟩ := h
    simp only [vLeafL, vBaseL, sameE_eval ha ctx]
  case measure.measure ops r ops' r' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hr, hi⟩ := sameR_cell h.2 ctx
    simp only [vLeafL, vBaseL, opsEquiv_words ctx h.1, hr, hi]
  case condFrame.condFrame site ops site' ops' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hr, hi⟩ := sameR_cell h.1 ctx
    simp only [vLeafL, vBaseL, vFrameL, opsEquiv_words ctx h.2, hr, hi]
  case frame.frame ops ops' =>
    simp only [vLeafL, vBaseL, vFrameL, opsEquiv_words ctx h]

/-- **Checked items run as the fused leaf's seventeen leaves.** -/
theorem itemsEquiv_sound (ctx : VContext) :
    ∀ {items : List VProg} {ls : List VLeaf}, itemsEquivB items ls = true →
      runItems (vLeafL N dc lw) vcall ctx items = runBaseL N dc lw ctx ls
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [itemsEquivB] at h
  | .leaf _ :: _, [], h => by simp [itemsEquivB] at h
  | .leaf l :: items, l' :: ls, h => by
      simp only [itemsEquivB, Bool.and_eq_true] at h
      funext s
      simp only [runItems, vevalBody, runBaseL]
      rw [leafEquiv_sound h.1 ctx, itemsEquiv_sound ctx h.2]
  | .skip :: _, _, h | .seq _ _ :: _, _, h | .forRange _ _ _ _ :: _, _, h
  | .forDown _ _ _ :: _, _, h | .ite _ _ _ :: _, _, h | .guard _ _ :: _, _, h
  | .call _ _ _ :: _, _, h => by simp [itemsEquivB] at h

/-- A checked guard body runs as its leaves. -/
theorem bodyEquiv_sound (ctx : VContext) :
    ∀ {body : VProg} {ls : List VLeaf}, bodyEquivB body ls = true →
      vevalBody (vLeafL N dc lw) vcall ctx body = runBaseL N dc lw ctx ls
  | .skip, [], _ => rfl
  | .leaf l, [l'], h => by
      simp only [bodyEquivB] at h
      funext s
      simp only [vevalBody, runBaseL]
      rw [leafEquiv_sound h ctx]
      exact (follow_pureStep' _).symm
  | .seq (.leaf l) rest, l' :: ls, h => by
      simp only [bodyEquivB, Bool.and_eq_true] at h
      funext s
      simp only [vevalBody, runBaseL]
      rw [leafEquiv_sound h.1 ctx, bodyEquiv_sound ctx h.2]
  | .skip, _ :: _, h | .leaf _, [], h | .leaf _, _ :: _ :: _, h | .seq _ _, [], h
  | .forRange _ _ _ _, _, h | .forDown _ _ _, _, h | .ite _ _ _, _, h | .guard _ _, _, h
  | .call _ _ _, _, h => by simp [bodyEquivB] at h
  | .seq (.skip) _, _ :: _, h | .seq (.seq _ _) _, _ :: _, h
  | .seq (.forRange _ _ _ _) _, _ :: _, h | .seq (.forDown _ _ _) _, _ :: _, h
  | .seq (.ite _ _ _) _, _ :: _, h | .seq (.guard _ _) _, _ :: _, h
  | .seq (.call _ _ _) _, _ :: _, h => by simp [bodyEquivB] at h

/-- **Checked items with guards run as the fused leaf's items.** -/
theorem itemsEquivG_sound (ctx : VContext) :
    ∀ {items : List VProg} {gs : List GItem}, itemsEquivG items gs = true →
      runItems (vLeafL N dc lw) vcall ctx items = runGItemsL N dc lw ctx gs
  | [], [], _ => rfl
  | .leaf l :: items, .leaf l' :: gs, h => by
      simp only [itemsEquivG, Bool.and_eq_true] at h
      funext s
      simp only [runItems, vevalBody, runGItemsL]
      rw [leafEquiv_sound h.1 ctx, itemsEquivG_sound ctx h.2]
  | .guard site body :: items, .guard site' ls :: gs, h => by
      simp only [itemsEquivG, Bool.and_eq_true] at h
      obtain ⟨⟨hs, hb⟩, hi⟩ := h
      obtain ⟨hr, hidx⟩ := sameR_cell hs ctx
      funext s
      simp only [runItems, vevalBody, runGItemsL]
      rw [bodyEquiv_sound vcall ctx hb, itemsEquivG_sound ctx hi, hr, hidx]
  | [], _ :: _, h | _ :: _, [], h => by simp [itemsEquivG] at h
  | .leaf _ :: _, .guard _ _ :: _, h | .guard _ _ :: _, .leaf _ :: _, h => by
      simp [itemsEquivG] at h
  | .skip :: _, _ :: _, h | .seq _ _ :: _, _ :: _, h | .forRange _ _ _ _ :: _, _ :: _, h
  | .forDown _ _ _ :: _, _ :: _, h | .ite _ _ _ :: _, _ :: _, h
  | .call _ _ _ :: _, _ :: _, h => by simp [itemsEquivG] at h

end pattern

/-! ## §4. The pass -/

section pass

variable {N : PLayout} {dc lw : Nat} (vcall : VCallAlgebra (Density lw)) (fz : FuseKind → Bool)

theorem fusableH_sound {nop : Bool} {p : VProg} {l : VLeaf} {rest : VProg}
    (h : fusableH nop p = some (l, rest))
    (ctx : VContext) :
    SameOk (vevalBody (vLeafL N dc lw) vcall ctx p)
      (fun s ↦ follow (vLeafL N dc lw ctx l s) (vevalBody (vLeafL N dc lw) vcall ctx rest)) := by
  unfold fusableH at h
  split at h
  · cases h
  · rename_i items rest' hsp
    have hsp' := spineTake_sound (vLeafL N dc lw) vcall _ _ _ _ _ _ hsp ctx
    split at h
    · rename_i c t h₁ q h₂ _
      split_ifs at h with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine hsp'.trans (SameOk.of_eq (funext fun s ↦ ?_))
      rw [itemsEquiv_sound vcall ctx hc]
      rfl
    · cases h

theorem fusableHad_sound {nop : Bool} {p : VProg} {l : VLeaf} {rest : VProg}
    (h : fusableHad nop p = some (l, rest)) (ctx : VContext) :
    SameOk (vevalBody (vLeafL N dc lw) vcall ctx p)
      (fun s ↦ follow (vLeafL N dc lw ctx l s) (vevalBody (vLeafL N dc lw) vcall ctx rest)) := by
  unfold fusableHad at h
  split at h
  · cases h
  · rename_i items rest' hsp
    have hsp' := spineTake_sound (vLeafL N dc lw) vcall _ _ _ _ _ _ hsp ctx
    split at h
    · rename_i q xFirst h' _
      split_ifs at h with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine hsp'.trans (SameOk.of_eq (funext fun s ↦ ?_))
      rw [itemsEquiv_sound vcall ctx hc]
      rfl
    · cases h

theorem fusablePair_sound {p : VProg} {l : VLeaf} {rest : VProg}
    (h : fusablePair p = some (l, rest)) (ctx : VContext) :
    SameOk (vevalBody (vLeafL N dc lw) vcall ctx p)
      (fun s ↦ follow (vLeafL N dc lw ctx l s) (vevalBody (vLeafL N dc lw) vcall ctx rest)) := by
  unfold fusablePair at h
  split at h
  · cases h
  · rename_i items rest' hsp
    have hsp' := spineTake_sound (vLeafL N dc lw) vcall _ _ _ _ _ _ hsp ctx
    split at h
    · rename_i c t u q a₃ r₆ r₇ _
      split_ifs at h with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine hsp'.trans (SameOk.of_eq (funext fun s ↦ ?_))
      rw [itemsEquiv_sound vcall ctx hc]
      rfl
    · cases h

theorem fusableCZ_sound {p : VProg} {l : VLeaf} {rest : VProg} (h : fusableCZ fz p = some (l, rest))
    (ctx : VContext) :
    SameOk (vevalBody (vLeafL N dc lw) vcall ctx p)
      (fun s ↦ follow (vLeafL N dc lw ctx l s) (vevalBody (vLeafL N dc lw) vcall ctx rest)) := by
  unfold fusableCZ at h
  split at h
  · cases h
  · rename_i items rest' hsp
    have hsp' := spineTake_sound (vLeafL N dc lw) vcall _ _ _ _ _ _ hsp ctx
    split at h
    · rename_i g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ _
      split_ifs at h with hc
      simp only [Bool.and_eq_true] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine hsp'.trans (SameOk.of_eq (funext fun s ↦ ?_))
      rw [itemsEquiv_sound vcall ctx hc.2]
      rfl
    · cases h

theorem fusableCcz_sound {nop : Bool} {p : VProg} {l : VLeaf} {rest : VProg}
    (h : fusableCcz nop p = some (l, rest)) (ctx : VContext) :
    SameOk (vevalBody (vLeafL N dc lw) vcall ctx p)
      (fun s ↦ follow (vLeafL N dc lw ctx l s) (vevalBody (vLeafL N dc lw) vcall ctx rest)) := by
  unfold fusableCcz at h
  split at h
  · cases h
  · rename_i items rest' hsp
    have hsp' := spineTake_sound (vLeafL N dc lw) vcall _ _ _ _ _ _ hsp ctx
    split at h
    · rename_i a b c us ns _
      split_ifs at h with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      refine hsp'.trans (SameOk.of_eq (funext fun s ↦ ?_))
      rw [itemsEquivG_sound vcall ctx hc.2]
      rfl
    · cases h

theorem toffAttempt_sound {nop : Bool} {p : VProg} {n : Nat} {t : LFactor} {preP postP : Bool}
    {l : VLeaf} {rest : VProg} (h : toffAttempt nop p n t preP postP = some (l, rest))
    (ctx : VContext) :
    SameOk (vevalBody (vLeafL N dc lw) vcall ctx p)
      (fun s ↦ follow (vLeafL N dc lw ctx l s) (vevalBody (vLeafL N dc lw) vcall ctx rest)) := by
  unfold toffAttempt at h
  split at h
  · cases h
  · rename_i items rest' hsp
    have hsp' := spineTake_sound (vLeafL N dc lw) vcall _ _ _ _ _ _ hsp ctx
    split at h
    · rename_i a b t' pre x₁ us ns x₂ post _
      split_ifs at h with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      refine hsp'.trans (SameOk.of_eq (funext fun s ↦ ?_))
      rw [itemsEquivG_sound vcall ctx hc.2]
      rfl
    · cases h

theorem fusableToffoli_sound {nop : Bool} {p : VProg} {l : VLeaf} {rest : VProg}
    (h : fusableToffoli nop p = some (l, rest)) (ctx : VContext) :
    SameOk (vevalBody (vLeafL N dc lw) vcall ctx p)
      (fun s ↦ follow (vLeafL N dc lw ctx l s) (vevalBody (vLeafL N dc lw) vcall ctx rest)) := by
  unfold fusableToffoli at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · rename_i r hr
        cases h
        exact toffAttempt_sound vcall hr ctx
      · exact toffAttempt_sound vcall h ctx
    · cases h
  · cases h

theorem fusable_sound {p : VProg} {l : VLeaf} {rest : VProg} (h : fusable fz p = some (l, rest))
    (ctx : VContext) :
    SameOk (vevalBody (vLeafL N dc lw) vcall ctx p)
      (fun s ↦ follow (vLeafL N dc lw ctx l s) (vevalBody (vLeafL N dc lw) vcall ctx rest)) := by
  unfold fusable at h
  split at h
  · rename_i r hr
    cases h
    split_ifs at hr
    exact fusableToffoli_sound vcall hr ctx
  · split at h
    · rename_i r hr
      cases h
      split_ifs at hr
      exact fusableCcz_sound vcall hr ctx
    · split at h
      · rename_i r hr
        cases h
        split_ifs at hr
        exact fusableH_sound vcall hr ctx
      · split at h
        · rename_i r hr
          cases h
          split_ifs at hr
          exact fusablePair_sound vcall hr ctx
        · split at h
          · rename_i r hr
            cases h
            exact fusableCZ_sound vcall fz hr ctx
          · split_ifs at h
            exact fusableHad_sound vcall h ctx

/-- **The pass keeps the successful runs**, at every context and fuel. -/
theorem applyF_sound : ∀ (fuel : Nat) (p : VProg) (ctx : VContext),
    SameOk (vevalBody (vLeafL N dc lw) vcall ctx (applyF fz fuel p))
      (vevalBody (vLeafL N dc lw) vcall ctx p)
  | 0, _, _ => SameOk.refl _
  | fuel + 1, p, ctx => by
      unfold applyF
      split
      · rename_i l rest h
        exact (SameOk.seq (SameOk.refl _) (applyF_sound fuel rest ctx)).trans
          (fusable_sound vcall fz h ctx).symm
      · rename_i hn
        cases p with
        | seq a b =>
            exact SameOk.seq (applyF_sound fuel a ctx) (applyF_sound fuel b ctx)
        | forRange v lo hi b =>
            exact SameOk.indices (fun i ↦ applyF_sound fuel b _) _
        | forDown v hi b =>
            exact SameOk.indices (fun i ↦ applyF_sound fuel b _) _
        | ite g a b =>
            intro s T
            show (if g.eval ctx.scope ctx.aenv then _ else _) = _ ↔
              (if g.eval ctx.scope ctx.aenv then _ else _) = _
            split
            · exact applyF_sound fuel a ctx s T
            · exact applyF_sound fuel b ctx s T
        | guard site b =>
            intro s T
            show (if s.records site.reg (ctx.eval site.idx) then _ else _) = _ ↔
              (if s.records site.reg (ctx.eval site.idx) then _ else _) = _
            split
            · exact applyF_sound fuel b ctx s T
            · exact Iff.rfl
        | skip => exact SameOk.refl _
        | leaf _ => exact SameOk.refl _
        | call _ _ _ => exact SameOk.refl _

/-- **`fuse-cx`, `fuse-cz` and `fuse-hcxh` are sound**: the fused program has the source
program's successful runs, at every context. -/
theorem fusePass_sound (p : VProg) (ctx : VContext) :
    SameOk (vevalBody (vLeafL N dc lw) vcall ctx (fusePass fz p))
      (vevalBody (vLeafL N dc lw) vcall ctx p) := by
  unfold fusePass
  split
  · exact applyF_sound vcall fz _ p ctx
  · exact SameOk.refl _

end pass

section veval

variable {N : PLayout} {dc lw : Nat} (fz : FuseKind → Bool)

/-- **Whole runs**: the fused program, with the fused gadget table, has the source run's
successful runs at every call budget. -/
theorem veval_fusePass (gs : List VGadget) :
    ∀ (fuel : Nat) (ctx : VContext) (p : VProg),
      SameOk (veval (vLeafL N dc lw) (gs.map (fuseGadget fz)) fuel ctx (fusePass fz p))
        (veval (vLeafL N dc lw) gs fuel ctx p)
  | 0, ctx, p => by
      simp only [veval]
      exact fusePass_sound _ fz p ctx
  | fuel + 1, ctx, p => by
      simp only [veval]
      refine (fusePass_sound _ fz p ctx).trans
        (vevalBody_congr_call _ (fun caller name args base ↦ ?_) p ctx)
      intro s T
      rw [List.find?_map]
      have hname : ((fun g : VGadget ↦ g.name == name) ∘ fuseGadget fz) =
          fun g ↦ g.name == name := rfl
      rw [hname]
      cases gs.find? (fun g ↦ g.name == name) with
      | none => exact Iff.rfl
      | some g =>
          simp only [Option.map_some, fuseGadget]
          by_cases hc : g.params.length = args.length
          · simp only [hc, ite_true]
            exact veval_fusePass gs fuel _ g.body s T
          · simp only [hc, ite_false]

end veval

end FormalRV.Compile.Passes.FuseL

#verify_clean FormalRV.Compile.Passes.FuseL.fusePass_sound
#verify_clean FormalRV.Compile.Passes.FuseL.veval_fusePass
