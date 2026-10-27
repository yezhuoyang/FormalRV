import FormalRV.Compile.Passes.Fuse.FusePass

/-!
# The passes `fuse-cx` and `fuse-cz` keep the VQEC meaning

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.11.  `fusePass` (`FusePass`) replaces ppmc's
seventeen-leaf pattern by one fused leaf, whose meaning is the seventeen leaves' (`vLeaf`,
`fusedLeaves`).  Taking the pattern off the statement spine reassociates sequences, which keeps
every successful run but may report a different error first; the pass is therefore sound on
successful runs (`SameOk`), as flattening is (`LayoutConv.items_sameOk`).

* `spineTake_sound`: the items a spine walk takes, run in order, then the rest, run as the
  node does.
* `itemsEquiv_sound`: items the pass checks against the fused leaf's seventeen leaves
  (`itemsEquivB`) run as those leaves: operands and records equal up to normal form (`sameE`)
  denote the same wires and cells.  The pattern matcher (`matchFused`) only proposes; the
  proof never inspects it.
* `fusePass_sound`: the pass, at every context; `veval_fusePass`: whole runs, the gadget table
  fused alike.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Fuse

open FormalRV.Compile.Passes.Select
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamPPM.Instrument
open FormalRV.QParamQEC.Syntax (LFactor)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.PPM.Prog (PKind)
open FormalRV.Compile.AddressedPauliMatrix (Density)

/-! ## §1. Same successful runs -/

section sameOk

variable {α : Type*}

/-- Two steps with the same successful runs. -/
def SameOk (f g : Step α) : Prop := ∀ s T, f s = .ok T ↔ g s = .ok T

theorem SameOk.refl (f : Step α) : SameOk f f := fun _ _ ↦ Iff.rfl

theorem SameOk.symm {f g : Step α} (h : SameOk f g) : SameOk g f := fun s T ↦ (h s T).symm

theorem SameOk.trans {f g k : Step α} (h₁ : SameOk f g) (h₂ : SameOk g k) : SameOk f k :=
  fun s T ↦ (h₁ s T).trans (h₂ s T)

theorem SameOk.of_eq {f g : Step α} (h : f = g) : SameOk f g := h ▸ SameOk.refl f

theorem collect_ok_cons (f : Step α) (s : State α) (ss : List (State α)) (T : List (State α)) :
    collect f (s :: ss) = .ok T ↔
      ∃ T₁ T₂, f s = .ok T₁ ∧ collect f ss = .ok T₂ ∧ T = T₁ ++ T₂ := by
  simp only [collect]
  constructor
  · intro h
    split at h
    · cases h
    · rename_i out hout
      split at h
      · cases h
      · rename_i rest hrest
        exact ⟨out, rest, hout, hrest, (Except.ok.inj h).symm⟩
  · rintro ⟨T₁, T₂, h₁, h₂, rfl⟩
    rw [h₁, h₂]

theorem collect_ok_append (f : Step α) :
    ∀ (xs ys : List (State α)) (T : List (State α)), collect f (xs ++ ys) = .ok T ↔
      ∃ T₁ T₂, collect f xs = .ok T₁ ∧ collect f ys = .ok T₂ ∧ T = T₁ ++ T₂
  | [], ys, T => by
      simp only [List.nil_append, collect]
      exact ⟨fun h ↦ ⟨[], T, rfl, h, rfl⟩, fun ⟨T₁, T₂, h₁, h₂, h⟩ ↦ by
        cases Except.ok.inj h₁; simpa [h] using h₂⟩
  | x :: xs, ys, T => by
      rw [List.cons_append, collect_ok_cons]
      constructor
      · rintro ⟨A, B, hA, hB, rfl⟩
        obtain ⟨B₁, B₂, hB₁, hB₂, rfl⟩ := (collect_ok_append f xs ys B).mp hB
        exact ⟨A ++ B₁, B₂, (collect_ok_cons f x xs _).mpr ⟨A, B₁, hA, hB₁, rfl⟩, hB₂,
          (List.append_assoc _ _ _).symm⟩
      · rintro ⟨T₁, T₂, h₁, h₂, rfl⟩
        obtain ⟨A, B₁, hA, hB₁, rfl⟩ := (collect_ok_cons f x xs _).mp h₁
        exact ⟨A, B₁ ++ T₂, hA, (collect_ok_append f xs ys _).mpr ⟨B₁, T₂, hB₁, h₂, rfl⟩,
          List.append_assoc _ _ _⟩

theorem collect_congr {f g : Step α} (h : SameOk f g) :
    ∀ (ss : List (State α)) (T : List (State α)), collect f ss = .ok T ↔ collect g ss = .ok T
  | [], _ => Iff.rfl
  | s :: ss, T => by
      rw [collect_ok_cons, collect_ok_cons]
      constructor
      · rintro ⟨A, B, hA, hB, rfl⟩
        exact ⟨A, B, (h s A).mp hA, (collect_congr h ss B).mp hB, rfl⟩
      · rintro ⟨A, B, hA, hB, rfl⟩
        exact ⟨A, B, (h s A).mpr hA, (collect_congr h ss B).mpr hB, rfl⟩

theorem follow_ok (r : Result α) (f : Step α) (T : List (State α)) :
    follow r f = .ok T ↔ ∃ L, r = .ok L ∧ collect f L = .ok T := by
  cases r with
  | error e => simp [follow]
  | ok L => simp [follow]

theorem SameOk.seq {f f' g g' : Step α} (hf : SameOk f f') (hg : SameOk g g') :
    SameOk (fun s ↦ follow (f s) g) (fun s ↦ follow (f' s) g') := by
  intro s T
  simp only [follow_ok]
  constructor
  · rintro ⟨L, hL, hT⟩; exact ⟨L, (hf s L).mp hL, (collect_congr hg L T).mp hT⟩
  · rintro ⟨L, hL, hT⟩; exact ⟨L, (hf s L).mpr hL, (collect_congr hg L T).mpr hT⟩

/-- Sequencing is associative on successful runs. -/
theorem follow_assoc (f g k : Step α) :
    SameOk (fun s ↦ follow (follow (f s) g) k)
      (fun s ↦ follow (f s) (fun u ↦ follow (g u) k)) := by
  intro s T
  simp only [follow_ok]
  have key : ∀ (L T : List (State α)),
      (∃ M, collect g L = .ok M ∧ collect k M = .ok T) ↔
        collect (fun u ↦ follow (g u) k) L = .ok T := by
    intro L
    induction L with
    | nil => intro T; simp [collect]
    | cons u L ih =>
        intro T
        rw [collect_ok_cons]
        constructor
        · rintro ⟨M, hM, hT⟩
          obtain ⟨A, B, hA, hB, rfl⟩ := (collect_ok_cons g u L M).mp hM
          obtain ⟨T₁, T₂, h₁, h₂, rfl⟩ := (collect_ok_append k A B T).mp hT
          exact ⟨T₁, T₂, (follow_ok _ _ _).mpr ⟨A, hA, h₁⟩, (ih T₂).mp ⟨B, hB, h₂⟩, rfl⟩
        · rintro ⟨T₁, T₂, h₁, h₂, rfl⟩
          obtain ⟨A, hA, hT₁⟩ := (follow_ok _ _ _).mp h₁
          obtain ⟨B, hB, hT₂⟩ := (ih T₂).mpr h₂
          exact ⟨A ++ B, (collect_ok_cons g u L _).mpr ⟨A, B, hA, hB, rfl⟩,
            (collect_ok_append k A B _).mpr ⟨T₁, T₂, hT₁, hT₂, rfl⟩⟩
  constructor
  · rintro ⟨L, ⟨L', hL', hL⟩, hT⟩
    exact ⟨L', hL', (key L' T).mp ⟨L, hL, hT⟩⟩
  · rintro ⟨L', hL', hT⟩
    obtain ⟨L, hL, hT'⟩ := (key L' T).mpr hT
    exact ⟨L, ⟨L', hL', hL⟩, hT'⟩

theorem follow_pure' (s : State α) (f : Step α) : follow (pureStep s) f = f s := by
  simp only [pureStep, follow, collect]
  cases f s <;> simp

theorem follow_pureStep' : ∀ r : Result α, follow r pureStep = r
  | .error _ => rfl
  | .ok ss => by
      show collect pureStep ss = .ok ss
      induction ss with
      | nil => rfl
      | cons s ss ih => simp only [collect, pureStep, ih, List.singleton_append]

theorem SameOk.indices {f g : Nat → Step α} (h : ∀ i, SameOk (f i) (g i)) :
    ∀ js : List Nat, SameOk (runIndices f js) (runIndices g js)
  | [] => SameOk.refl _
  | j :: js => SameOk.seq (h j) (SameOk.indices h js)

end sameOk

/-! ## §2. Taking the spine -/

section spine

variable {α : Type*} (leaf : VLeafAlgebra α) (call : VCallAlgebra α)

/-- Items run in order. -/
def runItems (ctx : VContext) : List VProg → Step α
  | [] => pureStep
  | x :: xs => fun s ↦ follow (vevalBody leaf call ctx x s) (runItems ctx xs)

theorem spineTake_sound (nop : Bool) :
    ∀ (fuel k : Nat) (p : VProg) (items : List VProg) (rest : VProg),
    spineTake nop fuel k p = some (items, rest) → ∀ ctx : VContext,
      SameOk (vevalBody leaf call ctx p)
        (fun s ↦ follow (runItems leaf call ctx items s) (vevalBody leaf call ctx rest))
  | _, 0, p, items, rest, h, ctx => by
      simp only [spineTake, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact SameOk.of_eq (funext fun s ↦ (follow_pure' s _).symm)
  | 0, _ + 1, _, _, _, h, _ => by simp [spineTake] at h
  | fuel + 1, k + 1, p, items, rest, h, ctx => by
      cases p with
      | skip => simp [spineTake] at h
      | seq x r =>
          cases x with
          | seq a b =>
              simp only [spineTake] at h
              have ih := spineTake_sound nop fuel (k + 1) (.seq a (.seq b r)) items rest h ctx
              refine SameOk.trans ?_ ih
              exact follow_assoc _ _ _
          | skip =>
              simp only [spineTake] at h
              split at h
              · have ih := spineTake_sound nop fuel (k + 1) r items rest h ctx
                refine SameOk.trans (SameOk.of_eq (funext fun s ↦ ?_)) ih
                exact follow_pure' s _
              · simp only [Option.map_eq_some_iff, Prod.exists] at h
                obtain ⟨items', rest', hr, he⟩ := h
                simp only [Prod.mk.injEq] at he
                obtain ⟨rfl, rfl⟩ := he
                have ih := spineTake_sound nop fuel k r items' rest' hr ctx
                exact (SameOk.seq (SameOk.refl _) ih).trans (follow_assoc _ _ _).symm
          | _ =>
              simp only [spineTake, Option.map_eq_some_iff, Prod.exists] at h
              obtain ⟨items', rest', hr, he⟩ := h
              simp only [Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              have ih := spineTake_sound nop fuel k r items' rest' hr ctx
              exact (SameOk.seq (SameOk.refl _) ih).trans (follow_assoc _ _ _).symm
      | _ =>
          cases k with
          | zero =>
              simp only [spineTake, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine SameOk.of_eq (funext fun s ↦ ?_)
              show _ = follow (follow (vevalBody leaf call ctx _ s) pureStep) pureStep
              rw [follow_pureStep', follow_pureStep']
          | succ k => simp [spineTake] at h

end spine

/-! ## §3. The checked items run as the fused leaf -/

section pattern

variable {dc lw k : Nat} (vcall : VCallAlgebra (Density lw))

theorem sameE_eval {a b : IdxExpr} (h : sameE a b = true) (ctx : VContext) :
    ctx.eval a = ctx.eval b := by
  have h' : FormalRV.Symbolic.norm a = FormalRV.Symbolic.norm b := of_decide_eq_true h
  have := congrArg (fun q ↦ FormalRV.Symbolic.Poly.eval ctx.scope ctx.aenv q) h'
  simp only [FormalRV.Symbolic.norm_eval] at this
  exact this

theorem sameR_cell {r s : CSite} (h : sameR r s = true) (ctx : VContext) :
    r.reg = s.reg ∧ ctx.eval r.idx = ctx.eval s.idx := by
  simp only [sameR, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, sameE_eval h.2 ctx⟩

theorem operandEquiv_word {o o' : Operand} (h : operandEquivB o o' = true) (ctx : VContext) :
    vWord dc lw k ctx o = vWord dc lw k ctx o' := by
  cases o with
  | data f =>
      cases o' with
      | data g =>
          simp only [operandEquivB, sameF, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨_, hk⟩, hp⟩, hl⟩ := h
          simp only [vWord, sameE_eval hp ctx, sameE_eval hl ctx, hk]
      | port _ _ => simp [operandEquivB] at h
  | port e kd =>
      cases o' with
      | data _ => simp [operandEquivB] at h
      | port e' kd' =>
          simp only [operandEquivB, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, he⟩ := h
          simp only [vWord, sameE_eval he ctx]

theorem opsEquiv_words (ctx : VContext) :
    ∀ {ops ops' : List Operand}, opsEquivB ops ops' = true →
      vWords dc lw k ctx ops = vWords dc lw k ctx ops'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [opsEquivB] at h
  | _ :: _, [], h => by simp [opsEquivB] at h
  | o :: os, o' :: os', h => by
      simp only [opsEquivB, Bool.and_eq_true] at h
      have ih := opsEquiv_words ctx h.2
      simp only [vWords] at ih ⊢
      rw [List.mapM_cons, List.mapM_cons, operandEquiv_word h.1 ctx, ih]

/-- **A checked leaf runs as the fused leaf's.** -/
theorem leafEquiv_sound {l l' : VLeaf} (h : leafEquivB l l' = true) (ctx : VContext) :
    vLeaf dc lw k ctx l = vBase dc lw k ctx l' := by
  funext s
  cases l <;> cases l' <;> simp only [leafEquivB, Bool.false_eq_true] at h
  case prepare.prepare sp a sp' a' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, ha⟩ := h
    simp only [vLeaf, vBase, sameE_eval ha ctx]
  case measure.measure ops r ops' r' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hr, hi⟩ := sameR_cell h.2 ctx
    simp only [vLeaf, vBase, opsEquiv_words ctx h.1, hr, hi]
  case condFrame.condFrame site ops site' ops' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hr, hi⟩ := sameR_cell h.1 ctx
    simp only [vLeaf, vBase, vFrame, opsEquiv_words ctx h.2, hr, hi]
  case frame.frame ops ops' =>
    simp only [vLeaf, vBase, vFrame, opsEquiv_words ctx h]

/-- **Checked items run as the fused leaf's seventeen leaves.** -/
theorem itemsEquiv_sound (ctx : VContext) :
    ∀ {items : List VProg} {ls : List VLeaf}, itemsEquivB items ls = true →
      runItems (vLeaf dc lw k) vcall ctx items = runBase dc lw k ctx ls
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [itemsEquivB] at h
  | .leaf _ :: _, [], h => by simp [itemsEquivB] at h
  | .leaf l :: items, l' :: ls, h => by
      simp only [itemsEquivB, Bool.and_eq_true] at h
      funext s
      simp only [runItems, vevalBody, runBase]
      rw [leafEquiv_sound h.1 ctx, itemsEquiv_sound ctx h.2]
  | .skip :: _, _, h | .seq _ _ :: _, _, h | .forRange _ _ _ _ :: _, _, h
  | .forDown _ _ _ :: _, _, h | .ite _ _ _ :: _, _, h | .guard _ _ :: _, _, h
  | .call _ _ _ :: _, _, h => by simp [itemsEquivB] at h

/-- A checked guard body runs as its leaves. -/
theorem bodyEquiv_sound (ctx : VContext) :
    ∀ {body : VProg} {ls : List VLeaf}, bodyEquivB body ls = true →
      vevalBody (vLeaf dc lw k) vcall ctx body = runBase dc lw k ctx ls
  | .skip, [], _ => rfl
  | .leaf l, [l'], h => by
      simp only [bodyEquivB] at h
      funext s
      simp only [vevalBody, runBase]
      rw [leafEquiv_sound h ctx]
      exact (follow_pureStep' _).symm
  | .seq (.leaf l) rest, l' :: ls, h => by
      simp only [bodyEquivB, Bool.and_eq_true] at h
      funext s
      simp only [vevalBody, runBase]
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
      runItems (vLeaf dc lw k) vcall ctx items = runGItems dc lw k ctx gs
  | [], [], _ => rfl
  | .leaf l :: items, .leaf l' :: gs, h => by
      simp only [itemsEquivG, Bool.and_eq_true] at h
      funext s
      simp only [runItems, vevalBody, runGItems]
      rw [leafEquiv_sound h.1 ctx, itemsEquivG_sound ctx h.2]
  | .guard site body :: items, .guard site' ls :: gs, h => by
      simp only [itemsEquivG, Bool.and_eq_true] at h
      obtain ⟨⟨hs, hb⟩, hi⟩ := h
      obtain ⟨hr, hidx⟩ := sameR_cell hs ctx
      funext s
      simp only [runItems, vevalBody, runGItems]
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

variable {dc lw k : Nat} (vcall : VCallAlgebra (Density lw)) (fz : FuseKind → Bool)

theorem fusableH_sound {nop : Bool} {p : VProg} {l : VLeaf} {rest : VProg}
    (h : fusableH nop p = some (l, rest))
    (ctx : VContext) :
    SameOk (vevalBody (vLeaf dc lw k) vcall ctx p)
      (fun s ↦ follow (vLeaf dc lw k ctx l s) (vevalBody (vLeaf dc lw k) vcall ctx rest)) := by
  unfold fusableH at h
  split at h
  · cases h
  · rename_i items rest' hsp
    have hsp' := spineTake_sound (vLeaf dc lw k) vcall _ _ _ _ _ _ hsp ctx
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
    SameOk (vevalBody (vLeaf dc lw k) vcall ctx p)
      (fun s ↦ follow (vLeaf dc lw k ctx l s) (vevalBody (vLeaf dc lw k) vcall ctx rest)) := by
  unfold fusableHad at h
  split at h
  · cases h
  · rename_i items rest' hsp
    have hsp' := spineTake_sound (vLeaf dc lw k) vcall _ _ _ _ _ _ hsp ctx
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
    SameOk (vevalBody (vLeaf dc lw k) vcall ctx p)
      (fun s ↦ follow (vLeaf dc lw k ctx l s) (vevalBody (vLeaf dc lw k) vcall ctx rest)) := by
  unfold fusablePair at h
  split at h
  · cases h
  · rename_i items rest' hsp
    have hsp' := spineTake_sound (vLeaf dc lw k) vcall _ _ _ _ _ _ hsp ctx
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
    SameOk (vevalBody (vLeaf dc lw k) vcall ctx p)
      (fun s ↦ follow (vLeaf dc lw k ctx l s) (vevalBody (vLeaf dc lw k) vcall ctx rest)) := by
  unfold fusableCZ at h
  split at h
  · cases h
  · rename_i items rest' hsp
    have hsp' := spineTake_sound (vLeaf dc lw k) vcall _ _ _ _ _ _ hsp ctx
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
    SameOk (vevalBody (vLeaf dc lw k) vcall ctx p)
      (fun s ↦ follow (vLeaf dc lw k ctx l s) (vevalBody (vLeaf dc lw k) vcall ctx rest)) := by
  unfold fusableCcz at h
  split at h
  · cases h
  · rename_i items rest' hsp
    have hsp' := spineTake_sound (vLeaf dc lw k) vcall _ _ _ _ _ _ hsp ctx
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
    SameOk (vevalBody (vLeaf dc lw k) vcall ctx p)
      (fun s ↦ follow (vLeaf dc lw k ctx l s) (vevalBody (vLeaf dc lw k) vcall ctx rest)) := by
  unfold toffAttempt at h
  split at h
  · cases h
  · rename_i items rest' hsp
    have hsp' := spineTake_sound (vLeaf dc lw k) vcall _ _ _ _ _ _ hsp ctx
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
    SameOk (vevalBody (vLeaf dc lw k) vcall ctx p)
      (fun s ↦ follow (vLeaf dc lw k ctx l s) (vevalBody (vLeaf dc lw k) vcall ctx rest)) := by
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
    SameOk (vevalBody (vLeaf dc lw k) vcall ctx p)
      (fun s ↦ follow (vLeaf dc lw k ctx l s) (vevalBody (vLeaf dc lw k) vcall ctx rest)) := by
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
    SameOk (vevalBody (vLeaf dc lw k) vcall ctx (applyF fz fuel p))
      (vevalBody (vLeaf dc lw k) vcall ctx p)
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
    SameOk (vevalBody (vLeaf dc lw k) vcall ctx (fusePass fz p))
      (vevalBody (vLeaf dc lw k) vcall ctx p) := by
  unfold fusePass
  split
  · exact applyF_sound vcall fz _ p ctx
  · exact SameOk.refl _

end pass

/-! ## §5. Whole runs, the gadget table fused alike -/

section veval

variable {dc lw k : Nat} (fz : FuseKind → Bool)

/-- A gadget, its body fused. -/
def fuseGadget (g : VGadget) : VGadget := { g with body := fusePass fz g.body }

theorem vevalBody_congr_call {α : Type*} (leaf : VLeafAlgebra α) {call₁ call₂ : VCallAlgebra α}
    (hcall : ∀ ctx g args base, SameOk (call₁ ctx g args base) (call₂ ctx g args base)) :
    ∀ (p : VProg) (ctx : VContext),
      SameOk (vevalBody leaf call₁ ctx p) (vevalBody leaf call₂ ctx p)
  | .skip, _ => SameOk.refl _
  | .leaf _, _ => SameOk.refl _
  | .seq a b, ctx =>
      SameOk.seq (vevalBody_congr_call leaf hcall a ctx) (vevalBody_congr_call leaf hcall b ctx)
  | .forRange _ _ _ b, _ => SameOk.indices (fun _ ↦ vevalBody_congr_call leaf hcall b _) _
  | .forDown _ _ b, _ => SameOk.indices (fun _ ↦ vevalBody_congr_call leaf hcall b _) _
  | .ite g a b, ctx => by
      intro s T
      show (if g.eval ctx.scope ctx.aenv then _ else _) = _ ↔
        (if g.eval ctx.scope ctx.aenv then _ else _) = _
      split
      · exact vevalBody_congr_call leaf hcall a ctx s T
      · exact vevalBody_congr_call leaf hcall b ctx s T
  | .guard site b, ctx => by
      intro s T
      show (if s.records site.reg (ctx.eval site.idx) then _ else _) = _ ↔
        (if s.records site.reg (ctx.eval site.idx) then _ else _) = _
      split
      · exact vevalBody_congr_call leaf hcall b ctx s T
      · exact Iff.rfl
  | .call g args base, ctx => hcall ctx g args base

/-- **Whole runs**: the fused program, with the fused gadget table, has the source run's
successful runs at every call budget. -/
theorem veval_fusePass (gs : List VGadget) :
    ∀ (fuel : Nat) (ctx : VContext) (p : VProg),
      SameOk (veval (vLeaf dc lw k) (gs.map (fuseGadget fz)) fuel ctx (fusePass fz p))
        (veval (vLeaf dc lw k) gs fuel ctx p)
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
          · simp only [hc, if_true]
            exact veval_fusePass gs fuel _ g.body s T
          · simp only [hc, if_false]

end veval

end FormalRV.Compile.Passes.Fuse
