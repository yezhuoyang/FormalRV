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
* `sameE_eval`, `sameR_cell`: operands and records equal up to normal form (`sameE`) denote the
  same wires and cells.
* `fuseGadget`: the gadget table fused alike.

The pass is proved sound at the layout semantics (`FuseL.fusePass_sound`, `FuseL.veval_fusePass`):
items the pass checks against the fused leaf's seventeen leaves (`itemsEquivB`) run as those
leaves; the pattern matcher (`matchFused`) only proposes, and the proof never inspects it.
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
      exact SameOk.of_eq (funext fun s ↦ (pureStep_follow s _).symm)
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
                exact pureStep_follow s _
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
              simp only [Nat.zero_add, spineTake, Option.some.injEq, Prod.mk.injEq] at h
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
  have h' : FormalRV.Core.Symbolic.norm a = FormalRV.Core.Symbolic.norm b := of_decide_eq_true h
  have := congrArg (fun q ↦ FormalRV.Core.Symbolic.Poly.eval ctx.scope ctx.aenv q) h'
  simp only [FormalRV.Core.Symbolic.norm_eval] at this
  exact this

theorem sameR_cell {r s : CSite} (h : sameR r s = true) (ctx : VContext) :
    r.reg = s.reg ∧ ctx.eval r.idx = ctx.eval s.idx := by
  simp only [sameR, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, sameE_eval h.2 ctx⟩

end pattern

/-! ## §4. Whole runs, the gadget table fused alike -/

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

end veval

end FormalRV.Compile.Passes.Fuse
