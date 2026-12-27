import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRunAllocation
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRotationSupport

/-!
# Certificate of a merged primitive run

This module certifies the actual merged run from finite parameter and address obligations, collected in
`Ready`. All single-rotation quantum facts are supplied internally by `PrimitiveRotation.certificate`.
The main results are `certificate` and `compiled`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveRunCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ExactRunComposition
open FormalRV.QParamSpecPPM.PrimitiveRotation
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation

structure Ready (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (base : GExpr) (rs : List RotSym) (data : List Nat) : Prop where
  primitive : ∀ r ∈ rs, closedE r.exp = true ∧ depth r ≤ 3
  valid : ∀ r ∈ rs, DataValid cfg env aenv dim r
  dataWithin : ∀ r ∈ rs, ∀ w ∈ dataWires cfg env aenv r, w ∈ data
  resources : ∀ i ∈ items cfg base 0 st rs,
    ResourcesReady cfg i.before env aenv i.site dim i.rotation
  touchedOutside : ∀ i ∈ items cfg base 0 st rs,
    ∀ w ∈ touched cfg i.before env aenv i.site i.rotation, w ∉ data
  cleanOutside : ∀ i ∈ items cfg base 0 st rs,
    ∀ w ∈ PrimitiveRotation.clean cfg i.before env aenv i.rotation, w ∉ data
  cleanBounded : ∀ i ∈ items cfg base 0 st rs,
    ∀ w ∈ PrimitiveRotation.clean cfg i.before env aenv i.rotation, w < dim
  separated : (items cfg base 0 st rs).Pairwise (fun a b ↦
    ∀ w ∈ PrimitiveRotation.clean cfg b.before env aenv b.rotation,
      w ∉ touched cfg a.before env aenv a.site a.rotation)

theorem rotation_mem (cfg : Placement) (st : Cursor) (base : GExpr) (rs : List RotSym)
    (i : Item) (hi : i ∈ items cfg base 0 st rs) : i.rotation ∈ rs := by
  rw [← rotations_items cfg base 0 st rs]
  exact List.mem_map.mpr ⟨i, hi, rfl⟩

theorem pairwise_map_of_mem {α β : Type*} (f : α → β) (R : α → α → Prop)
    (S : β → β → Prop) (xs : List α)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, R a b → S (f a) (f b)) (hp : xs.Pairwise R) :
    (xs.map f).Pairwise S := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.pairwise_cons] at hp ⊢
    constructor
    · intro b hbmap
      obtain ⟨b, hbin, rfl⟩ := List.mem_map.mp hbmap
      exact h a (by simp) b (List.mem_cons_of_mem _ hbin) (hp.1 b hbin)
    · exact ih (fun a ha b hb ↦ h a (by simp [ha]) b (by simp [hb])) hp.2

theorem certificate (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (base : GExpr) (rs : List RotSym) (data : List Nat)
    (h : Ready cfg st env aenv dim base rs data) :
    FlushCertificate.Certificate dim env aenv (cfg.dataOff.eval env aenv) rs
      (cleanPool (stages cfg env aenv dim (items cfg base 0 st rs)))
      (commandFrom (stages cfg env aenv dim (items cfg base 0 st rs)) Com.cskip)
      (junkFrom (stages cfg env aenv dim (items cfg base 0 st rs)) id) 0 := by
  let Good := fun r ↦ DataValid cfg env aenv dim r ∧
    ∀ w ∈ dataWires cfg env aenv r, w ∈ data
  have hrot : (stages cfg env aenv dim (items cfg base 0 st rs)).map Step.rotation = rs := by
    simpa only [stages, List.map_map, PrimitiveRotation.step, Function.comp_def] using!
      rotations_items cfg base 0 st rs
  suffices hcert : FlushCertificate.Certificate dim env aenv (cfg.dataOff.eval env aenv)
      ((stages cfg env aenv dim (items cfg base 0 st rs)).map Step.rotation)
      (cleanPool (stages cfg env aenv dim (items cfg base 0 st rs)))
      (commandFrom (stages cfg env aenv dim (items cfg base 0 st rs)) Com.cskip)
      (junkFrom (stages cfg env aenv dim (items cfg base 0 st rs)) id) 0 by
    simpa only [hrot] using! hcert
  apply ExactRunComposition.compose dim env aenv _ Good
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    have hir := rotation_mem cfg st base rs i hi
    exact PrimitiveRotation.certificate cfg i.before env aenv i.site dim i.rotation
      (h.primitive i.rotation hir).1 (h.primitive i.rotation hir).2
      (h.valid i.rotation hir) (h.resources i hi)
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    have hir := rotation_mem cfg st base rs i hi
    exact ⟨h.valid i.rotation hir, h.dataWithin i.rotation hir⟩
  · intro s hs r hr ρ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    apply PrimitiveRotation.ideal_commutes cfg i.before env aenv i.site dim i.rotation r
      (h.primitive i.rotation (rotation_mem cfg st base rs i hi)).2 hr.1 _ ρ
    intro w hw hdw
    exact h.touchedOutside i hi w hw (hr.2 w hdw)
  · apply pairwise_map_of_mem _ _ _ _ _ h.separated
    intro a ha b hb hab ρ hρ hB
    have har := rotation_mem cfg st base rs a ha
    apply PrimitiveRotation.preserves_clean cfg a.before env aenv a.site dim a.rotation
      (h.primitive a.rotation har).1 (h.primitive a.rotation har).2
      (h.valid a.rotation har) (h.resources a ha) _ (h.cleanBounded b hb) hab _ ρ hρ hB
    intro w hw hdw
    exact h.cleanOutside b hb w hw (h.dataWithin a.rotation har w hdw)

/-- Actual allocation and the inductively constructed zero-error certificate share exactly
the same represented command. All caller premises in Ready are finite resource obligations. -/
theorem compiled (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (base : GExpr) (rs : List RotSym) (data : List Nat)
    (h : Ready cfg st env aenv dim base rs data) :
    AllocatedAs cfg st (PrimitiveRunAllocation.after cfg st rs) aenv dim env
      (rotsToPPMFrom base rs).1
      (commandFrom (stages cfg env aenv dim (items cfg base 0 st rs)) Com.cskip) ∧
    FlushCertificate.Certificate dim env aenv (cfg.dataOff.eval env aenv) rs
      (cleanPool (stages cfg env aenv dim (items cfg base 0 st rs)))
      (commandFrom (stages cfg env aenv dim (items cfg base 0 st rs)) Com.cskip)
      (junkFrom (stages cfg env aenv dim (items cfg base 0 st rs)) id) 0 :=
  ⟨PrimitiveRunAllocation.allocated cfg st env aenv dim base rs h.primitive,
    certificate cfg st env aenv dim base rs data h⟩

#verify_clean FormalRV.QParamSpecPPM.PrimitiveRunCertificate.certificate
#verify_clean FormalRV.QParamSpecPPM.PrimitiveRunCertificate.compiled

end FormalRV.QParamSpecPPM.PrimitiveRunCertificate

