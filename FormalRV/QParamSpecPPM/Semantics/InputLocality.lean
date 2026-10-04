import FormalRV.QParamSpecPPM.Semantics.ApproximateSpec
import FormalRV.QParamSpecPPM.Semantics.CleanLowering

/-!
The parsed precondition itself supplies fresh VM inputs. Every unnamed in-range wire of
`Assertion.toVec` is zero. This is proved for every writer and ket constructor, including
parameter-bound sums and indexed tensors using their actual binder contexts. A client now
checks only that its private resources are disjoint from the precondition's interpreted wires.
No normalization, disjoint-writer, or per-program state-vector calculation is required.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.InputLocality

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamPPM.MeasureResetCore
open Matrix

theorem setAt_outside (f : BasisFn) (q w : Nat) (b : Bool) (h : w ≠ q) :
    setAt f q b w = f w := by simp [setAt, h]

theorem write_fold_outside {α : Type} (xs : List α) (wire : α → Nat) (bit : α → Bool)
    (w : Nat) (hw : ∀ x ∈ xs, w ≠ wire x) (f : BasisFn) :
    (xs.foldl (fun g x ↦ setAt g (wire x) (bit x)) f) w = f w := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih (fun y hy ↦ hw y (List.mem_cons_of_mem x hy)),
      setAt_outside f _ w _ (hw x List.mem_cons_self)]

theorem writeBits_outside (ws : List Nat) (v w : Nat) (hw : w ∉ ws) (f : BasisFn) :
    writeBits ws v f w = f w := by
  apply write_fold_outside
  intro x hx he
  apply hw
  have hm : x.1 ∈ ws.zipIdx.map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
  simpa [he] using hm

private theorem branches_fold_outside (ws : List Nat) (sign : Bool) (w : Nat)
    (hw : w ∉ ws) (acc : List (ℂ × (BasisFn → BasisFn)))
    (hacc : ∀ p ∈ acc, ∀ f : BasisFn, p.2 f w = f w) :
    ∀ p ∈ ws.foldl (fun acc q ↦ acc.flatMap (fun p ↦
      [(p.1 * (1 / (Real.sqrt 2 : ℝ)), fun f ↦ setAt (p.2 f) q false),
       (p.1 * ((if sign then -1 else 1) / (Real.sqrt 2 : ℝ)),
         fun f ↦ setAt (p.2 f) q true)])) acc,
      ∀ f : BasisFn, p.2 f w = f w := by
  induction ws generalizing acc with
  | nil => exact hacc
  | cons q qs ih =>
    apply ih (fun h ↦ hw (List.mem_cons_of_mem q h))
    intro p hp f
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      dsimp only <;>
      rw [setAt_outside _ q w _ (fun he ↦ hw (he ▸ List.mem_cons_self)), hacc a ha f]

theorem branchOver_outside (ws : List Nat) (sign : Bool) (w : Nat) (hw : w ∉ ws) :
    ∀ p ∈ branchOver ws sign, ∀ f : BasisFn, p.2 f w = f w := by
  apply branches_fold_outside ws sign w hw
  intro p hp f
  obtain rfl := List.mem_singleton.mp hp
  rfl

theorem writer_denote_outside (de : DefEnv) (F : Nat) (c : Ctx) (writer : Writer)
    (w : Nat) (hw : w ∉ Writer.wires de F c writer) (f : BasisFn) :
    ∀ p ∈ Writer.denote de F c writer f, p.2 w = f w := by
  induction writer generalizing f with
  | ketE e band =>
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact writeBits_outside _ _ w hw f
  | ketConst b band =>
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact write_fold_outside _ id (fun _ ↦ b) w
      (fun q hq he ↦ hw (he ▸ hq)) f
  | ketPlus band | ketMinus band =>
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact branchOver_outside _ _ w hw a ha f
  | tensor l r ihl ihr =>
    intro p hp
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    exact (ihr (fun h ↦ hw (List.mem_append_right _ h)) a.2 b hb).trans
      (ihl (fun h ↦ hw (List.mem_append_left _ h)) f a ha)

private theorem tensor_fold_outside {α : Type} (xs : List α) (body : α → BasisFn → Superposition)
    (w : Nat) (hbody : ∀ k ∈ xs, ∀ f p, p ∈ body k f → p.2 w = f w)
    (f : BasisFn) (acc : Superposition) (hacc : ∀ p ∈ acc, p.2 w = f w) :
    ∀ p ∈ xs.foldl (fun acc k ↦ acc.flatMap (fun a ↦
      (body k a.2).map (fun b ↦ (a.1 * b.1, b.2)))) acc, p.2 w = f w := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons k ks ih =>
    apply ih (fun j hj ↦ hbody j (List.mem_cons_of_mem k hj))
    intro p hp
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    exact (hbody k List.mem_cons_self a.2 b hb).trans (hacc a ha)

theorem ket_denote_outside (de : DefEnv) (F : Nat) (c : Ctx) (ket : Ket)
    (w : Nat) (hw : w ∉ Ket.wires de F c ket) (f : BasisFn) :
    ∀ p ∈ Ket.denote de F c ket f, p.2 w = f w := by
  induction ket generalizing c f with
  | w writer => exact writer_denote_outside de F c writer w hw f
  | smul e ket ih =>
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact ih c hw f a ha
  | add l r ihl ihr =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ihl c (fun h ↦ hw (List.mem_append_left _ h)) f p hp
    · exact ihr c (fun h ↦ hw (List.mem_append_right _ h)) f p hp
  | ampAt name i =>
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rfl
  | sum v bd ket ih =>
    intro p hp
    obtain ⟨j, hj, hp⟩ := List.mem_flatMap.mp hp
    exact ih _ (fun h ↦ hw (List.mem_flatMap.mpr ⟨j, hj, h⟩)) f p hp
  | tensorIx v bd ket ih =>
    simp only [Ket.denote]
    apply tensor_fold_outside _ (fun j : ℂ ↦ Ket.denote de F (c.withVar v j) ket) w
    · intro j hj g p hp
      exact ih _ (fun h ↦ hw (List.mem_flatMap.mpr ⟨j, hj, h⟩)) g p hp
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      rfl

/-- The existing basis projector fixes the complete denoted superposition. -/
private theorem projector_sum (dim w : Nat) (hwd : w < dim)
    (xs : Superposition) (hx : ∀ p ∈ xs, p.2 w = false) :
    BaseUCom.proj w dim false * (xs.map (fun p ↦ p.1 • f_to_vec dim p.2)).sum =
      (xs.map (fun p ↦ p.1 • f_to_vec dim p.2)).sum := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.mul_smul]
    rw [ih (fun q hq ↦ hx q (List.mem_cons_of_mem p hq)),
      proj_false_on_f_to_vec dim w hwd, hx p List.mem_cons_self]
    simp

theorem toVec_projector (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (ket : Ket)
    (w : Nat) (hwd : w < dim) (hw : w ∉ Ket.wires de F c ket) :
    BaseUCom.proj w dim false * Ket.toVec de F c dim ket = Ket.toVec de F c dim ket := by
  unfold Ket.toVec
  exact projector_sum dim w hwd _ (ket_denote_outside de F c ket w hw (fun _ ↦ false))

/-- Spatial checks on the parsed input suffice for every private clean-wire obligation. -/
theorem input_clean (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (pre : Assertion)
    (W : List Nat) (hbound : ∀ w ∈ W, w < dim)
    (hdisjoint : ∀ w ∈ W, w ∉ Assertion.wires de F c pre) :
    CleanOn dim W (ApproximateSpec.inputDensity de F c dim pre) := by
  intro w hw
  have hv := toVec_projector de F c dim pre.ket w (hbound w hw) (hdisjoint w hw)
  have hv' := congrArg Matrix.conjTranspose hv
  rw [Matrix.conjTranspose_mul, BaseUCom.proj_conjTranspose] at hv'
  change BaseUCom.proj w dim false *
    (Ket.toVec de F c dim pre.ket * (Ket.toVec de F c dim pre.ket)ᴴ) *
      BaseUCom.proj w dim false = _
  rw [← Matrix.mul_assoc, hv, Matrix.mul_assoc, hv']
  rfl

#verify_clean writer_denote_outside
#verify_clean ket_denote_outside
#verify_clean toVec_projector
#verify_clean input_clean

end FormalRV.QParamSpecPPM.InputLocality
