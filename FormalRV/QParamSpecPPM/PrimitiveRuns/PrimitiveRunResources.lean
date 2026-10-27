import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRunFrame
import FormalRV.QParamSpecPPM.Capsules.ResourceCommutation

/-!
# Resource locality and commutation of primitive rotation runs

This module proves that the junk of primitive rotations is additive (`additive_comp`,
`conditional_additive`, `primitive_additive`), that its touched wires are in range (`touched_bounded`)
and that it is local to unitaries commuting on those wires (`primitive_local`). `primitive_commutes`,
`fold_commutes` and `commutes` show that the junk of a primitive rotation, of a step list and of a whole
ready run commutes with any command fresh on the touched wires.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveRunResources

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.PrimitiveRotation FormalRV.QParamSpecPPM.ExactRunComposition
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation FormalRV.QParamSpecPPM.PrimitiveRunCertificate
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.QuarterRotEncapsulation

theorem additive_comp {dim : Nat} (J K : DensityMat dim → DensityMat dim)
    (hJ : JunkAdditive J) (hK : JunkAdditive K) : JunkAdditive (K ∘ J) := by
  intro ρ σ
  change K (J (ρ + σ)) = _
  rw [hJ ρ σ, hK (J ρ) (J σ)]
  rfl

theorem conditional_additive {dim : Nat} (r : Nat) (J : DensityMat dim → DensityMat dim)
    (hJ : JunkAdditive J) : JunkAdditive (ConditionalCapsule.conditionalJ r J) := by
  intro ρ σ
  change ∀ a b, J (a + b) = J a + J b at hJ
  simp only [ConditionalCapsule.conditionalJ, Matrix.mul_add, Matrix.add_mul, hJ]
  abel

theorem primitive_additive (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (site : GExpr) (dim : Nat) (r : RotSym) (he : depth r ≤ 3) :
    JunkAdditive (junk cfg st env aenv site dim r) := by
  have hz : depth r = 0 ∨ depth r = 1 ∨ depth r = 2 ∨ depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz
  · simp only [junk, hz]; exact fun _ _ ↦ rfl
  · simp only [junk, hz]; exact fun _ _ ↦ rfl
  · simp only [junk, hz]; exact ResourceCommutation.quarter_additive _ _ _ _ _
  · have hp : JunkAdditive (TFrameClosure.positiveJ dim
        (ancilla cfg env aenv site 0) (slot cfg st env aenv 0) (slot cfg st env aenv 1) (slot cfg st env aenv 2)
        (ancilla cfg env aenv site 1) (slot cfg st env aenv 3) (slot cfg st env aenv 4) (slot cfg st env aenv 5)) :=
      additive_comp _ _ (ResourceCommutation.quarter_additive _ _ _ _ _)
        (conditional_additive _ _ (ResourceCommutation.quarter_additive _ _ _ _ _))
    cases hn : r.neg with
    | false => simpa only [junk,hz,hn,Bool.false_eq_true,if_false] using hp
    | true => simp only [junk,hz,hn,if_true,TFrameClosure.negativeJ]
              exact additive_comp _ _ hp (ResourceCommutation.quarter_additive _ _ _ _ _)

theorem touched_bounded (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (site : GExpr) (dim : Nat) (r : RotSym) (he : depth r ≤ 3)
    (hr : ResourcesReady cfg st env aenv site dim r) :
    ∀ w ∈ touched cfg st env aenv site r, w < dim := by
  have hz : depth r = 0 ∨ depth r = 1 ∨ depth r = 2 ∨ depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz
  · simp [touched,hz]
  · simp [touched,hz]
  · simp only [ResourcesReady,hz] at hr
    simp [touched,hz,hr.1.a_lt,hr.1.rr_lt,hr.1.r0_lt,hr.1.r1_lt]
  · cases hn : r.neg with
    | false =>
      simp only [ResourcesReady,hz,hn,Bool.false_eq_true,if_false] at hr
      simp [touched,hz,hn,hr.1.a_lt,hr.1.rr_lt,hr.1.r0_lt,hr.1.r1_lt,
        hr.2.1.a_lt,hr.2.1.rr_lt,hr.2.1.r0_lt,hr.2.1.r1_lt]
    | true =>
      simp only [ResourcesReady,hz,hn,if_true] at hr
      simp [touched,hz,hn,hr.1.a_lt,hr.1.rr_lt,hr.1.r0_lt,hr.1.r1_lt,
        hr.2.1.a_lt,hr.2.1.rr_lt,hr.2.1.r0_lt,hr.2.1.r1_lt,
        hr.2.2.2.1.a_lt,hr.2.2.2.1.rr_lt,hr.2.2.2.1.r0_lt,hr.2.2.2.1.r1_lt]

theorem primitive_local (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (site : GExpr) (dim : Nat) (r : RotSym) (he : depth r ≤ 3)
    (U : Square dim) (hU : ∀ w ∈ touched cfg st env aenv site r, CommutesAt U w) :
    ResourceLocal U (junk cfg st env aenv site dim r) := by
  have hz : depth r = 0 ∨ depth r = 1 ∨ depth r = 2 ∨ depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz
  · simp only [junk,hz]; exact fun _ ↦ rfl
  · simp only [junk,hz]; exact fun _ ↦ rfl
  · simp only [touched,hz] at hU
    simp only [junk,hz]
    exact qrJunk_resourceLocal U (hU _ (by simp)) (hU _ (by simp))
      (hU _ (by simp)) (hU _ (by simp))
  · cases hn : r.neg with
    | false =>
      simp only [touched,hz,hn,Bool.false_eq_true,if_false] at hU
      simp only [junk,hz,hn,Bool.false_eq_true,if_false]
      exact TResourceComposition.positive_resourceLocal U (hU _ (by simp)) (hU _ (by simp))
        (hU _ (by simp)) (hU _ (by simp)) (hU _ (by simp)) (hU _ (by simp))
        (hU _ (by simp)) (hU _ (by simp))
    | true =>
      simp only [touched,hz,hn,if_true] at hU
      simp only [junk,hz,hn,if_true]
      exact TResourceComposition.negative_resourceLocal U (hU _ (by simp)) (hU _ (by simp))
        (hU _ (by simp)) (hU _ (by simp)) (hU _ (by simp)) (hU _ (by simp))
        (hU _ (by simp)) (hU _ (by simp)) (hU _ (by simp)) (hU _ (by simp))
        (hU _ (by simp)) (hU _ (by simp))

theorem primitive_commutes (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (site : GExpr) (dim : Nat) (r : RotSym) (he : depth r ≤ 3)
    (hr : ResourcesReady cfg st env aenv site dim r) (C : BaseCom dim)
    (hf : ∀ w ∈ touched cfg st env aenv site r, ComFresh w C) :
    JunkCommutesWith (junk cfg st env aenv site dim r) C :=
  ResourceCommutation.commutes_of_fresh (touched_bounded cfg st env aenv site dim r he hr)
    (primitive_additive cfg st env aenv site dim r he)
    (primitive_local cfg st env aenv site dim r he) C hf

theorem fold_commutes {dim : Nat} (ss : List (Step dim)) (C : BaseCom dim)
    (hs : ∀ s ∈ ss, JunkCommutesWith s.junk C) :
    ∀ J, JunkCommutesWith J C → JunkCommutesWith (junkFrom ss J) C := by
  induction ss with
  | nil => exact fun _ h ↦ h
  | cons s ss ih =>
    intro J hJ
    apply ih (fun t ht ↦ hs t (by simp [ht])) (s.junk ∘ J)
    intro ρ
    change c_eval C (s.junk (J ρ)) = _
    rw [hs s (by simp) (J ρ), hJ ρ]
    rfl

theorem commutes (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (base : GExpr) (rs : List RotSym) (data : List Nat)
    (h : Ready cfg st env aenv dim base rs data) (C : BaseCom dim)
    (hf : ∀ i ∈ items cfg base 0 st rs,
      ∀ w ∈ touched cfg i.before env aenv i.site i.rotation, ComFresh w C) :
    JunkCommutesWith (junkFrom (stages cfg env aenv dim (items cfg base 0 st rs)) id) C := by
  apply fold_commutes _ C _ id (fun _ ↦ rfl)
  intro s hs
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  exact primitive_commutes cfg i.before env aenv i.site dim i.rotation
    (h.primitive i.rotation (rotation_mem cfg st base rs i hi)).2 (h.resources i hi) C (hf i hi)

#verify_clean FormalRV.QParamSpecPPM.PrimitiveRunResources.primitive_commutes
#verify_clean FormalRV.QParamSpecPPM.PrimitiveRunResources.commutes

end FormalRV.QParamSpecPPM.PrimitiveRunResources
