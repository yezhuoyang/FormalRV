import FormalRV.QParamSpecPPM.CompilationClauses.CheckedCompilation

/-!
# Approximation for classical equations in `ensures`

The same written state tolerance also bounds proximity to a state satisfying the classical
support equations. At zero error this is exactly `specCregOf`. A changed classical bit is not
silently treated as exact when compilation is approximate. Resource locality is stated on
the actual band projectors; it is separate from a proof about the compiled program.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClassicalTransfer

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.CheckedCompilation
open scoped Matrix.Norms.L2Operator

noncomputable def approxCregHolds (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (ρin ρout : DensityMat dim) : Prop :=
  errorWellFormed de fuel c post ∧ ∃ σ : DensityMat dim,
    cregHolds de fuel c dim σ post.creg ∧
      ‖ρout - σ‖ ≤ errorValue de fuel c post * ‖ρin‖

noncomputable def approxSpecCregOf (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  underBinders de fuel b.binders c (fun c' => match b.assumes, b.ensures with
    | some pre, some post => approxCregHolds de fuel c' dim post
        (inputDensity de fuel c' dim pre) (c_eval C (inputDensity de fuel c' dim pre))
    | _, _ => True)

/-- Locality for each retained classical support projector. -/
noncomputable def resourceLocal (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (J : DensityMat dim → DensityMat dim) : Prop :=
  ∀ p ∈ post.creg, ∀ σ,
    bandProj dim (p.1.wires de fuel c)
        (fun j => Nat.testBit (toN (SExpr.evalF de fuel c p.2)) j) * J σ =
      J (bandProj dim (p.1.wires de fuel c)
        (fun j => Nat.testBit (toN (SExpr.evalF de fuel c p.2)) j) * σ)

theorem resourceLocal_id (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) : resourceLocal de fuel c dim post id := fun _ _ _ => rfl

theorem cregHolds_junk (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (J : DensityMat dim → DensityMat dim)
    (hJ : resourceLocal de fuel c dim post J) (σ : DensityMat dim)
    (h : cregHolds de fuel c dim σ post.creg) : cregHolds de fuel c dim (J σ) post.creg := by
  intro p hp
  rw [hJ p hp, h p hp]

theorem approxCregHolds_zero (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (ρin ρout : DensityMat dim)
    (hz : errorValue de fuel c post = 0) :
    approxCregHolds de fuel c dim post ρin ρout ↔
      errorWellFormed de fuel c post ∧ cregHolds de fuel c dim ρout post.creg := by
  constructor
  · rintro ⟨hw, σ, hs, hd⟩
    have hn : ‖ρout - σ‖ = 0 := le_antisymm (by simpa [hz] using hd) (norm_nonneg _)
    have he : ρout = σ := sub_eq_zero.mp (norm_eq_zero.mp hn)
    exact ⟨hw, he.symm ▸ hs⟩
  · rintro ⟨hw, hs⟩
    exact ⟨hw, ρout, hs, by simp [hz]⟩

theorem source_creg {source target : SpecBlock} (h : SameClauses source target)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hs : specCregOf source de fuel c dim C) : specCregOf target de fuel c dim C := by
  unfold specCregOf at hs ⊢
  rw [h.binders, h.assumes] at hs
  apply underBinders_mp1 de fuel target.binders c _ _ _ hs
  intro c' hs
  cases ha : target.assumes with
  | none => trivial
  | some pre =>
    cases hp : source.ensures with
    | none =>
      have ht : target.ensures = none := by
        cases ht : target.ensures with
        | none => rfl
        | some post => simpa [hp, ht] using h.postCreg
      simp only [ht]
    | some sourcePost =>
      cases ht : target.ensures with
      | none => trivial
      | some post =>
        have he : sourcePost.creg = post.creg := by simpa [hp, ht] using h.postCreg
        simpa only [ha, hp, ht, he] using hs

/-- Source classical support and local compiler certificates derive the target's approximate
classical equations. The target budget is the `within` on its existing `ensures` assertion. -/
theorem creg_of_verified {dim : Nat} {w : Witness dim} {checks}
    (hv : Verified w checks)
    (hs : specCregOf w.sourceSpec w.defs w.specFuel w.context dim w.sourceModel)
    (hj : rows w (fun c _ post => resourceLocal w.defs w.specFuel c dim post (w.junk c)))
    (actual : BaseCom dim) (he : ∀ ρ, c_eval actual ρ = c_eval w.targetModel ρ) :
    approxSpecCregOf w.targetSpec w.defs w.specFuel w.context dim actual := by
  have hsource := source_creg (hv.get .preservedClauses) _ _ _ _ _ hs
  have hrows := rows_and (hv.get .localCompilation) (rows_and (hv.get .cleanResources)
    (rows_and hj (hv.get .errorBudget)))
  unfold specCregOf at hsource
  unfold rows at hrows
  unfold approxSpecCregOf
  refine underBinders_mp2 w.defs w.specFuel w.targetSpec.binders w.context _ _ _ ?_
    hsource hrows
  intro c hsource hrow
  cases ha : w.targetSpec.assumes with
  | none => trivial
  | some pre =>
    cases hp : w.targetSpec.ensures with
    | none => trivial
    | some post =>
      simp only [ha, hp] at hsource hrow ⊢
      obtain ⟨hcert, hclean, hj, hw, hb⟩ := hrow
      refine ⟨hw, w.junk c (c_eval w.sourceModel (inputDensity w.defs w.specFuel c dim pre)),
        cregHolds_junk _ _ _ _ _ _ hj _ hsource, ?_⟩
      rw [he]
      exact (hcert.sound _ hclean).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- A single comparison state satisfies both parts of `ensures` simultaneously. -/
noncomputable def approxFullAssertionHolds (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (ρin ρout : DensityMat dim) : Prop :=
  errorWellFormed de fuel c post ∧ ∃ σ : DensityMat dim,
    assertionHolds de fuel c dim post σ ∧ cregHolds de fuel c dim σ post.creg ∧
      ‖ρout - σ‖ ≤ errorValue de fuel c post * ‖ρin‖

noncomputable def approxFullTriple (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  underBinders de fuel b.binders c (fun c' => match b.assumes, b.ensures with
    | some pre, some post => approxFullAssertionHolds de fuel c' dim post
        (inputDensity de fuel c' dim pre) (c_eval C (inputDensity de fuel c' dim pre))
    | _, _ => False)

/-- Both the quantum assertion and classical equations hold at the same ideal output. -/
theorem full_of_verified {dim : Nat} {w : Witness dim} {checks}
    (hv : Verified w checks)
    (hs : specCregOf w.sourceSpec w.defs w.specFuel w.context dim w.sourceModel)
    (hj : rows w (fun c _ post => resourceLocal w.defs w.specFuel c dim post (w.junk c)))
    (actual : BaseCom dim) (he : ∀ ρ, c_eval actual ρ = c_eval w.targetModel ρ) :
    approxFullTriple w.targetSpec w.defs w.specFuel w.context dim actual := by
  have hclass := source_creg (hv.get .preservedClauses) _ _ _ _ _ hs
  have hstate := specTriple_of_sameClauses (hv.get .preservedClauses) _ _ _ _ _
    (hv.get .sourceSpec)
  have hrows := rows_and (hv.get .localCompilation) (rows_and (hv.get .cleanResources)
    (rows_and hj (rows_and (hv.get .localFrame) (hv.get .errorBudget))))
  unfold specCregOf at hclass
  unfold specTriple at hstate
  have hsource := underBinders_mp2 w.defs w.specFuel w.targetSpec.binders w.context _ _
    (fun c => _ ∧ _) (fun _ a b => And.intro a b) hstate hclass
  unfold rows at hrows
  unfold approxFullTriple
  refine underBinders_mp2 w.defs w.specFuel w.targetSpec.binders w.context _ _ _ ?_
    hsource hrows
  intro c hsource hrow
  cases ha : w.targetSpec.assumes with
  | none => simp only [ha] at hrow
  | some pre =>
    cases hp : w.targetSpec.ensures with
    | none => simp only [ha, hp] at hrow
    | some post =>
      simp only [ha, hp] at hsource hrow ⊢
      obtain ⟨hcert, hclean, hj, hframe, hw, hb⟩ := hrow
      refine ⟨hw, w.junk c (c_eval w.sourceModel (inputDensity w.defs w.specFuel c dim pre)),
        assertionHolds_of_invisible_junk _ _ _ _ _ _ _ hsource.1 hframe.2.2,
        cregHolds_junk _ _ _ _ _ _ hj _ hsource.2, ?_⟩
      rw [he]
      exact (hcert.sound _ hclean).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

#verify_clean FormalRV.QParamSpecPPM.ClassicalTransfer.approxCregHolds_zero
#verify_clean FormalRV.QParamSpecPPM.ClassicalTransfer.creg_of_verified
#verify_clean FormalRV.QParamSpecPPM.ClassicalTransfer.full_of_verified

end FormalRV.QParamSpecPPM.ClassicalTransfer
