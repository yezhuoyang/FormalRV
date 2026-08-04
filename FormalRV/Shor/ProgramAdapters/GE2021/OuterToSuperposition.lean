/-
  FormalRV.Shor.ProgramAdapters.GE2021.OuterToSuperposition
  ═════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE LIFT THAT TURNS EVERY `_outer` THEOREM IN THE REPO INTO AN
  ∀-SUPERPOSITION THEOREM.**

  ## The situation

  A large family of the repo's density-layer results is stated in `_outer` form: the channel maps the
  basis-pair outer product `|f₁⟩⟨f₂|` to `|φ f₁⟩⟨φ f₂|`, for two arbitrary basis states satisfying
  some precondition.  `MeasuredANDNUncompute.measANDNUncompute_outer`, and the whole measured-adder
  carry chain built on it in `Shor/MeasuredAdderCarryPhys.lean` (`gidneyMeasFirstReversePhys_outer`,
  `…InteriorReversePhys_outer`, `…LastReversePhys_outer`, `gidneyMeasFullReversePhys_outer`,
  `gidneyAdderMeasuredPhys_outer_on_encoded`, `…_on_block`), are all of this shape.

  A two-basis-state statement is NOT obviously a statement about superpositions.  But `c_eval` is
  LINEAR in the density argument — `Core/DensitySem.c_eval_add` (`:476`), `c_eval_smul` (`:503`),
  `c_eval_finset_sum` (`:554`) — so a per-pair result extends over the whole support by bilinearity,
  with no new physics.

  ## What was missing

  `Shor/CEvalSupportLift.c_eval_eq_of_agree_on_support` (`:54`) already does this for TWO CHANNELS
  agreeing pairwise.  The `_outer` theorems are not of that shape: they equate ONE channel with an
  EXPLICIT OUTPUT `|φ f₁⟩⟨φ f₂|`.  §1 supplies that sibling.

  ⇒ One lemma, and every `_outer` theorem in the repo becomes an ∀-superposition theorem.

  ## Scope

  §1 is pure linear algebra over `c_eval`; it assumes nothing about the channel, the support, or the
  coefficients — no positivity, no normalisation, arbitrary `ℂ` weights, and the two superpositions
  may be over DIFFERENT index sets (§1b), which is what off-diagonal coherence needs.
-/
import FormalRV.Shor.CEvalSupportLift
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021OuterToSuperposition

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.CEvalSupportLift (outer_sum_expand)
open Matrix

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ THE LIFT -/

/-- **★★★★★ PER-PAIR OUTPUT ⇒ WHOLE-SUPERPOSITION OUTPUT.**

If a channel sends every basis-pair outer product `|F i⟩⟨F j|` (`i, j` in the support) to
`|G i⟩⟨G j|`, then it sends the pure density of `ψ = ∑ αᵢ|F i⟩` to the pure density of
`ψ' = ∑ αᵢ|G i⟩`.

⇒ This is the bridge from the repo's `_outer` family to genuine ∀-superposition statements.  It uses
only linearity of `c_eval`; no positivity, no normalisation, arbitrary complex coefficients. -/
theorem outer_to_superposition {dim : Nat} {ι : Type*}
    (C : BaseCom dim) (s : Finset ι) (α : ι → ℂ) (F G : ι → (Nat → Bool))
    (hpair : ∀ i ∈ s, ∀ j ∈ s,
      c_eval C (f_to_vec dim (F i) * (f_to_vec dim (F j))ᴴ)
        = f_to_vec dim (G i) * (f_to_vec dim (G j))ᴴ) :
    c_eval C ((∑ i ∈ s, α i • f_to_vec dim (F i)) * (∑ j ∈ s, α j • f_to_vec dim (F j))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (G i)) * (∑ j ∈ s, α j • f_to_vec dim (G j))ᴴ := by
  rw [outer_sum_expand s α (fun i => f_to_vec dim (F i)),
    outer_sum_expand s α (fun i => f_to_vec dim (G i)), c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [c_eval_smul, hpair i hi j hj]

/-- **★★★★★ …AND THE OFF-DIAGONAL FORM: two INDEPENDENT superpositions.**

The two sides may be indexed by different types and different supports, with no relation between
them.  ⇒ This is what "the channel preserves coherence" actually means, and it is the hypothesis
shape a composed gadget needs. -/
theorem outer_to_superposition₂ {dim : Nat} {ι κ : Type*}
    (C : BaseCom dim) (s : Finset ι) (u : Finset κ) (α : ι → ℂ) (β : κ → ℂ)
    (F G : ι → (Nat → Bool)) (H K : κ → (Nat → Bool))
    (hpair : ∀ i ∈ s, ∀ j ∈ u,
      c_eval C (f_to_vec dim (F i) * (f_to_vec dim (H j))ᴴ)
        = f_to_vec dim (G i) * (f_to_vec dim (K j))ᴴ) :
    c_eval C ((∑ i ∈ s, α i • f_to_vec dim (F i)) * (∑ j ∈ u, β j • f_to_vec dim (H j))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (G i)) * (∑ j ∈ u, β j • f_to_vec dim (K j))ᴴ := by
  have expand : (∑ i ∈ s, α i • f_to_vec dim (F i)) * (∑ j ∈ u, β j • f_to_vec dim (H j))ᴴ
      = ∑ i ∈ s, ∑ j ∈ u, (α i * star (β j)) • (f_to_vec dim (F i) * (f_to_vec dim (H j))ᴴ) := by
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have expand' : (∑ i ∈ s, α i • f_to_vec dim (G i)) * (∑ j ∈ u, β j • f_to_vec dim (K j))ᴴ
      = ∑ i ∈ s, ∑ j ∈ u, (α i * star (β j)) • (f_to_vec dim (G i) * (f_to_vec dim (K j))ᴴ) := by
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [expand, expand', c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [c_eval_smul, hpair i hi j hj]

/-! ## §2. ⚠ THE LIFT IS NOT VACUOUS, AND IT IS NOT TRIVIAL

⚠ A lift whose hypothesis nothing satisfies would be worthless, and one whose conclusion followed
without the hypothesis would be worse.  §2 pins both ends. -/

/-- ⚠★★ **The hypothesis is satisfiable**: the identity channel meets it with `G = F`, so §1's
conclusion is reachable. -/
theorem outer_to_superposition_is_inhabited {dim : Nat} {ι : Type*}
    (s : Finset ι) (F : ι → (Nat → Bool)) :
    ∀ i ∈ s, ∀ j ∈ s,
      c_eval (Com.cskip : BaseCom dim) (f_to_vec dim (F i) * (f_to_vec dim (F j))ᴴ)
        = f_to_vec dim (F i) * (f_to_vec dim (F j))ᴴ :=
  fun _ _ _ _ => rfl

/-- ⚠★★★ **Why the hypothesis must range over ALL PAIRS, not just the diagonal.**

A projector ANNIHILATES a basis state that disagrees with it.  That is the mechanism by which a
measurement can fix every diagonal pair `|f⟩⟨f|` and still destroy an off-diagonal pair `|f⟩⟨f'|`
whose two sides disagree on the measured wire — the cross term is killed outright.

⇒ So a lift asking only for diagonal agreement would be UNSOUND, and §1's `∀ i ∈ s, ∀ j ∈ s` is
exactly the strength needed.  It is also why the repo's `_outer` family — which quantifies over two
INDEPENDENT basis states rather than one — is the right shape to have proved. -/
theorem projector_annihilates_disagreeing_basis (dim q : Nat) (hq : q < dim) (f : Nat → Bool)
    (hf : f q = false) :
    FormalRV.Framework.BaseUCom.proj q dim true * f_to_vec dim f = 0 := by
  rw [proj_true_on_f_to_vec dim q hq, if_neg (by rw [hf]; simp)]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021OuterToSuperposition.outer_to_superposition
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021OuterToSuperposition.outer_to_superposition₂
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021OuterToSuperposition.outer_to_superposition_is_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021OuterToSuperposition.projector_annihilates_disagreeing_basis

end

end FormalRV.Shor.ProgramAdapters.GE2021OuterToSuperposition
