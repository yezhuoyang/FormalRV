/-
  FormalRV.QParamSpec.BasisTransport
  ──────────────────────────────────
  **`BasisAct` — A MATRIX ACTS ON BASIS STATES BY A PERMUTATION WITH A PHASE.**

  `BasisAct dim M phi pi` says `M |g> = phi g * |pi g>`.  It is the shape every exact
  basis-permuting gate has, and the algebra below is what lets a proof carry one through a
  composition, a conjugation, an outer product and a superposition.

  ⚠ NOT ABOUT GROVER.  This lived in `QParamSpec/GroverIterate.lean` §0 because Grover's oracle
  was the first thing that needed it, and `Basis/AncillaFreshness.lean`'s freshness calculus then
  had to reach through a Grover file to state a diagonal-commutes-with-projector lemma.

  ⚠ IT IS DELIBERATELY NOT AN EXISTENTIAL.  `CircPairRail.dRev_superposition` already transports
  `superOf` through the reversible fragment, but its phase is existentially bound with only
  `omega f * conj (omega f) = 1` recorded — so it cannot be identified with a SIGN FLIP, and it
  cannot say WHICH labels are marked.  That is exactly why this is stated on `BasisAct`.
-/

import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairRail
import FormalRV.QPE.ControlledGates
import FormalRV.QParam.Ex1_ParallelH
import FormalRV.Core.UComUnitary
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisTransport

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.QParam.Ex1 (bandMat bandAssign uniformBand zeroKet)
open Matrix

/-! ## §0. THE TRANSPORT ALGEBRA

`BasisAct dim M φ π` is the ONLY interface §1 needs from a circuit: "`M` sends each computational
basis vector to a scalar multiple of another one".  It composes, and it transports `superOf` with
its amplitudes.

⚠ Deliberately NOT an existential.  `CircPairRail.dRev_superposition` already transports `superOf`
through the reversible fragment, but its phase `ω` is `∃`-bound with only `ω f · conj (ω f) = 1`
recorded — so it cannot be identified with a SIGN FLIP, and it cannot say WHICH labels are marked.
That is exactly why §1 is stated on `BasisAct` and not on `dRev`. -/

/-- `M |g⟩ = φ g · |π g⟩`. -/
def BasisAct (dim : Nat) (M : Square dim) (φ : (Nat → Bool) → ℂ)
    (π : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∀ g, M * f_to_vec dim g = φ g • f_to_vec dim (π g)

theorem BasisAct.comp {dim : Nat} {M₁ M₂ : Square dim} {φ₁ φ₂ : (Nat → Bool) → ℂ}
    {π₁ π₂ : (Nat → Bool) → (Nat → Bool)}
    (h₁ : BasisAct dim M₁ φ₁ π₁) (h₂ : BasisAct dim M₂ φ₂ π₂) :
    BasisAct dim (M₂ * M₁) (fun g => φ₁ g * φ₂ (π₁ g)) (fun g => π₂ (π₁ g)) := by
  intro g
  rw [Matrix.mul_assoc, h₁ g, Matrix.mul_smul, h₂ (π₁ g), smul_smul]

theorem BasisAct.one (dim : Nat) : BasisAct dim 1 (fun _ => 1) id := by
  intro g; rw [Matrix.one_mul, one_smul]; rfl

theorem BasisAct.congr {dim : Nat} {M : Square dim} {φ φ' : (Nat → Bool) → ℂ}
    {π π' : (Nat → Bool) → (Nat → Bool)} (h : BasisAct dim M φ π)
    (hφ : ∀ g, φ g = φ' g) (hπ : ∀ g, π g = π' g) : BasisAct dim M φ' π' := by
  intro g; rw [h g, hφ g, hπ g]

/-! ### §0.1 The two transport theorems -/

theorem conj_outer (dim : Nat) (M : Square dim)
    (v w : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    M * (v * wᴴ) * Mᴴ = (M * v) * (M * w)ᴴ := by
  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- `M |f⟩⟨g| Mᴴ = φ f · conj(φ g) · |π f⟩⟨π g|`. -/
theorem outerOf_transport {dim : Nat} {M : Square dim} {φ : (Nat → Bool) → ℂ}
    {π : (Nat → Bool) → (Nat → Bool)} (h : BasisAct dim M φ π) (f g : Nat → Bool) :
    M * outerOf dim f g * Mᴴ = (φ f * star (φ g)) • outerOf dim (π f) (π g) := by
  show M * (f_to_vec dim f * (f_to_vec dim g)ᴴ) * Mᴴ = _
  rw [conj_outer, h f, h g, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  rfl

/-- ★★★★★ **`superOf` IS TRANSPORTED, AMPLITUDES AND LABELS.**  Arbitrary `Finset`, arbitrary
    amplitudes, arbitrary label map — exactly `CircPairRail.superOf`'s own generality. -/
theorem superOf_transport {dim : Nat} {M : Square dim} {φ : (Nat → Bool) → ℂ}
    {π : (Nat → Bool) → (Nat → Bool)} (h : BasisAct dim M φ π)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    M * superOf dim S α F * Mᴴ
      = superOf dim S (fun x => φ (F x) * α x) (fun x => π (F x)) := by
  show M * (∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y)) * Mᴴ = _
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, outerOf_transport h, smul_smul]
  congr 1
  rw [star_mul']
  ring

/-- ★ `superOf` IS `|ψ⟩⟨ψ|` for the ket built from its OWN fields.  Needed by §2, where the
    operator is NOT a `BasisAct` and the double sum must be recombined. -/
theorem superOf_eq_ket (dim : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (F : ι → (Nat → Bool)) :
    superOf dim S α F
      = (∑ x ∈ S, α x • f_to_vec dim (F x)) * (∑ x ∈ S, α x • f_to_vec dim (F x))ᴴ := by
  show (∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y)) = _
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
  show (α x * star (α y)) • (f_to_vec dim (F x) * (f_to_vec dim (F y))ᴴ)
    = α x • star (α y) • (f_to_vec dim (F x) * (f_to_vec dim (F y))ᴴ)
  module

/-! ### §0.2 The primitive gate instances, at the LANGUAGE's own lowered terms -/

theorem BasisAct.X (dim n : Nat) (h : n < dim) :
    BasisAct dim (uc_eval (BaseUCom.X n : BaseUCom dim)) (fun _ => 1)
      (fun g => update g n (!g n)) := by
  intro g; rw [f_to_vec_X_uc_eval dim n h g, one_smul]

theorem BasisAct.Rz (dim n : Nat) (h : n < dim) (θ : ℝ) :
    BasisAct dim (uc_eval (BaseUCom.Rz θ n : BaseUCom dim))
      (fun g => if g n then Complex.exp ((θ : ℂ) * Complex.I) else 1) id :=
  fun g => f_to_vec_Rz_uc_eval dim n h θ g

theorem BasisAct.cRz (dim q t : Nat) (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) (lam : ℝ) :
    BasisAct dim (uc_eval (FormalRV.Framework.BaseUCom.controlled_Rz q t lam : BaseUCom dim))
      (fun g => if g q ∧ g t then Complex.exp ((lam : ℂ) * Complex.I) else 1) id :=
  fun g => FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim q t hq ht hqt lam g

end FormalRV.QParamSpec.BasisTransport
