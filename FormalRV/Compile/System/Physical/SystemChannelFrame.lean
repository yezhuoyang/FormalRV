import FormalRV.Compile.Preparation.PreparationTrace

/-! Local channel equations lift to arbitrary entangled callers. Off-diagonal spectator
blocks are arbitrary complex matrices, so local premises quantify over all matrices. The
blockwise calculation is proved equal to the existing Kraus execution with identity spectators.
It is a proof operation, not another program interpreter or a resource admission rule. -/
namespace FormalRV.Compile.SystemChannelFrame

set_option autoImplicit false

open Matrix PreparationExecution ObservedPreparationExecution
open scoped Kronecker BigOperators

variable {S P L Q : Type*} [Fintype S] [DecidableEq S]
  [Fintype P] [Fintype L] [Fintype Q]

def block (ρ : Matrix (S × P) (S × P) ℂ) (a b : S) : Matrix P P ℂ :=
  fun i j ↦ ρ (a, i) (b, j)

def lift (F : Matrix P P ℂ → Matrix L L ℂ)
    (ρ : Matrix (S × P) (S × P) ℂ) : Matrix (S × L) (S × L) ℂ :=
  fun i j ↦ F (block ρ i.1 j.1) i.2 j.2

theorem block_lift (F : Matrix P P ℂ → Matrix L L ℂ)
    (ρ : Matrix (S × P) (S × P) ℂ) (a b : S) :
    block (lift F ρ) a b = F (block ρ a b) := rfl

theorem lift_compose (F : Matrix P P ℂ → Matrix L L ℂ)
    (G : Matrix Q Q ℂ → Matrix P P ℂ) (ρ : Matrix (S × Q) (S × Q) ℂ) :
    lift F (lift G ρ) = lift (fun σ ↦ F (G σ)) ρ := rfl

/-- Identity spectator padding acts on every coherent block by the same local conjugation. -/
theorem conjugation (K : Matrix L P ℂ) (ρ : Matrix (S × P) (S × P) ℂ) :
    (1 ⊗ₖ K) * ρ * (1 ⊗ₖ K)ᴴ = lift (fun σ ↦ K * σ * Kᴴ) ρ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [lift, block, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply]

noncomputable def frame (channel : Kraus P L) : Kraus (S × P) (S × L) :=
  ⟨channel.count, fun i ↦ 1 ⊗ₖ channel.operator i⟩

theorem frame_run (channel : Kraus P L) (ρ : Matrix (S × P) (S × P) ℂ) :
    (frame channel).run ρ = lift channel.run ρ := by
  simp only [Kraus.run, frame, conjugation]
  ext i j
  simp only [lift, Kraus.run, Matrix.sum_apply]
  rfl

/-- A local black-box equation remains valid on an arbitrary entangled caller state. -/
theorem frame_equal (first second : Kraus P L)
    (contract : ∀ σ, first.run σ = second.run σ) (ρ : Matrix (S × P) (S × P) ℂ) :
    (frame first).run ρ = (frame second).run ρ := by
  rw [frame_run, frame_run]
  ext i j
  exact congrFun (congrFun (contract (block ρ i.1 j.1)) i.2) j.2

theorem frame_compose (first : Kraus P L) (second : Kraus Q P)
    (ρ : Matrix (S × Q) (S × Q) ℂ) :
    (frame (first.compose second)).run ρ =
      (frame first).run ((frame second).run ρ) := by
  rw [frame_run, frame_run, frame_run, lift_compose]
  ext i j
  exact congrFun (congrFun (Kraus.run_compose first second (block ρ i.1 j.1)) i.2) j.2

/-- Local trace preservation preserves every entry of the caller's reduced matrix. -/
theorem marginal (F : Matrix P P ℂ → Matrix L L ℂ)
    (preserves : ∀ σ, trace (F σ) = trace σ) (ρ : Matrix (S × P) (S × P) ℂ) :
    partialTrace (lift F ρ) = partialTrace ρ := by
  ext a b
  exact preserves (block ρ a b)

theorem frame_marginal (channel : Kraus P L) [DecidableEq P]
    (preserves : PreparationTrace.TracePreserving channel)
    (ρ : Matrix (S × P) (S × P) ℂ) :
    partialTrace ((frame channel).run ρ) = partialTrace ρ := by
  rw [frame_run]
  exact marginal channel.run ((PreparationTrace.trace_preserving_iff channel).mp preserves) ρ

/-- A locally proved replacement keeps the whole caller marginal, not just its trace. -/
theorem replacement (F : Matrix P P ℂ → Matrix L L ℂ) (prepared : Matrix L L ℂ)
    (contract : ∀ σ, F σ = trace σ • prepared) (ρ : Matrix (S × P) (S × P) ℂ) :
    lift F ρ = partialTrace ρ ⊗ₖ prepared := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [lift, contract, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
  rfl

#verify_clean block_lift
#verify_clean lift_compose
#verify_clean conjugation
#verify_clean frame_run
#verify_clean frame_equal
#verify_clean frame_compose
#verify_clean marginal
#verify_clean frame_marginal
#verify_clean replacement

end FormalRV.Compile.SystemChannelFrame
