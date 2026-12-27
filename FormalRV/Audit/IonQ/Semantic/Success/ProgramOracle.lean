import FormalRV.Audit.IonQ.Semantic.Success.ReadoutOracle
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.Controls

/-!
# From window commands to the success bound

The reduction of the paper's success bound to properties of the windows' commands.

`approximate_states_good` is the bound for families of work states that live in different spaces:
for each choice `ω` of the masks the program leaves work states `h ω e` (its Kraus branches, the
records of its measured uncomputations included), and a linear map `T ω` that does not increase
norms reads them as a work value: `T ω (h ω e)` is the basis state of the ideal value `val e`
whenever the pair `e` does not fail under `ω`.  The ideal values need only distinguish the group
elements (`hval`): the probability depends on the work states through their inner products
(`prob_congr_gram`), so any faithful encoding of the point has the distribution of the residues
(`prob_ideal_value`).  The map `T ω` is how a measured, approximate arithmetic meets the bound: on
the pairs where it is exact its records are in one state, the same for all of them, and `T ω` is
the inner product with that state.

`windowed_program_good` is the same statement for the commands: for each `ω`, windows `M ω k`
whose Kraus operators act on the exponent values by linear blocks, in the recycled-window loop
`blkLoop`; the expected probability that the readout's records hold a good pair is at least
`(max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))²`.

The work states have norm at most one because the windows preserve trace (`workState_norm`, from
`Blocks/Norm.blkU_mass`, window by window).

`windowed_controls_good` constructs the blocks: each window preserves trace (`hM`), avoids the
readout's records (`hrec`) and reads the exponent wires as controls (`hexp`,
`Blocks/Controls.ReadsAsControl`).

Hypotheses left to the program's proof: those three properties of its lowered windows, the reading
`T ω` of the work states with its exactness outside the failing pairs (`hexact`), and then the
bound `p` on the probability that a pair fails.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.IonQ.Success

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare (krausList ComAvoids)
open FormalRV.QParamSpec.CorpusShor (revN)
open FormalRV.Audit.Shared.Semiclassical
open FormalRV.Shor.DiscreteLog
open Matrix

/-! ## Ideal work values -/

/-- The basis state of a work value. -/
noncomputable def basisState {Y : Type*} [DecidableEq Y] (y : Y) : EuclideanSpace ℂ Y :=
  WithLp.toLp 2 fun z ↦ if z = y then 1 else 0

theorem basisState_inner {Y : Type*} [Fintype Y] [DecidableEq Y] (y y' : Y) :
    inner ℂ (basisState y) (basisState y') = if y = y' then 1 else 0 := by
  simp only [basisState, PiLp.inner_apply, RCLike.inner_apply]
  rw [Finset.sum_eq_single y]
  · by_cases h : y = y' <;> simp [h]
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem basisState_norm {Y : Type*} [Fintype Y] [DecidableEq Y] (y : Y) :
    ‖(basisState y : EuclideanSpace ℂ Y)‖ ≤ 1 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (basisState y : EuclideanSpace ℂ Y)
  rw [basisState_inner, ite_eq_left rfl] at h
  have h1 : ‖(basisState y : EuclideanSpace ℂ Y)‖ ^ 2 = 1 := by
    rw [← h]; simp
  nlinarith [norm_nonneg (basisState y : EuclideanSpace ℂ Y)]

section Values

variable (r d n1 n2 : ℕ)

/-- **Any faithful encoding of the group element has the ideal oracle's distribution.** -/
theorem prob_ideal_value {Y : Type*} [Fintype Y] [DecidableEq Y] (hr : 0 < r)
    (val : Pair n1 n2 → Y)
    (hval : ∀ e e', val e = val e' ↔
      (e.1.val + d * e.2.val) % r = (e'.1.val + d * e'.2.val) % r)
    (S : Finset (Pair n1 n2)) [DecidablePred (· ∈ S)] :
    prob (dlogKernel n1 n2) S (fun e ↦ basisState (val e)) =
      prob (dlogKernel n1 n2) S (dlogOracle r d n1 n2 hr) := by
  refine prob_congr_gram _ _ _ _ fun e e' ↦ ?_
  have ho : ∀ x : Pair n1 n2, dlogOracle r d n1 n2 hr x =
      basisState (⟨(x.1.val + d * x.2.val) % r, Nat.mod_lt _ hr⟩ : Fin r) := fun _ ↦ rfl
  rw [ho, ho, basisState_inner, basisState_inner]
  by_cases h : val e = val e'
  · rw [ite_eq_left h, ite_eq_left (Fin.ext ((hval e e').mp h))]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ((hval e e').mpr (Fin.mk.inj h')))]

open scoped Classical in
/-- **The success bound for work states read through contractions.**  For each `ω`, work states
`h ω e` of norm at most one in a space of their own, and a linear map `T ω` that does not increase
norms and sends `h ω e` to the basis state of the ideal value outside the failing pairs `B ω`.
When every pair fails with probability at most `p`, a good pair is read with expected probability
at least `(max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))²`. -/
theorem approximate_states_good {Ω : Type*} [Fintype Ω] {Y : Type*} [Fintype Y] [DecidableEq Y]
    (hr : 0 < r) (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2) (val : Pair n1 n2 → Y)
    (hval : ∀ e e', val e = val e' ↔
      (e.1.val + d * e.2.val) % r = (e'.1.val + d * e'.2.val) % r)
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    {Zt : Ω → Type*} [∀ ω, Fintype (Zt ω)]
    (h : ∀ ω, Pair n1 n2 → EuclideanSpace ℂ (Zt ω)) (hh : ∀ ω e, ‖h ω e‖ ≤ 1)
    (T : ∀ ω, EuclideanSpace ℂ (Zt ω) →ₗ[ℂ] EuclideanSpace ℂ Y) (hT : ∀ ω x, ‖T ω x‖ ≤ ‖x‖)
    (B : Ω → Finset (Pair n1 n2))
    (hexact : ∀ ω, ∀ e ∉ B ω, T ω (h ω e) = basisState (val e))
    (p : ℝ) (hp : ∀ e, ∑ ω, w ω * (if e ∈ B ω then 1 else 0) ≤ p) :
    (max 0 (Real.sqrt (((r : ℝ) - 1) / r * (8 / Real.pi ^ 2) ^ 2) - 2 * p)) ^ 2 ≤
      ∑ ω, w ω * prob (dlogKernel n1 n2) (goodOutcomes r d n1 n2) (h ω) := by
  have hread := dlog_expected_prob n1 n2 (goodOutcomes r d n1 n2)
    (fun e ↦ basisState (val e)) w hw0 hw1 (fun ω e ↦ T ω (h ω e)) B
    (fun ω e he ↦ (hexact ω e he).symm) (fun e ↦ basisState_norm _)
    (fun ω e ↦ (hT ω _).trans (hh ω e)) p hp
  rw [prob_ideal_value r d n1 n2 hr val hval] at hread
  have hmono : Real.sqrt (((r : ℝ) - 1) / r * (8 / Real.pi ^ 2) ^ 2) ≤
      Real.sqrt (prob (dlogKernel n1 n2) (goodOutcomes r d n1 n2) (dlogOracle r d n1 n2 hr)) :=
    Real.sqrt_le_sqrt (ideal_good r d n1 n2 hr hn1 hn2)
  calc (max 0 (Real.sqrt (((r : ℝ) - 1) / r * (8 / Real.pi ^ 2) ^ 2) - 2 * p)) ^ 2 ≤
        (max 0 (Real.sqrt (prob (dlogKernel n1 n2) (goodOutcomes r d n1 n2)
          (dlogOracle r d n1 n2 hr)) - 2 * p)) ^ 2 :=
        pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) 2
    _ ≤ ∑ ω, w ω * prob (dlogKernel n1 n2) (goodOutcomes r d n1 n2) (fun e ↦ T ω (h ω e)) := hread
    _ ≤ ∑ ω, w ω * prob (dlogKernel n1 n2) (goodOutcomes r d n1 n2) (h ω) :=
        Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left (prob_contraction _ _ (T ω) (hT ω) (h ω)) (hw0 ω)

end Values

/-! ## The windowed program -/

section Program

variable {dim xw wE R0 : ℕ}

theorem expWord_lt (n1 n2 : ℕ) (e : Pair n1 n2) : expWord n1 n2 e < 2 ^ (n1 + n2) := by
  unfold expWord
  have h1 := FormalRV.QParamSpec.QftInv.revN_lt n1 e.1.val
  have h2 := FormalRV.QParamSpec.QftInv.revN_lt n2 e.2.val
  rw [pow_add]
  nlinarith

/-- **The work states keep the initial norm**: for windows that preserve trace the squared norm
of a work state is the mass of the initial amplitudes. -/
theorem workState_norm_sq (n1 n2 : ℕ) (hx : xw + wE ≤ dim) (hfit : R0 + (n1 + n2) ≤ dim)
    (M : ℕ → BaseCom dim) (Λ : ℕ → Square dim → ℕ → (ℕ → ℂ) → ℕ → ℂ) (wid : ℕ → ℕ) (u0 : ℕ → ℂ)
    (n : ℕ) (hpos : blkPos wid n = n1 + n2)
    (hM : ∀ k < n, ∀ ρ, Matrix.trace (c_eval (M k) ρ) = Matrix.trace ρ)
    (hΛ : ∀ k < n, ∀ K ∈ krausList (M k), ∀ a < 2 ^ wid k, ∀ u,
      K * blkVec dim xw wE R0 (n1 + n2) a 0 u = blkVec dim xw wE R0 (n1 + n2) a 0 (Λ k K a u))
    (e : Pair n1 n2) :
    ‖workState dim xw wE R0 n1 n2 M Λ wid u0 n e‖ ^ 2 = blkMass dim xw wE R0 (n1 + n2) u0 := by
  have hmass := blkU_mass hx hfit M Λ wid u0 n hM hΛ n (le_refl n) (expWord n1 n2 e)
    (by rw [hpos]; exact expWord_lt n1 n2 e)
  rw [← hmass, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, list_sum_map_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold blkMass
  rw [← Fin.sum_univ_eq_sum_range (fun c ↦ Complex.normSq (blkFold dim xw wE R0 (n1 + n2)
    (blkU Λ wid u0 (blkBranches M n)[i.val] (expWord n1 n2 e)) c)) (2 ^ dim)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq]
  rfl

/-- **The work state of a pair of scalars has the norm of the initial state**, when the windows
preserve trace and act by blocks. -/
theorem workState_norm (n1 n2 : ℕ) (hx : xw + wE ≤ dim) (hfit : R0 + (n1 + n2) ≤ dim)
    (M : ℕ → BaseCom dim) (Λ : ℕ → Square dim → ℕ → (ℕ → ℂ) → ℕ → ℂ) (wid : ℕ → ℕ) (u0 : ℕ → ℂ)
    (n : ℕ) (hpos : blkPos wid n = n1 + n2)
    (hM : ∀ k < n, ∀ ρ, Matrix.trace (c_eval (M k) ρ) = Matrix.trace ρ)
    (hΛ : ∀ k < n, ∀ K ∈ krausList (M k), ∀ a < 2 ^ wid k, ∀ u,
      K * blkVec dim xw wE R0 (n1 + n2) a 0 u = blkVec dim xw wE R0 (n1 + n2) a 0 (Λ k K a u))
    (hu0 : blkMass dim xw wE R0 (n1 + n2) u0 ≤ 1) (e : Pair n1 n2) :
    ‖workState dim xw wE R0 n1 n2 M Λ wid u0 n e‖ ≤ 1 := by
  have hsq := workState_norm_sq n1 n2 hx hfit M Λ wid u0 n hpos hM hΛ e
  nlinarith [norm_nonneg (workState dim xw wE R0 n1 n2 M Λ wid u0 n e)]

open scoped Classical in
/-- **The success bound for the recycled-window program.**  For each choice `ω` of the masks,
window commands `M ω k` whose Kraus operators act on the exponent values by linear blocks
`Λ ω`, each window preserving trace, from an initial state of norm at most one.  With the work
states of `readout_is_oracle` read by contractions `T ω` as the ideal values outside the failing
pairs, the readout's records hold a good pair with expected probability at least
`(max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))²`. -/
theorem windowed_program_good {Ω : Type*} [Fintype Ω] {Y : Type*} [Fintype Y] [DecidableEq Y]
    (r d n1 n2 : ℕ) (hr : 0 < r) (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2) (hn : n2 ≤ n1)
    (hx : xw + wE ≤ dim) (hfit : R0 + (n1 + n2) ≤ dim)
    (hdis : xw + wE ≤ R0 ∨ R0 + (n1 + n2) ≤ xw)
    (M : Ω → ℕ → BaseCom dim) (Λ : Ω → ℕ → Square dim → ℕ → (ℕ → ℂ) → ℕ → ℂ) (wid : ℕ → ℕ)
    (u0 : ℕ → ℂ) (n : ℕ) (hwid : ∀ k < n, wid k ≤ wE) (hpos : blkPos wid n = n1 + n2)
    (hΛ : ∀ ω, ∀ k < n, ∀ K ∈ krausList (M ω k), ∀ a < 2 ^ wid k, ∀ r' < 2 ^ blkPos wid k, ∀ u,
      K * blkVec dim xw wE R0 (n1 + n2) a r' u =
        blkVec dim xw wE R0 (n1 + n2) a r' (Λ ω k K a u))
    (hlin : ∀ ω k K a, BlkLinear (Λ ω k K a))
    (hM : ∀ ω, ∀ k < n, ∀ ρ, Matrix.trace (c_eval (M ω k) ρ) = Matrix.trace ρ)
    (hu0 : blkMass dim xw wE R0 (n1 + n2) u0 ≤ 1)
    (val : Pair n1 n2 → Y)
    (hval : ∀ e e', val e = val e' ↔
      (e.1.val + d * e.2.val) % r = (e'.1.val + d * e'.2.val) % r)
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (T : ∀ ω, EuclideanSpace ℂ (Fin (blkBranches (M ω) n).length × Fin (2 ^ dim)) →ₗ[ℂ]
      EuclideanSpace ℂ Y)
    (hT : ∀ ω x, ‖T ω x‖ ≤ ‖x‖) (B : Ω → Finset (Pair n1 n2))
    (hexact : ∀ ω, ∀ e ∉ B ω,
      T ω (workState dim xw wE R0 n1 n2 (M ω) (Λ ω) wid u0 n e) = basisState (val e))
    (p : ℝ) (hp : ∀ e, ∑ ω, w ω * (if e ∈ B ω then 1 else 0) ≤ p) :
    (max 0 (Real.sqrt (((r : ℝ) - 1) / r * (8 / Real.pi ^ 2) ^ 2) - 2 * p)) ^ 2 ≤
      ∑ ω, w ω * ∑ v ∈ goodOutcomes r d n1 n2,
        (bandReadsProb dim ((List.range (n1 + n2)).map (fun j ↦ R0 + j)) (outWord n1 n2 v)
          (c_eval (blkLoop dim xw R0 n1 wid (M ω) n)
            (blkVec dim xw wE R0 (n1 + n2) 0 0 u0 *
              (blkVec dim xw wE R0 (n1 + n2) 0 0 u0)ᴴ))).re := by
  have hh : ∀ ω e, ‖workState dim xw wE R0 n1 n2 (M ω) (Λ ω) wid u0 n e‖ ≤ 1 := fun ω e ↦
    workState_norm n1 n2 hx hfit (M ω) (Λ ω) wid u0 n hpos (hM ω)
      (fun k hk K hK a ha u ↦ hΛ ω k hk K hK a ha 0 (Nat.two_pow_pos _) u) hu0 e
  have hmain := approximate_states_good r d n1 n2 hr hn1 hn2 val hval w hw0 hw1
    (fun ω ↦ workState dim xw wE R0 n1 n2 (M ω) (Λ ω) wid u0 n) hh T hT B hexact p hp
  refine hmain.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  congr 1
  rw [prob_sum_singleton]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [readout_is_oracle n1 n2 (by omega) hn hx hfit hdis (M ω) (Λ ω) wid u0 n hwid hpos (hΛ ω)
    (hlin ω) v, Complex.ofReal_re]

open scoped Classical in
/-- **The success bound for windows that read the exponent wires as controls.**  The blocks of
`windowed_program_good` are constructed (`Blocks/Controls.blk_of_controls`): each window is well
formed, avoids the readout's records and reads the exponent wires as controls.  What is left of
the windows is what they compute: the reading `T ω` of their work states as the ideal values
outside the failing pairs. -/
theorem windowed_controls_good {Ω : Type*} [Fintype Ω] {Y : Type*} [Fintype Y] [DecidableEq Y]
    (r d n1 n2 : ℕ) (hr : 0 < r) (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2) (hn : n2 ≤ n1)
    (hx : xw + wE ≤ dim) (hfit : R0 + (n1 + n2) ≤ dim)
    (hdis : xw + wE ≤ R0 ∨ R0 + (n1 + n2) ≤ xw)
    (M : Ω → ℕ → BaseCom dim) (wid : ℕ → ℕ) (u0 : ℕ → ℂ) (n : ℕ)
    (hwid : ∀ k < n, wid k ≤ wE) (hpos : blkPos wid n = n1 + n2)
    (hM : ∀ ω, ∀ k < n, ∀ ρ, Matrix.trace (c_eval (M ω k) ρ) = Matrix.trace ρ)
    (hrec : ∀ ω, ∀ k < n, ∀ q, R0 ≤ q → q < R0 + (n1 + n2) → ComAvoids q (M ω k))
    (hexp : ∀ ω, ∀ k < n, ∀ q, xw ≤ q → q < xw + wE → ReadsAsControl q (M ω k))
    (hu0 : blkMass dim xw wE R0 (n1 + n2) u0 ≤ 1)
    (val : Pair n1 n2 → Y)
    (hval : ∀ e e', val e = val e' ↔
      (e.1.val + d * e.2.val) % r = (e'.1.val + d * e'.2.val) % r)
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (T : ∀ ω, EuclideanSpace ℂ (Fin (blkBranches (M ω) n).length × Fin (2 ^ dim)) →ₗ[ℂ]
      EuclideanSpace ℂ Y)
    (hT : ∀ ω x, ‖T ω x‖ ≤ ‖x‖) (B : Ω → Finset (Pair n1 n2))
    (hexact : ∀ ω, ∀ e ∉ B ω,
      T ω (workState dim xw wE R0 n1 n2 (M ω)
        (fun _ K a ↦ blkBlock dim xw wE R0 (n1 + n2) K a) wid u0 n e) = basisState (val e))
    (p : ℝ) (hp : ∀ e, ∑ ω, w ω * (if e ∈ B ω then 1 else 0) ≤ p) :
    (max 0 (Real.sqrt (((r : ℝ) - 1) / r * (8 / Real.pi ^ 2) ^ 2) - 2 * p)) ^ 2 ≤
      ∑ ω, w ω * ∑ v ∈ goodOutcomes r d n1 n2,
        (bandReadsProb dim ((List.range (n1 + n2)).map (fun j ↦ R0 + j)) (outWord n1 n2 v)
          (c_eval (blkLoop dim xw R0 n1 wid (M ω) n)
            (blkVec dim xw wE R0 (n1 + n2) 0 0 u0 *
              (blkVec dim xw wE R0 (n1 + n2) 0 0 u0)ᴴ))).re :=
  windowed_program_good r d n1 n2 hr hn1 hn2 hn hx hfit hdis M
    (fun _ _ K a ↦ blkBlock dim xw wE R0 (n1 + n2) K a) wid u0 n hwid hpos
    (fun ω ↦ blk_hyp_of_controls hx hfit (M ω) wid n (le_of_eq hpos) (hrec ω) (hexp ω))
    (fun _ _ K a ↦ blkBlock_linear K a) hM hu0 val hval w hw0 hw1 T hT B hexact p hp

end Program

#verify_clean windowed_controls_good
#verify_clean prob_ideal_value
#verify_clean approximate_states_good
#verify_clean workState_norm_sq
#verify_clean workState_norm
#verify_clean windowed_program_good

end FormalRV.Audit.IonQ.Success
