import FormalRV.Shor.ProgramAdapters.SignedBasisAction
import FormalRV.Core.GateDecompositions

/-!
# The measured X-basis release, per outcome

The X-basis measurements by which Gidney 2025's circuits release registers (the methods mx_rz and
del_measure_x of the paper's reference code) are the source of the phase corrections that the paper
defers. This module states what one release does to an arbitrary superposition.

`Circ.mz q` is a Z-basis measure-and-reset, and the release is that cell after a Hadamard. Under
`c_eval` the cell is the sum over outcomes (`Com.meas` in `FormalRV/Core/DensitySem.lean`). Here
each outcome branch is stated separately, because a sign is visible only there:

    proj q dim b * (uc_eval (H q) * |f⟩)  =  (√2/2) · (-1)^(b ∧ f q) • |f[q := b]|

On outcome `b` the release sets wire `q` to `b`, which `dSem` records, and multiplies the branch by
`(-1)^(b ∧ f q)`, which `dSem` discards. `release_branch_superposition` transports this to a
superposition, where the factor becomes a relative phase.

Not proved here: that the paper's table of deferred phases equals this sign function (§4 takes it as
the hypothesis `hvent`); that the released wire is a function of the other wires, which is what
keeps two branches from colliding and must be proved at each release site; anything about `Circ`.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open Matrix

set_option autoImplicit false

/-! ## §1. The amplitude of a release branch -/

/-- The per-branch scale of an X-basis measurement: `|±⟩` overlap. -/
noncomputable def relAmp : ℂ := (Real.sqrt 2 / 2 : ℂ)

/-- **The release branch, on one basis state.**

On outcome `b`, the X-basis measure-and-reset of wire `q` sets that wire to `b` and multiplies the
branch by `(-1)^(b ∧ f q)`.  The reset half is what `dSem` records; the sign is what it discards. -/
theorem release_branch_basis (dim q : Nat) (hq : q < dim) (b : Bool) (f : Nat → Bool) :
    proj q dim b * (uc_eval (BaseUCom.H q : BaseUCom dim) * f_to_vec dim f)
      = (sgn (b && f q) * relAmp) • f_to_vec dim (update f q b) := by
  rw [f_to_vec_H_uc_eval dim q hq f, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    f_to_vec_proj dim q hq b, f_to_vec_proj dim q hq b]
  have h0 : update f q false q = false := by simp [update]
  have h1 : update f q true q = true := by simp [update]
  cases b
  · rw [h0, h1]
    simp [sgn, relAmp]
  · rw [h0, h1]
    cases f q <;> simp [sgn, relAmp]

/-! ## §2. The sign as a relative phase

With branches that differ only on the released wire, `f[q:=0]` and `f[q:=1]`, the input is a `|+⟩`
eigenstate on wire `q`, the two images coincide, and the `b = true` amplitude is zero
(`release_on_a_plus_eigenstate` below).

A sign is visible when the released wire is entangled with the rest: two branches whose remaining
wires differ and whose released wire differs. Then the images are distinct basis states and the sign
survives as a relative phase. This is the situation in the paper, where the released wire is a
borrow or wraparound flag computed from the data. -/

/-- Sanity check on §1: on a `|+⟩` eigenstate of the released wire, the `b = true` branch has zero
amplitude, because §1's two signs cancel. -/
theorem release_on_a_plus_eigenstate (dim q : Nat) (hq : q < dim) (f : Nat → Bool) :
    proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim)
        * (f_to_vec dim (update f q false) + f_to_vec dim (update f q true))) = 0 := by
  have h0 : update f q false q = false := by simp [update]
  have h1 : update f q true q = true := by simp [update]
  have e0 : update (update f q false) q true = update f q true := by
    funext i; by_cases hi : i = q <;> simp [update, hi]
  have e1 : update (update f q true) q true = update f q true := by
    funext i; by_cases hi : i = q <;> simp [update, hi]
  rw [Matrix.mul_add, Matrix.mul_add, release_branch_basis dim q hq true,
    release_branch_basis dim q hq true, h0, h1, e0, e1]
  simp [sgn]

/-- **The sign as a relative phase.**  Two branches whose released wire is entangled with the
rest: `y0` has it clear, `y1` has it set, and they differ elsewhere too.  On outcome `b = true` the
release negates the second branch and not the first. When the two images are distinct basis states
this is a relative phase, and it is what the deferred correction must cancel. -/
theorem release_sign_is_a_relative_phase (dim q : Nat) (hq : q < dim) (y0 y1 : Nat → Bool)
    (h0 : y0 q = false) (h1 : y1 q = true) :
    proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim)
        * (f_to_vec dim y0 + f_to_vec dim y1))
      = relAmp • f_to_vec dim (update y0 q true) - relAmp • f_to_vec dim (update y1 q true) := by
  rw [Matrix.mul_add, Matrix.mul_add, release_branch_basis dim q hq true,
    release_branch_basis dim q hq true, h0, h1]
  simp [sgn, sub_eq_add_neg]

/-! ## §3. Transport to a superposition — pure linearity, no hypothesis

Each branch picks up its own `(-1)^(b ∧ x i q)`, so on outcome `b = true` the release introduces a
relative phase between the branches whose released wire was set and those whose was not. -/

theorem release_branch_superposition {ι : Type} (dim q : Nat) (hq : q < dim) (b : Bool)
    (S : Finset ι) (x : ι → (Nat → Bool)) (α : ι → ℂ) :
    proj q dim b * (uc_eval (BaseUCom.H q : BaseUCom dim)
        * (∑ i ∈ S, α i • f_to_vec dim (x i)))
      = ∑ i ∈ S, (sgn (b && x i q) * relAmp * α i) • f_to_vec dim (update (x i) q b) := by
  rw [Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_smul, Matrix.mul_smul, release_branch_basis dim q hq b, smul_smul, mul_comm]

/-! ## §4. Cancelling the sign by a later correction

The paper discharges its deferred phases by a phase lookup applied at a later point
("qpu.z(V[Q_addr])" in the reference code). By `SignedBasisAction.signed_seq` a later diagonal
correction with sign `τ` composes by XOR. So the release followed by the correction is phase-clean
on the support exactly when `τ` agrees with the release's sign there.

The hypothesis `hvent` states that agreement. To discharge it for a program, one proves that its
table of recorded phases, `V[a] ^= parity(m & T[a])` in the paper, evaluates to the flag of the
release at the address the lookup reads. That is not done here. -/

theorem release_then_correction_is_phase_clean {ι : Type} (q : Nat) (b : Bool)
    (S : Finset ι) (x : ι → (Nat → Bool)) (τ : (Nat → Bool) → Bool)
    (hvent : ∀ i ∈ S, τ (update (x i) q b) = (b && x i q)) :
    ∀ i ∈ S, xor (b && x i q) (τ (update (x i) q b)) = false := by
  intro i hi
  rw [hvent i hi]
  cases (b && x i q) <;> rfl

/-- The composite sign of `release ⨾ correction` is `(b ∧ x i q) ⊕ τ (x i [q := b])`. It is `false`
on the support if and only if `hvent` holds. -/
theorem release_kickback_cancelled_iff {ι : Type} (q : Nat) (b : Bool)
    (S : Finset ι) (x : ι → (Nat → Bool)) (τ : (Nat → Bool) → Bool) :
    (∀ i ∈ S, xor (b && x i q) (τ (update (x i) q b)) = false)
      ↔ (∀ i ∈ S, τ (update (x i) q b) = (b && x i q)) := by
  constructor
  · intro h i hi
    have := h i hi
    cases hb : (b && x i q) <;> cases ht : τ (update (x i) q b) <;>
      simp [hb, ht] at this ⊢
  · intro h i hi
    rw [h i hi]
    cases (b && x i q) <;> rfl

/-! ## §5. Non-vacuity and a negative control -/

/-- Non-vacuity: `hvent` is satisfiable when the state after the release determines the flag
(`hinj`). The witness `τ` looks the flag up from that state. -/
theorem release_vent_obligation_is_satisfiable {ι : Type} (q : Nat) (b : Bool)
    (S : Finset ι) (x : ι → (Nat → Bool)) (hinj : ∀ i ∈ S, ∀ j ∈ S,
      update (x i) q b = update (x j) q b → (b && x i q) = (b && x j q)) :
    ∃ τ : (Nat → Bool) → Bool, ∀ i ∈ S, τ (update (x i) q b) = (b && x i q) := by
  classical
  refine ⟨fun g => if h : ∃ i ∈ S, update (x i) q b = g then (b && x h.choose q) else false, ?_⟩
  intro i hi
  show (if h : ∃ j ∈ S, update (x j) q b = update (x i) q b
        then (b && x h.choose q) else false) = _
  split
  · rename_i hex
    obtain ⟨hjS, hjeq⟩ := hex.choose_spec
    exact hinj _ hjS _ hi hjeq
  · rename_i hno
    exact absurd ⟨i, hi, rfl⟩ hno

/-- **Negative control: omitting the correction is not phase-clean.**  With `τ ≡ false`, on outcome
`b = true` the composite sign is `x i q`, which is `true` on every branch whose released wire was
set. -/
theorem omitting_the_vent_is_not_phase_clean (q : Nat) (x : Nat → Bool) (hx : x q = true) :
    ¬ (∀ i ∈ ({0} : Finset (Fin 1)),
        xor (true && (fun _ => x) i q) ((fun _ => false) (update ((fun _ => x) i) q true)) =
        false) := by
  intro h
  have := h 0 (by simp)
  simp [hx] at this

#verify_clean release_branch_basis
#verify_clean release_on_a_plus_eigenstate
#verify_clean release_sign_is_a_relative_phase
#verify_clean release_branch_superposition
#verify_clean release_then_correction_is_phase_clean
#verify_clean release_kickback_cancelled_iff
#verify_clean release_vent_obligation_is_satisfiable
#verify_clean omitting_the_vent_is_not_phase_clean

end FormalRV.Shor.ProgramAdapters.SignedBasis
