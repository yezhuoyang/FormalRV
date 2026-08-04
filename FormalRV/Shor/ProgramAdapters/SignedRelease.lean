import FormalRV.Shor.ProgramAdapters.SignedBasisAction
import FormalRV.Core.GateDecompositions

/-!
# ★★★★★★ THE MEASURED X-BASIS RELEASE, PER OUTCOME — where the paper's phase kickback comes from

`SignedBasisAction.lean` is unitary.  Gidney's `mx_rz` / `del_measure_x` are MEASUREMENTS, and they
are the source of every phase correction the paper defers into a vent.  This module states what one
of those releases does, exactly, on an arbitrary superposition.

## The cell

`Circ.mz q` is `measure q q ⨾ cif q (X q)` — a Z-basis measure-and-reset.  Gidney's release is that
cell preceded by a Hadamard (`GidneyPrograms.lean`'s `mxDescending` body is `H ⨾ mz`), i.e. an
**X-basis** measure-and-reset.  Under `c_eval` the whole cell is the CPTP sum over outcomes
(`DensitySem.lean:36`, the `Com.meas` arm); this module gives the individual outcome BRANCH, which
is where a sign can live.

## What is proved here

    proj q dim b * (uc_eval (H q) * |f⟩)  =  (√2/2) · (-1)^(b ∧ f q) • |f[q := b]|

so on outcome `b` the release
  * forces wire `q` to `b` — the "reset" half, which `dSem` already records; and
  * multiplies the branch by `(-1)^(b ∧ f q)` — the kickback, which `dSem` DISCARDS.

`release_branch_superposition` transports that across a superposition by linearity, and this is
where the kickback becomes a RELATIVE phase: the branches with `f q = true` are negated and the
others are not, so the state is genuinely changed whenever the outcome is `b = true`.

## ⚠ WHAT IS NOT PROVED HERE, AND MUST NOT BE ASSUMED

1. **That the vent table equals this sign function.**  The paper's `venting_into(V)` records
   `V[a] ^= parity(m & T[a])` and later discharges it with `qpu.z(V[Q_addr])`.  That the recorded
   table IS the kickback of the release that produced it is a PROOF OBLIGATION about the frozen
   program's table arithmetic, not something to be posited.  §4 states the cancellation shape and
   isolates exactly that obligation as a hypothesis of the *lemma*, so it cannot be smuggled.
2. **That the released wire is a function of the rest of the machine.**  Nothing here needs it —
   §3 is pure linearity.  But it is what makes `f ↦ f[q := b]` injective on the support, hence what
   rules out two branches colliding and interfering.  It is a property of the circuit at that point
   (concretely: "the wraparound qubit really is the borrow bit"), and it must be proved for each
   release site.  `.recycle_design/validate_g25_vent_phase.py` checks the consequence exactly — the
   outcome distribution of every measurement is uniform to machine precision at four
   configurations, which holds iff the measured register is such a function — but numerics are
   evidence, not proof.
3. Anything about `Circ`.  Nothing below mentions it.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open Matrix

set_option autoImplicit false

/-! ## §1. THE AMPLITUDE OF A RELEASE BRANCH -/

/-- The per-branch scale of an X-basis measurement: `|±⟩` overlap. -/
noncomputable def relAmp : ℂ := (Real.sqrt 2 / 2 : ℂ)

/-- **★★★★★★ THE RELEASE BRANCH, ON ONE BASIS STATE.**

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

/-! ## §2. THE SIGN IS REAL — two statements, and the difference between them matters

⚠ A first attempt here took the two branches to be `f[q:=0]` and `f[q:=1]` — the same state apart
from the released wire — and claimed the release "maps their sum to their difference".  It does
not: that input is a `|+⟩` EIGENSTATE on wire `q`, the two images coincide, and the `b = true`
amplitude is exactly ZERO.  That is `release_on_a_plus_eigenstate` below, and it is a sanity check
on §1, not a demonstration of a sign.

To exhibit a sign you need the released wire ENTANGLED with the rest: two branches whose remaining
wires differ AND whose released wire differs.  Then the images are distinct basis states and the
sign survives as a genuine RELATIVE phase.  That is exactly the situation in the paper — the
released wire is a borrow/wraparound flag computed from the data. -/

/-- SANITY CHECK on §1: on a `|+⟩` eigenstate of the released wire, the `b = true` branch has zero
amplitude.  Nothing about phases; this pins that §1's two signs really do cancel where they must. -/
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

/-- **★★★★★ THE SIGN AS A RELATIVE PHASE.**  Two branches whose released wire is ENTANGLED with the
rest: `y0` has it clear, `y1` has it set, and they differ elsewhere too.  On outcome `b = true` the
release negates the second branch and not the first, and the two images are distinct basis states —
so this is a relative phase, not a global one, and it is exactly what the vent must cancel. -/
theorem release_sign_is_a_relative_phase (dim q : Nat) (hq : q < dim) (y0 y1 : Nat → Bool)
    (h0 : y0 q = false) (h1 : y1 q = true) :
    proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim)
        * (f_to_vec dim y0 + f_to_vec dim y1))
      = relAmp • f_to_vec dim (update y0 q true) - relAmp • f_to_vec dim (update y1 q true) := by
  rw [Matrix.mul_add, Matrix.mul_add, release_branch_basis dim q hq true,
    release_branch_basis dim q hq true, h0, h1]
  simp [sgn, sub_eq_add_neg]

/-! ## §3. TRANSPORT TO A SUPERPOSITION — pure linearity, no hypothesis

This is the statement the vent has to cancel.  Each branch picks up its OWN `(-1)^(b ∧ x i q)`, so
on outcome `b = true` the release introduces a genuine RELATIVE phase between the branches whose
released wire was set and those whose was not. -/

theorem release_branch_superposition {ι : Type} (dim q : Nat) (hq : q < dim) (b : Bool)
    (S : Finset ι) (x : ι → (Nat → Bool)) (α : ι → ℂ) :
    proj q dim b * (uc_eval (BaseUCom.H q : BaseUCom dim)
        * (∑ i ∈ S, α i • f_to_vec dim (x i)))
      = ∑ i ∈ S, (sgn (b && x i q) * relAmp * α i) • f_to_vec dim (update (x i) q b) := by
  rw [Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_smul, Matrix.mul_smul, release_branch_basis dim q hq b, smul_smul, mul_comm]

/-! ## §4. ★★★★★ THE CANCELLATION SHAPE — and the obligation it isolates

The paper's vent discharge is a phase lookup, `qpu.z(V[Q_addr])`, applied at some later point.  By
`SignedBasisAction.signed_seq` a later diagonal correction with sign `τ` composes by XOR.  So the
release-then-correct composite is phase-clean on the support **exactly when `τ` agrees with the
release's kickback there**.

⚠ Read the hypothesis `hvent` carefully.  It is NOT a licence to assume the vent works — it is the
obligation, isolated.  Discharging it for the frozen program means proving that the table
`V[a] ^= parity(m & T[a])` built by `venting_into` really does evaluate, at the address the
discharge reads, to the flag of the release that wrote it.  That is table arithmetic about
`Gidney2025Direct`, and it is the next increment. -/

theorem release_then_correction_is_phase_clean {ι : Type} (q : Nat) (b : Bool)
    (S : Finset ι) (x : ι → (Nat → Bool)) (τ : (Nat → Bool) → Bool)
    (hvent : ∀ i ∈ S, τ (update (x i) q b) = (b && x i q)) :
    ∀ i ∈ S, xor (b && x i q) (τ (update (x i) q b)) = false := by
  intro i hi
  rw [hvent i hi]
  cases (b && x i q) <;> rfl

/-- The content of §4 without the trivial-looking `xor` collapse: the composite sign of
`release ⨾ correction` is `(b ∧ x i q) ⊕ τ (x i [q := b])`, and `hvent` is precisely what makes it
`false`.  Stated separately so the obligation is visible in the statement rather than hidden in a
definitional unfolding. -/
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

/-! ## §5. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- NON-VACUITY: the `hvent` obligation is satisfiable — take `τ` to be the flag read back off the
released wire's SOURCE.  (This witness is a function of the branch, which is why the real discharge
must be a lookup on an address that determines the branch.) -/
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

/-- **★ ATTRIBUTABLE NEGATIVE CONTROL — the obligation is NOT vacuous.**

If the correction is simply omitted (`τ ≡ false`) then on outcome `b = true` the composite sign is
`x i q`, which is not `false` on any branch whose released wire was set.  So `hvent` really is
carrying weight: drop it and phase-cleanliness fails. -/
theorem omitting_the_vent_is_not_phase_clean (q : Nat) (x : Nat → Bool) (hx : x q = true) :
    ¬ (∀ i ∈ ({0} : Finset (Fin 1)),
        xor (true && (fun _ => x) i q) ((fun _ => false) (update ((fun _ => x) i) q true)) = false) := by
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
