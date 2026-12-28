import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircTwoRailBridge
import FormalRV.Verifier.ProofGate

/-!
# The signed basis action of a unitary

    SignedBasisAction u σ π   ↔   ∀ f, uc_eval u * |f⟩ = (-1)^(σ f) • |π f⟩

`π` is the action on bit values, which `dSem` also records. `σ` is the sign, which `dSem` discards.
A channel theorem whose conclusion is about `pureOf dim f = |f⟩⟨f|` cannot constrain a sign, because
`(-v) (-v)ᴴ = v vᴴ` (`pureOf_is_blind_to_the_sign`, §6). A single basis state is not enough either,
since a sign on one branch is a global phase. The sign becomes observable on a superposition, which
is the subject of §4 (`sign_is_visible_on_a_superposition`, §6).

The module gives the leaves `X`, `CNOT`, `CCX` and `Z` (§2), sequential composition (§3), transport
to arbitrary superpositions (§4) and the predicate `PhaseCleanOn` (§5). `PhaseCleanOn` is the formal
analogue of "qpu.verify_clean_finish()" in Gidney 2025's reference code (`main.tex:1293`), a check
that, as the paper says at `main.tex:1295`, does not verify interference effects.

The module is unitary: it says nothing about `measure` or `cif` (see `SignedRelease` for the
measured release, per outcome) and does not mention `Circ` (see `SignedCircBridge`).
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open Matrix

set_option autoImplicit false

/-! ## §1. The definition -/

/-- The sign carried by a boolean, as a scalar. -/
@[reducible] def sgn (b : Bool) : ℂ := if b then (-1 : ℂ) else 1

/-- **A unitary acts on every computational basis vector as a sign times a basis vector.**

`π` is the bit-value action (what `dSem` records); `σ` is the sign (what `dSem` discards). -/
def SignedBasisAction {dim : Nat} (u : BaseUCom dim)
    (σ : (Nat → Bool) → Bool) (π : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∀ f : Nat → Bool, uc_eval u * f_to_vec dim f = sgn (σ f) • f_to_vec dim (π f)

theorem sgn_false : sgn false = 1 := rfl
theorem sgn_true : sgn true = -1 := rfl

/-- `sgn` turns `xor` into multiplication — the reason signs compose. -/
theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

/-! ## §2. The leaves

Each wraps a basis-action lemma in the common shape that §3 composes. -/

/-- `X` — a permutation, no sign. -/
theorem signed_X (dim n : Nat) (h : n < dim) :
    SignedBasisAction (BaseUCom.X n : BaseUCom dim)
      (fun _ => false) (fun f => update f n (!f n)) := by
  intro f
  rw [f_to_vec_X_uc_eval dim n h f]
  simp [sgn]

/-- `CNOT` — a permutation, no sign. -/
theorem signed_CNOT (dim i j : Nat) (hi : i < dim) (hj : j < dim) (hij : i ≠ j) :
    SignedBasisAction (BaseUCom.CNOT i j : BaseUCom dim)
      (fun _ => false) (fun f => update f j (xor (f j) (f i))) := by
  intro f
  rw [f_to_vec_CNOT_proved dim i j f hi hj hij]
  simp [sgn]

/-- `CCX` — a permutation, no sign. -/
theorem signed_CCX (dim a b c : Nat) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    SignedBasisAction (BaseUCom.CCX a b c : BaseUCom dim)
      (fun _ => false) (fun f => update f c (xor (f c) (f a && f b))) := by
  intro f
  rw [f_to_vec_CCX_proved dim a b c ha hb hc hab hac hbc f]
  simp [sgn]

/-- **`Z` — the identity on bit values, and a non-trivial sign.**

`π` is `id`, so the bit-value semantics `applyNat`, `denote` and `dSem` all treat this gate as
`skip`. `σ` is `fun f => f n`, which is not constantly `false`. `Z` is the gate that a deferred
phase correction emits. -/
theorem signed_Z (dim n : Nat) (h : n < dim) :
    SignedBasisAction (BaseUCom.Z n : BaseUCom dim) (fun f => f n) (fun f => f) := by
  intro f
  -- `sgn` is by definition the same `ite`, so the rewrite closes the goal outright.
  rw [f_to_vec_Z_uc_eval dim n h f]

/-! ## §3. Composition

`uc_eval (UCom.seq u₁ u₂) = uc_eval u₂ * uc_eval u₁`
(`FormalRV/Core/UnitarySem/UnitarySemantics.lean`), i.e. `u₁` runs first.  The sign of the composite
is the XOR of the two, with the second one read at the state the first one produced — this is
exactly the accumulation the paper's vent performs. -/

theorem signed_seq {dim : Nat} {u₁ u₂ : BaseUCom dim} {σ₁ σ₂ π₁ π₂}
    (h₁ : SignedBasisAction u₁ σ₁ π₁) (h₂ : SignedBasisAction u₂ σ₂ π₂) :
    SignedBasisAction (UCom.seq u₁ u₂)
      (fun f => xor (σ₁ f) (σ₂ (π₁ f))) (fun f => π₂ (π₁ f)) := by
  intro f
  show uc_eval u₂ * uc_eval u₁ * f_to_vec dim f = _
  rw [Matrix.mul_assoc, h₁ f, Matrix.mul_smul, h₂ (π₁ f), smul_smul, sgn_xor]

/-! ## §4. Transport to a superposition

§2 and §3 are one-branch statements, and a sign on one branch is a global phase.  Here the
sign becomes a relative phase: each branch of the superposition picks up its own `σ`. -/

theorem signed_superposition {dim : Nat} {ι : Type} {u : BaseUCom dim} {σ π}
    (h : SignedBasisAction u σ π) (S : Finset ι) (x : ι → (Nat → Bool)) (α : ι → ℂ) :
    uc_eval u * (∑ i ∈ S, α i • f_to_vec dim (x i))
      = ∑ i ∈ S, (sgn (σ (x i)) * α i) • f_to_vec dim (π (x i)) := by
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_smul, h (x i), smul_smul, mul_comm]

/-! ## §5. Phase cleanliness — the formal analogue of `qpu.verify_clean_finish()` -/

/-- The sign is trivial on every branch actually present in the state.

Bounded to `S` on purpose.  A `∀ f, σ f = false` version would be false for every gadget that
contains a `Z`, and is not what the algorithm needs: the paper's vent does not make the phase
trivial everywhere, it makes it trivial on the support the algorithm reaches. -/
def PhaseCleanOn {ι : Type} (σ : (Nat → Bool) → Bool) (S : Finset ι)
    (x : ι → (Nat → Bool)) : Prop :=
  ∀ i ∈ S, σ (x i) = false

/-- **A phase-clean unitary transports a superposition with its amplitudes intact**: it introduces
no relative phase. A theorem about `pureOf` cannot state this (§6). -/
theorem signed_superposition_of_phaseClean {dim : Nat} {ι : Type} {u : BaseUCom dim} {σ π}
    (h : SignedBasisAction u σ π) (S : Finset ι) (x : ι → (Nat → Bool)) (α : ι → ℂ)
    (hclean : PhaseCleanOn σ S x) :
    uc_eval u * (∑ i ∈ S, α i • f_to_vec dim (x i))
      = ∑ i ∈ S, α i • f_to_vec dim (π (x i)) := by
  rw [signed_superposition h S x α]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [hclean i hi, sgn_false, one_mul]

/-- Phase-cleanliness composes: if the first factor is clean on the support and the second is clean
on the image of that support, the composite is clean. This is the induction step for a sequence of
stages. -/
theorem phaseCleanOn_seq {ι : Type} {σ₁ σ₂ : (Nat → Bool) → Bool}
    {π₁ : (Nat → Bool) → (Nat → Bool)} (S : Finset ι) (x : ι → (Nat → Bool))
    (h₁ : PhaseCleanOn σ₁ S x) (h₂ : PhaseCleanOn σ₂ S (fun i => π₁ (x i))) :
    PhaseCleanOn (fun f => xor (σ₁ f) (σ₂ (π₁ f))) S x := by
  intro i hi
  show xor (σ₁ (x i)) (σ₂ (π₁ (x i))) = false
  rw [h₁ i hi, h₂ i hi]
  rfl

/-! ## §6. Non-vacuity witness and negative controls

The controls show that theorems about `pureOf` cannot make the statements of §4 and §5. -/

/-- Non-vacuity: the constant sign `false`, which is the sign of `X`, `CNOT` and `CCX`, is
phase-clean on every two-element support. -/
theorem phaseCleanOn_witness (x : Fin 2 → (Nat → Bool)) :
    PhaseCleanOn (fun _ => false) (Finset.univ : Finset (Fin 2)) x := by
  intro _ _; rfl

/-- …and the sign predicate is not constantly false, so `PhaseCleanOn` is not a tautology: at any
state with wire `n` set, `Z`'s sign fires. -/
theorem signed_Z_sign_is_not_always_false (n : Nat) :
    ¬ PhaseCleanOn (fun f => f n) (Finset.univ : Finset (Fin 1))
        (fun _ => fun k => decide (k = n)) := by
  intro h
  have := h 0 (Finset.mem_univ 0)
  simp at this

/-- **Negative control, part 1 — the density diagonal is blind to `σ`, always.**

For every signed action, not only for `Z`, the `pureOf` channel sees only `π`: the sign cancels
against its own conjugate in `u ρ uᴴ`. So a theorem whose conclusion has the shape
`c_eval C (pureOf dim f) = pureOf dim g` cannot constrain a phase, whatever hypotheses it has. -/
theorem pureOf_is_blind_to_the_sign {dim : Nat} {u : BaseUCom dim} {σ π}
    (h : SignedBasisAction u σ π) (f : Nat → Bool) :
    c_eval (Com.embedU u) (pureOf dim f) = pureOf dim (π f) := by
  show uc_eval u * (f_to_vec dim f * (f_to_vec dim f)ᴴ) * (uc_eval u)ᴴ = _
  have regroup : uc_eval u * (f_to_vec dim f * (f_to_vec dim f)ᴴ) * (uc_eval u)ᴴ
      = (uc_eval u * f_to_vec dim f) * (uc_eval u * f_to_vec dim f)ᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [regroup, h f, pureOf]
  cases hs : σ f
  · simp [sgn]
  · -- the sign meets its own conjugate: (-1)·(-1) = 1, and the double negation cancels
    simp [sgn]

/-- The `Z` instance, spelled out: a gate with a genuinely non-trivial sign whose channel is
nevertheless the identity on every `pureOf`. -/
theorem sign_is_invisible_to_pureOf (dim n : Nat) (h : n < dim) (f : Nat → Bool) :
    c_eval (Com.embedU (BaseUCom.Z n : BaseUCom dim)) (pureOf dim f) = pureOf dim f :=
  pureOf_is_blind_to_the_sign (signed_Z dim n h) f

/-- **Negative control, part 2 — and on a superposition it is visible.**

The same `Z`, on any two-branch superposition whose branches differ at wire `n`, maps the sum to the
difference.  Part 1 says the diagonal cannot tell this apart from the identity; this says the vector
rail can.  Together they attribute the gap to the `pureOf` conclusion shape and nothing else. -/
theorem sign_is_visible_on_a_superposition (dim n : Nat) (h : n < dim) (f0 f1 : Nat → Bool)
    (h0 : f0 n = false) (h1 : f1 n = true) :
    uc_eval (BaseUCom.Z n : BaseUCom dim) * (f_to_vec dim f0 + f_to_vec dim f1)
      = f_to_vec dim f0 - f_to_vec dim f1 := by
  rw [Matrix.mul_add, f_to_vec_Z_uc_eval dim n h, f_to_vec_Z_uc_eval dim n h, h0, h1]
  simp [sub_eq_add_neg]

#verify_clean sgn_xor
#verify_clean signed_X
#verify_clean signed_CNOT
#verify_clean signed_CCX
#verify_clean signed_Z
#verify_clean signed_seq
#verify_clean signed_superposition
#verify_clean signed_superposition_of_phaseClean
#verify_clean phaseCleanOn_witness
#verify_clean phaseCleanOn_seq
#verify_clean signed_Z_sign_is_not_always_false
#verify_clean pureOf_is_blind_to_the_sign
#verify_clean sign_is_invisible_to_pureOf
#verify_clean sign_is_visible_on_a_superposition

end FormalRV.Shor.ProgramAdapters.SignedBasis
