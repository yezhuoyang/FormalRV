/-
  FormalRV.QEC.Kernel.Phases
  ──────────────────────────
  **SEMANTIC LAYER, STEP 4 — SIGNS, AND WHY THE UPDATE IS WELL DEFINED.**

  `StabUpdate` proved that after measuring `P` every generator commutes with `P`.  It said nothing
  about SIGNS, and without them the update is not obviously well defined at all: a stabilizer
  generator must be HERMITIAN, i.e. carry a phase of `±1`, and a product of Paulis can perfectly
  well carry `±i`.

      X · Y = +i Z

  If the update ever formed such a product it would leave the stabilizer formalism.  This module
  shows it cannot, and the reason is exactly the property `StabUpdate` already tracks:

      isReal_mulPhase :  the product of two operators has a REAL phase  ⟺  they COMMUTE

  Stabilizer generators pairwise commute, so every product the update forms is Hermitian.  That is
  the well-definedness argument, and it is a theorem rather than a remark.

  ## ⚠ WHAT THIS DOES AND DOES NOT GIVE

  * It gives that phases stay in `{+1, −1}`, so signed generators are closed under the update.
  * It does NOT give the measurement OUTCOME.  Which of `±1` occurs is Born-rule content and needs a
    state, not an operator algebra.  Deterministic outcomes (`P` already in the group) are decidable
    from the sign data; random ones are not, and nothing here pretends otherwise.
  * The Heisenberg CONJUGATION relations of a gate built from several merges (`X̄_c ↦ X̄_cX̄_t` and so
    on) are NOT here.  They need the stabilizer-flow formalism, which this repository already has in
    `QEC/LatticeSurgery/LaSre.lean` and `Gidney21/ScheduleFlowSoundness.lean`; connecting to it is a
    separate piece of work and is not started.
-/
import FormalRV.QEC.Kernel.StabUpdate
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.Phases

open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.StabUpdate
open FormalRV.Framework.PauliSem

/-! ## §1. Real phases. -/

/-- A phase is REAL when it is `±1` — the only phases a Hermitian operator may carry. -/
def isReal : Phase → Bool
  | .plus => true
  | .minus => true
  | .plus_i => false
  | .minus_i => false

/-- The accumulated phase of a positionwise product. -/
def mulPhase : List Pauli → List Pauli → Phase
  | [], _ => .plus
  | _, [] => .plus
  | a :: as, b :: bs => Phase.mul (Pauli.mul a b).1 (mulPhase as bs)

/-! ## §2. ★ THE TWO ATOMS.

Both are finite checks — `Pauli` has four elements and `Phase` four — so exhaustion is the right
tool and binds no parameter. -/

/-- **★ AT ONE SITE: COMMUTING GIVES A REAL PHASE, ANTICOMMUTING AN IMAGINARY ONE.**  This is the
whole reason the equivalence in §3 holds. -/
theorem site_phase_real_iff_commutes (a b : Pauli) :
    isReal (Pauli.mul a b).1 = Pauli.commutes a b := by
  cases a <;> cases b <;> rfl

/-- **★ REALITY IS MULTIPLICATIVE.**  Real·real and imaginary·imaginary are real; a mixed product is
imaginary.  (`i · i = −1` is why the second case is real, and it is what makes an EVEN number of
anticommuting sites give a Hermitian product.) -/
theorem isReal_phase_mul (x y : Phase) :
    isReal (Phase.mul x y) = (isReal x == isReal y) := by
  cases x <;> cases y <;> rfl

/-! ## §3. ★★ THE LIFTING — a product is Hermitian exactly when the factors commute. -/

/-- **★★ THE PRODUCT'S PHASE IS REAL IFF THE OPERATORS COMMUTE.**  At every length.  This is the
well-definedness theorem: it says the stabilizer formalism is closed under exactly the products the
update forms, and closed under no others. -/
theorem isReal_mulPhase : ∀ (p q : List Pauli), p.length = q.length →
    isReal (mulPhase p q) = !antiPar p q
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      have hlen : as.length = bs.length := by simpa using h
      have ih := isReal_mulPhase as bs hlen
      simp only [mulPhase, antiPar, isReal_phase_mul, ih, site_phase_real_iff_commutes]
      cases Pauli.commutes a b <;> cases antiPar as bs <;> rfl

/-- **★ SO THE UPDATE'S PRODUCTS ARE HERMITIAN.**  In `measureUpdate` a clashing generator `h` is
replaced by `h · g`.  Stabilizer generators pairwise commute, so that product carries a real phase
and is a legitimate generator — the update never leaves the formalism. -/
theorem update_product_is_hermitian (h g : List Pauli) (hl : h.length = g.length)
    (hcomm : antiPar h g = false) : isReal (mulPhase h g) = true := by
  rw [isReal_mulPhase h g hl, hcomm]; rfl

/-- **★ AND THE CONVERSE BITES.**  Multiplying two ANTICOMMUTING operators gives an imaginary phase
— not a stabilizer generator.  Without the pairwise-commuting hypothesis the update would be
ill-defined, so the hypothesis is load-bearing rather than decorative. -/
theorem anticommuting_product_is_not_hermitian (h g : List Pauli) (hl : h.length = g.length)
    (hanti : antiPar h g = true) : isReal (mulPhase h g) = false := by
  rw [isReal_mulPhase h g hl, hanti]; rfl

/-! ## §4. ★ SIGNED GENERATORS.

With §3 in hand a generator can carry its sign, and the update stays inside the type. -/

/-- A signed Pauli operator: `neg = true` means `−P`.  Only `±1` is representable, which is exactly
what §3 licenses. -/
structure SPauli where
  neg : Bool
  ops : List Pauli
  deriving DecidableEq, Repr

/-- The sign of a real phase. -/
def phaseNeg : Phase → Bool
  | .minus => true
  | _ => false

/-- Product of two signed operators.  Sound only when the bodies commute (§3); the caller carries
that obligation, and `smul_wellDefined` states it. -/
def smul (x y : SPauli) : SPauli :=
  ⟨xor (xor x.neg y.neg) (phaseNeg (mulPhase x.ops y.ops)), mulOps x.ops y.ops⟩

/-- **★ THE PRODUCT STAYS A SIGNED PAULI** when the bodies commute — its phase was real, so the sign
bit captures it exactly and nothing is lost. -/
theorem smul_wellDefined (x y : SPauli) (hl : x.ops.length = y.ops.length)
    (hcomm : antiPar x.ops y.ops = false) :
    isReal (mulPhase x.ops y.ops) = true ∧ (smul x y).ops = mulOps x.ops y.ops :=
  ⟨update_product_is_hermitian x.ops y.ops hl hcomm, rfl⟩

/-- Multiplication preserves the operator length, so a generator set stays uniform. -/
theorem smul_length (x y : SPauli) (hl : x.ops.length = y.ops.length) :
    (smul x y).ops.length = x.ops.length :=
  mulOps_length x.ops y.ops hl

/-! ## §5. ★ PAPER INSTANCES. -/

/-- The two clashing CNOT generators from `StabUpdate`, as signed operators. -/
def sXa : SPauli := ⟨false, gXa⟩
def sXaXt : SPauli := ⟨false, gXaXt⟩

/-- **★ THEY COMMUTE, SO THEIR PRODUCT IS HERMITIAN.**  Both are `X`-type and overlap only where
both carry `X`.  This is the CNOT update's product, and it is a legitimate generator. -/
theorem cnot_generators_commute_and_product_is_hermitian :
    antiPar gXa gXaXt = false
      ∧ isReal (mulPhase gXa gXaXt) = true := by
  refine ⟨by decide, ?_⟩
  exact update_product_is_hermitian gXa gXaXt (by decide) (by decide)

/-- **★ AND THE SIGNED PRODUCT IS `+X̄_tgt`** — positive sign, ancilla factor cancelled. -/
theorem cnot_signed_product :
    smul sXa sXaXt = ⟨false, [Pauli.I, Pauli.I, Pauli.X]⟩ := by decide

/-- **★ THE SEPARATING CASE.**  `Z̄_cZ̄_anc` and `X̄_anc` ANTICOMMUTE, and their product is NOT
Hermitian — `Z · X = +i Y` at the ancilla.  A rule that multiplied clashing generators together
would produce this, which is why the update multiplies only into the commuting ones. -/
theorem cnot_anticommuting_product_is_imaginary :
    antiPar zzP gXa = true
      ∧ isReal (mulPhase zzP gXa) = false := by
  refine ⟨by decide, ?_⟩
  exact anticommuting_product_is_not_hermitian zzP gXa (by decide) (by decide)

/-- ...and the offending phase really is `+i`, exhibited. -/
theorem cnot_offending_phase : mulPhase zzP gXa = Phase.plus_i := by decide

/-- **★ THE π/8 BRANCHES**, likewise: `Z̄` and `X̄` on the magic patch anticommute, so their product
is imaginary and neither branch's operator can be absorbed into the other. -/
theorem pi8_branches_product_is_imaginary :
    isReal (mulPhase [Pauli.Z] [Pauli.X]) = false := by decide

/-- **★ A COMMUTING PAIR ON THE SAME SUPPORT IS STILL HERMITIAN** — `Z̄Z̄` and `X̄X̄` anticommute at
two sites, so the two `i`s multiply to `−1` and the product is real with a MINUS sign.  This is the
case that would be missed by a rule tracking only "is there an overlap". -/
theorem zz_xx_product_is_real_and_negative :
    antiPar [Pauli.Z, Pauli.Z] [Pauli.X, Pauli.X] = false
      ∧ isReal (mulPhase [Pauli.Z, Pauli.Z] [Pauli.X, Pauli.X]) = true
      ∧ mulPhase [Pauli.Z, Pauli.Z] [Pauli.X, Pauli.X] = Phase.minus := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §6. THE GATE. -/

#verify_clean site_phase_real_iff_commutes
#verify_clean isReal_phase_mul
#verify_clean isReal_mulPhase
#verify_clean update_product_is_hermitian
#verify_clean anticommuting_product_is_not_hermitian
#verify_clean smul_wellDefined
#verify_clean smul_length
#verify_clean cnot_generators_commute_and_product_is_hermitian
#verify_clean cnot_signed_product
#verify_clean cnot_anticommuting_product_is_imaginary
#verify_clean cnot_offending_phase
#verify_clean pi8_branches_product_is_imaginary
#verify_clean zz_xx_product_is_real_and_negative

end FormalRV.QEC.Kernel.Phases
