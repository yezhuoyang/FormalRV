import FormalRV.Arithmetic.ModMult
import FormalRV.Shor.VerifiedShor.ModMul.Gate
import FormalRV.Shor.VerifiedShor.VerifiedShorTheorem

/-!
# Verified Shor success theorems and the `VerifiedModMulFamily` interface

This module states the verified Shor success bound `probability_of_success ≥ κ/(log₂ N)⁴` for the
verified SQIR multiplier family `f_modmult_circuit_verified_bits`: at the canonical width
`canonicalBits N` (`correct`), at a data-register width the user picks (`correct_general`), and for
a user-supplied family (`correct_parametric`). It defines `VerifiedModMulFamily a N bits anc`, the
interface a verified modular multiplier implements (a family with `ModMulImpl` and well-typedness),
so that another multiplier plugs into the Shor theorem without new proofs.
-/

namespace FormalRV.Shor.VerifiedShor
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate update)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate update)

/-! ## Verified Shor success-probability theorems -/

/-- **Primary verified Shor theorem** (canonical bits).  Kernel-clean:
axioms = `[propext, Classical.choice, Quot.sound]`. -/
theorem correct
    (a r N m ainv : Nat)
    (h_setting : ShorSetting a r N m (canonicalBits N))
    (h_inv : a * ainv % N = 1) :
    FormalRV.SQIRPort.probability_of_success a r N m (canonicalBits N)
      (FormalRV.Arithmetic.sqir_modmult_rev_anc (canonicalBits N))
      (FormalRV.Arithmetic.f_modmult_circuit_verified_bits a ainv N (canonicalBits N))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ)^4 :=
  FormalRV.Arithmetic.Shor_correct_with_sqir_verified_modmult_canonical_bits
    a r N m ainv h_setting h_inv

/-- **General verified Shor theorem** — user picks the data-register
width `bits` and supplies `CircuitSizing N bits`.

**Note**: definitionally identical to `correct_general_via_interface`
applied with the canonical SQIR/Cuccaro instance — they both reduce
to `Shor_correct_with_sqir_verified_modmult_usable`.  Prefer
`correct_general_via_interface` when prototyping with a different
modular-multiplier implementation. -/
theorem correct_general
    (a r N m bits ainv : Nat)
    (h_setting : ShorSetting a r N m bits)
    (h_sizing : CircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    FormalRV.SQIRPort.probability_of_success a r N m bits
      (FormalRV.Arithmetic.sqir_modmult_rev_anc bits)
      (FormalRV.Arithmetic.f_modmult_circuit_verified_bits a ainv N bits)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ)^4 :=
  FormalRV.Arithmetic.Shor_correct_with_sqir_verified_modmult_usable
    a r N m bits ainv h_setting h_sizing h_inv

/-- **Parametric verified Shor theorem** — user supplies their own
oracle family `u` along with `ModMulImpl` and `uc_well_typed` proofs. -/
theorem correct_parametric
    (a r N m n anc : Nat) (u : Nat → FormalRV.SQIRPort.BaseUCom (n + anc))
    (h_setting : ShorSetting a r N m n)
    (h_modmul : FormalRV.SQIRPort.ModMulImpl a N n anc u)
    (h_wt : ∀ i, i < m → FormalRV.SQIRPort.uc_well_typed (u i)) :
    FormalRV.SQIRPort.probability_of_success a r N m n anc u
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ)^4 :=
  FormalRV.Arithmetic.Shor_correct_var_relaxed a r N m n anc u h_setting h_modmul h_wt

/-! ## The interface of a verified modular multiplier

The Shor success theorem `VerifiedModMulFamily.shorCorrect` depends only on the contract
`VerifiedModMulFamily`. To use another multiplier, give a term of type
`VerifiedModMulFamily a N bits anc` with its `family`, `mmi` and `wellTyped`, and apply
`shorCorrect`. The number of ancillas `anc` is a parameter of the type. The iterates are unitary
circuits (`BaseUCom`), so a multiplier that uses measurement does not fit this interface. -/

/-- **`VerifiedModMulFamily a N bits anc`**: a family of modular-multiplication circuits, one for
each QPE iterate, with the proofs that `VerifiedModMulFamily.shorCorrect` needs. -/
structure VerifiedModMulFamily (a N bits anc : Nat) where
  /-- The QPE-iterate-indexed oracle family. -/
  family : Nat → FormalRV.SQIRPort.BaseUCom (bits + anc)
  /-- `ModMulImpl` contract: each iterate `i` realises multiplication
  by `a^(2^i) mod N`. -/
  mmi : FormalRV.SQIRPort.ModMulImpl a N bits anc family
  /-- Every iterate is well-typed at total dimension `bits + anc`. -/
  wellTyped : ∀ i, FormalRV.SQIRPort.uc_well_typed (family i)

end FormalRV.Shor.VerifiedShor
