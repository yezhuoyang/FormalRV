import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.Verifier.ProofGate

/-!
# Composition of parsed rows with discarded measurement records

This module composes parsed ket rows while retaining arbitrary discarded measurement records. The
invariant uses the shared `forgetRest` (`forgetRest_append`); a later command need only preserve
equality of the retained output, and its full output may retain earlier records. The main results are
`Triple.of_marginal_row`, `Triple.marginal_range`, `PreparedAt.marginal_step` and
`PreparedAt.block_of_full_input`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open Matrix

/-- Reset-list concatenation is composition of the existing reset commands. -/
theorem forgetRest_append (dim : Nat) (xs ys : List Nat) (ρ : DensityMat dim) :
    forgetRest dim (xs ++ ys) ρ = forgetRest dim ys (forgetRest dim xs ρ) := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons x xs ih => exact ih (c_eval (resetAt dim x) ρ)

/-- An exact prepared row applies to an arbitrary input with the same retained state.
The frame premise concerns the retained output, not equality of entire output matrices. -/
theorem Triple.of_marginal_row {dim : Nat} (C : BaseCom dim) (before after : List Nat)
    (input output : DensityMat dim)
    (hframe : ∀ ρ, forgetRest dim after (c_eval C ρ) =
      forgetRest dim after (c_eval C (forgetRest dim before ρ)))
    (hrow : forgetRest dim after (c_eval C input) = forgetRest dim after output) :
    Triple (fun ρ ↦ forgetRest dim before ρ = forgetRest dim before input) C
      (fun ρ ↦ forgetRest dim after ρ = forgetRest dim after output) := by
  intro ρ hρ
  calc
    forgetRest dim after (c_eval C ρ) =
        forgetRest dim after (c_eval C (forgetRest dim before ρ)) := hframe ρ
    _ = forgetRest dim after (c_eval C (forgetRest dim before input)) := by rw [hρ]
    _ = forgetRest dim after (c_eval C input) := (hframe input).symm
    _ = forgetRest dim after output := hrow

/-- Canonical loop induction on retained states; no exact distribution on old records
is required. Each iteration's row and each frame obligation remain explicit. -/
theorem Triple.marginal_range {dim : Nat} (cell : Nat → BaseCom dim)
    (discard : Nat → List Nat) (state : Nat → DensityMat dim) (n : Nat)
    (hframe : ∀ k, k < n → ∀ ρ,
      forgetRest dim (discard (k + 1)) (c_eval (cell k) ρ) =
        forgetRest dim (discard (k + 1)) (c_eval (cell k) (forgetRest dim (discard k) ρ)))
    (hrow : ∀ k, k < n →
      forgetRest dim (discard (k + 1)) (c_eval (cell k) (state k)) =
        forgetRest dim (discard (k + 1)) (state (k + 1))) :
    Triple (fun ρ ↦ forgetRest dim (discard 0) ρ = forgetRest dim (discard 0) (state 0))
      ((List.range n).foldl (fun C k ↦ Com.useq C (cell k)) Com.cskip)
      (fun ρ ↦ forgetRest dim (discard n) ρ = forgetRest dim (discard n) (state n)) :=
  Triple.range cell (fun k ρ ↦ forgetRest dim (discard k) ρ =
    forgetRest dim (discard k) (state k)) n
      (fun k hk ↦ Triple.of_marginal_row (cell k) _ _ _ _ (hframe k hk) (hrow k hk))

/-- Consume a parsed prepared ket row. The input and output are its actual assertions,
and the accumulated discard list extends precisely the wires its postcondition omits. -/
theorem PreparedAt.marginal_step {dim : Nat} (b : SpecBlock) (de : DefEnv) (fuel : Nat)
    (c : Ctx) (C : BaseCom dim) (pre post : Assertion) (before older : List Nat)
    (hpre : b.assumes = some pre) (hpost : b.ensures = some post)
    (hket : Assertion.asWriter post = none)
    (hframe : ∀ ρ,
      forgetRest dim (restWires dim (Ket.wires de fuel c post.ket) ++ older) (c_eval C ρ) =
        forgetRest dim (restWires dim (Ket.wires de fuel c post.ket) ++ older)
          (c_eval C (forgetRest dim before ρ)))
    (hrow : PreparedAt b de fuel c dim C) :
    Triple (fun ρ ↦ forgetRest dim before ρ =
        forgetRest dim before (PreparedState de fuel c dim pre)) C
      (fun ρ ↦ forgetRest dim (restWires dim (Ket.wires de fuel c post.ket) ++ older) ρ =
        forgetRest dim (restWires dim (Ket.wires de fuel c post.ket) ++ older)
          (PreparedState de fuel c dim post)) := by
  apply Triple.of_marginal_row C before _ _ _ hframe
  have h := hrow (PreparedState de fuel c dim pre) ⟨pre, hpre, rfl⟩
  simp only [postHolds, hpre, hpost, hket] at h
  change forgetRest dim (restWires dim (Ket.wires de fuel c post.ket)) _ =
    forgetRest dim (restWires dim (Ket.wires de fuel c post.ket))
      (PreparedState de fuel c dim post) at h
  simpa only [forgetRest_append] using! congrArg (forgetRest dim older) h

/-- A prepared row is a universal assertion triple when its coherent input names every
physical wire. Full coverage is essential: a local prepared row fixes unnamed spectators
to zero and cannot be promoted by this rule. -/
theorem PreparedAt.block_of_full_input {dim : Nat} (b : SpecBlock) (de : DefEnv)
    (fuel : Nat) (c : Ctx) (C : BaseCom dim) (pre : Assertion)
    (hpre : b.assumes = some pre) (hket : Assertion.asWriter pre = none)
    (hfull : restWires dim (Ket.wires de fuel c pre.ket) = [])
    (hrow : PreparedAt b de fuel c dim C) : BlockAt b de fuel c dim C := by
  intro ρ hρ
  have hin : satisfiesKetStab de fuel c dim pre.ket ρ := by
    simpa only [AssertionHolds, postHolds, hpre, hket] using! hρ
  have heq := (satisfiesKetStab_eq_full de fuel c dim pre.ket ρ hfull).mp hin
  have hout := hrow ρ ⟨pre, hpre, heq⟩
  cases he : b.ensures <;>
    simpa only [AssertionHolds, postHolds, hpre, he] using! hout

#verify_clean PreparedAt.block_of_full_input
#verify_clean forgetRest_append
#verify_clean Triple.of_marginal_row
#verify_clean Triple.marginal_range
#verify_clean PreparedAt.marginal_step

end FormalRV.QParamSpec.Hoare
