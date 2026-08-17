/-
  FormalRV.Descent.PPMNonVacuous — **THE FIX FOR THE `isSome`-IS-NOT-SUCCESS VACUITY.**

  ## The bug

  `Circ.toPPM?` returns an `Option PPMProg`, and every consumer in the tree unwraps it with
  `.getD []` (`Descent/Parametric.lean:98`, `Contract/Instances/CompilerIR.lean:495`, …).  Two
  DIFFERENT situations then produce the same value:

    * the lowering REFUSED the program            → `none`  → `.getD []` = `[]`
    * the lowering SUCCEEDED on a zero-trip loop  → `some []`                = `[]`

  and `[]` is a perfectly well-formed PPM program: it schedules, it serialises, and it emits a
  valid `.sysprog` listing containing no computation.  Every count taken from it is `0`, and every
  count-composition law holds of it.  So a theorem of the shape

      (Circ.toPPM? env aenv off a s c).isSome = true

  certifies NOTHING — it is satisfied by a program that compiled nothing at all.

  ⚠ THIS IS NOT HYPOTHETICAL.  `MeasuredPPMGap.rots?_forRange_vacuous_at_zero_trips` proves a
  zero-trip loop lowers to `some []` **whatever its body contains** — including bodies made
  entirely of constructs `rots?` refuses.  And measured on the shipped Gidney-2025 syntax at
  `env := []`: four of the six per-prime loops report `isSome = true`, with `gLoop1On`'s rotation
  list at **length 0**, because unbound loop bounds evaluate to `0`.

  ## The fix

  `Circ.toPPMNE?` — the same lowering, but **an empty result is a REFUSAL, not a success**.
  The point is §2's `toPPMNE?_isSome_iff_nonempty`: for this arrow, `isSome` and "compiled real
  work" are the SAME proposition, so the vacuous success theorem is no longer even statable.

  This is a conservative wrapper: §3 proves it agrees with `Circ.toPPM?` exactly whenever it
  commits.  Nothing already proved about `toPPM?` is disturbed, and `rots?` is untouched (its
  `none`-on-`H` is load-bearing for the eighteen `SoundAt` rules).
-/
import FormalRV.Descent.PPMCompile
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Descent

open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang

/-! ## §1. THE CHECKED LOWERING. -/

/-- **The PPM lowering that refuses to succeed vacuously.**  Identical to `Circ.toPPM?` except
that an EMPTY emitted program is reported as a refusal.

⚠ Read the `some [] => none` arm as the specification, not as an optimisation: it is what makes
`isSome` mean "compiled real work" instead of "did not crash". -/
def Circ.toPPMNE? (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) (c : Circ) : Option PPMProg :=
  match Circ.toPPM? env aenv off a s c with
  | some []       => none
  | some (x :: r) => some (x :: r)
  | none          => none

/-! ## §2. ★★★★★ THE FIX, AS A THEOREM — `isSome` NOW IMPLIES REAL WORK. -/

/-- ★★★★★ **THE POINT OF THIS FILE.**  For the checked arrow, "it committed" and "it emitted a
non-empty program" are the same proposition.  Contrast `Circ.toPPM?`, for which the forward
direction is FALSE (§4's negative control exhibits the counterexample). -/
theorem toPPMNE?_isSome_iff_nonempty (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) (c : Circ) :
    (Circ.toPPMNE? env aenv off a s c).isSome = true
      ↔ ∃ P : PPMProg, Circ.toPPMNE? env aenv off a s c = some P ∧ 0 < P.length := by
  unfold Circ.toPPMNE?
  cases h : Circ.toPPM? env aenv off a s c with
  | none => simp
  | some P =>
      cases P with
      | nil => simp
      | cons x r => simp

/-- The direct form a consumer wants: if the checked arrow committed to `P`, then `P` is
non-empty.  **This is the implication `toPPM?` does not have.** -/
theorem toPPMNE?_nonempty (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) (c : Circ)
    {P : PPMProg} (h : Circ.toPPMNE? env aenv off a s c = some P) : 0 < P.length := by
  unfold Circ.toPPMNE? at h
  cases hc : Circ.toPPM? env aenv off a s c with
  | none => rw [hc] at h; exact absurd h (by simp)
  | some Q =>
      cases Q with
      | nil => rw [hc] at h; exact absurd h (by simp)
      | cons x r =>
          rw [hc] at h
          have : P = x :: r := by simpa using h.symm
          subst this
          exact Nat.succ_pos _

/-! ## §3. CONSERVATIVITY — nothing already proved is disturbed.

    Whenever the checked arrow commits, it commits to exactly what `Circ.toPPM?` produced.  So
    every semantic theorem about `toPPM?` (`toPPM?_denote`) and every resource theorem
    (`toPPM?_magicT`) transfers verbatim; §3's `toPPMNE?_eq` is the transport. -/

/-- The checked arrow agrees with the unchecked one exactly when it commits. -/
theorem toPPMNE?_eq (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) (c : Circ) {P : PPMProg}
    (h : Circ.toPPMNE? env aenv off a s c = some P) :
    Circ.toPPM? env aenv off a s c = some P := by
  unfold Circ.toPPMNE? at h
  split at h
  · exact absurd h (by simp)
  · next x r heq => rw [heq]; exact h
  · exact absurd h (by simp)

/-- …and it is genuinely a RESTRICTION, not a relabelling: it commits only where `toPPM?` did. -/
theorem toPPMNE?_isSome_imp (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) (c : Circ)
    (h : (Circ.toPPMNE? env aenv off a s c).isSome = true) :
    (Circ.toPPM? env aenv off a s c).isSome = true := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 h
  rw [toPPMNE?_eq env aenv off a s c hP]
  rfl

/-! ## §4. ⚠ THE NEGATIVE CONTROL — the vacuity the fix removes, exhibited.

    A check that never rejects is not a check.  These show the two arrows genuinely DISAGREE, on
    exactly the shape that made the old `isSome` theorem worthless. -/

/-- ⚠ **THE BUG, EXHIBITED.**  A zero-trip loop over an ARBITRARY body — including a body of
`H`s, `measure`s and `call`s, none of which `rots?` can compile — is a SUCCESS for the unchecked
arrow. -/
theorem toPPM?_succeeds_on_zero_trip_loop (env : VarEnv) (aenv : ArrEnv) (off a s : Nat)
    (v : String) (e : GExpr) (b : Circ) :
    Circ.toPPM? env aenv off a s (Circ.forRange v e e b) = some [] := by
  simp [Circ.toPPM?, Circ.rots?, PauliRotation.lowerFlat]

/-- ★★★★★ **AND THE FIX REFUSES IT** — at the same arbitrary body. -/
theorem toPPMNE?_refuses_zero_trip_loop (env : VarEnv) (aenv : ArrEnv) (off a s : Nat)
    (v : String) (e : GExpr) (b : Circ) :
    Circ.toPPMNE? env aenv off a s (Circ.forRange v e e b) = none := by
  unfold Circ.toPPMNE?
  rw [toPPM?_succeeds_on_zero_trip_loop]

/-- ⚠ The same disagreement stated as an inequality, so it cannot be read as vacuous agreement:
the two arrows really do differ on this input. -/
theorem toPPMNE?_ne_toPPM?_on_zero_trip (env : VarEnv) (aenv : ArrEnv) (off a s : Nat)
    (v : String) (e : GExpr) (b : Circ) :
    Circ.toPPMNE? env aenv off a s (Circ.forRange v e e b)
      ≠ Circ.toPPM? env aenv off a s (Circ.forRange v e e b) := by
  rw [toPPMNE?_refuses_zero_trip_loop, toPPM?_succeeds_on_zero_trip_loop]
  simp

/-- ★ AND IT IS NOT MERELY RESTRICTIVE — it still accepts real work.  The vanilla-Shor modular
multiplier commits under the CHECKED arrow, so §2's guarantee is inhabited on a shipped program
and not only on toy input. -/
theorem shorArith_toPPMNE?_isSome :
    (Circ.toPPMNE? [] [] 0 40 0 (shorArith 2 3 2 2)).isSome = true := rfl

#verify_clean toPPMNE?_isSome_iff_nonempty
#verify_clean toPPMNE?_nonempty
#verify_clean toPPMNE?_eq
#verify_clean toPPMNE?_isSome_imp
#verify_clean toPPM?_succeeds_on_zero_trip_loop
#verify_clean toPPMNE?_refuses_zero_trip_loop
#verify_clean toPPMNE?_ne_toPPM?_on_zero_trip
#verify_clean shorArith_toPPMNE?_isSome

end FormalRV.Descent
