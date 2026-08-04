import FormalRV.Shor.ProgramAdapters.SignedProgramSpec

/-!
# ★★★★★★ THE VENT EQUATION, CHARACTERISED — satisfiable IFF the flag is recoverable

## The last obligation, and what it actually reduces to

`releaseVentCert` needs

    hvent : ∀ f, τ (update f j false) = (b && f j)

The release RESETS wire `j`, so `τ` is read at a state where that wire is already clear.  For the
equation to hold, `τ` must recover the PRE-release flag `f j` from a state that no longer contains
it — which is possible exactly when the flag was determined by the REST of the machine.

That is not a heuristic, it is an equivalence, and §1/§2 prove both halves:

* **sufficient** — if `f j = φ f` for some `φ` that does not read wire `j`, then `τ := b && φ ·`
  satisfies `hvent`.  The vent is CONSTRUCTED, not assumed.
* **necessary** — if two accepted states agree off wire `j` but differ at it, NO `τ` works, because
  `τ` sees the same post-release state in both cases.

⇒ the vent obligation is not an independent mystery.  It IS the property "the released wire is a
function of the rest of the machine" — concretely, "the wraparound qubit really is the borrow bit" —
which is a VALUE fact about the gadget, provable on the value rail, and which
`.recycle_design/validate_g25_vent_phase.py` already checks numerically at four configurations (it
is exactly the condition making every X-basis outcome distribution uniform).

## What this closes

The 29 measured gadgets no longer need a table formalization to be certified.  `releaseVentCert` can
be built from flag-recoverability alone (§3), so the measured class's remaining obligation is a
statement about VALUES, on a rail the repo already has.

⚠ What it does NOT close: flag-recoverability itself must still be proved per release site, and the
paper's `venting_into` table — which accumulates corrections ACROSS many lookups and discharges them
later — is a coarser mechanism than the single-cell vent treated here.  This is the per-cell case,
stated as such.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo

set_option autoImplicit false

/-! ## §1. SUFFICIENT — flag-recoverability CONSTRUCTS the vent -/

/-- `φ` does not read wire `j`, so it survives the reset. -/
def IgnoresWire (φ : (Nat → Bool) → Bool) (j : Nat) : Prop :=
  ∀ f v, φ (update f j v) = φ f

/-- **★★★★★★ THE VENT, CONSTRUCTED.**

If the released wire's value is `φ f` for some `φ` blind to that wire, then `τ := fun g => b && φ g`
satisfies the vent equation.  No table, no assumption — the correction is exhibited. -/
theorem vent_of_flagRecoverable (j : Nat) (b : Bool) (φ : (Nat → Bool) → Bool)
    (hig : IgnoresWire φ j) (P : (Nat → Bool) → Prop) (hflag : ∀ f, P f → f j = φ f) :
    ∃ τ : (Nat → Bool) → Bool, ∀ f, P f → τ (update f j false) = (b && f j) := by
  refine ⟨fun g => b && φ g, ?_⟩
  intro f hf
  show (b && φ (update f j false)) = (b && f j)
  rw [hig f false, hflag f hf]

/-- **⚠★★★★★★ THERE IS NO UNCONDITIONAL FORM — dropping `P` makes the hypotheses CONTRADICTORY.**

This module once carried `vent_of_flagRecoverable_all`, the same statement with `hflag : ∀ f, f j = φ f`.
It was vacuous, and provably so: `φ` cannot both IGNORE wire `j` and EQUAL it.  Evaluating `hflag` at
`update f j true` and at `update f j false` and pushing both through `hig` gives `φ f = true` and
`φ f = false`.

That is not a subtlety about which states are reachable — it is a contradiction at every `j` and `φ`,
so every gadget certified through the unconditional form was certified against an empty hypothesis.

⇒ `P` is structural, not a convenience.  Flag-recoverability is a statement about the states the
gadget is REACHED at; "the wraparound qubit is the borrow bit" is true of the accepted states and
false as a statement about all of `Nat → Bool`.  The paper claims only the former. -/
theorem flagRecoverable_unconditional_is_contradictory (j : Nat) (φ : (Nat → Bool) → Bool)
    (hig : IgnoresWire φ j) (hflag : ∀ f, f j = φ f) : False := by
  have h₁ := hflag (update (fun _ => false) j true)
  have h₀ := hflag (update (fun _ => false) j false)
  rw [hig (fun _ => false) true] at h₁
  rw [hig (fun _ => false) false] at h₀
  simp [update] at h₁ h₀
  exact absurd (h₀.symm.trans h₁) (by simp)

/-! ## §2. NECESSARY — without recoverability NO vent exists -/

/-- **★★★★★★ THE CONVERSE.**

If two states agree off wire `j` but differ at it, no `τ` can satisfy the vent equation for both:
after the reset `τ` sees literally the same state, yet is required to return different values.

⇒ flag-recoverability is not merely sufficient, it is FORCED. -/
theorem vent_forces_flagRecoverable (j : Nat) (τ : (Nat → Bool) → Bool) (f f' : Nat → Bool)
    (hagree : ∀ q, q ≠ j → f q = f' q)
    (h : τ (update f j false) = (true && f j))
    (h' : τ (update f' j false) = (true && f' j)) : f j = f' j := by
  have hupd : update f j false = update f' j false := by
    funext q
    by_cases hq : q = j
    · simp [update, hq]
    · simp [update, hq, hagree q hq]
  rw [hupd] at h
  simpa using h.symm.trans h'

/-! ## §3. ★★★★★ THE MEASURED CLASS, CERTIFIED FROM A VALUE PROPERTY

`releaseVentCert` built from flag-recoverability: no table formalization required. -/

/-- **★★★★★★ A RELEASE CELL IS CERTIFIED BY FLAG-RECOVERABILITY ALONE.**

The only input is a `φ`, blind to the released wire, that computes the flag — i.e. "the wraparound
qubit really is the borrow bit".  Everything else is constructed. -/
def releaseVentCert_of_flag (j : Nat) (b : Bool) (P : (Nat → Bool) → Prop)
    (φ : (Nat → Bool) → Bool) (hig : IgnoresWire φ j) (hflag : ∀ f, P f → f j = φ f) : GadgetCert :=
  releaseVentCert j b P (fun g => b && φ g) (by
    intro f hf
    show (b && φ (update f j false)) = (b && f j)
    rw [hig f false, hflag f hf])

/-- The certificate accepts exactly the reached states — and, unlike a bare release, `P` MAY contain
states whose released wire is set.  That is the whole content of the repair, so it is stated. -/
theorem releaseVentCert_of_flag_pre (j : Nat) (b : Bool) (P : (Nat → Bool) → Prop)
    (φ : (Nat → Bool) → Bool) (hig : IgnoresWire φ j) (hflag : ∀ f, P f → f j = φ f)
    (f : Nat → Bool) (hf : P f) : (releaseVentCert_of_flag j b P φ hig hflag).Pre f := hf

/-! ## §4. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- NON-VACUITY: a genuine instance — the flag at wire `1` equals the data at wire `0`, which is the
shape of every borrow bit in the paper (a function of the data, stored on its own wire). -/
def flagFromWireZero : (Nat → Bool) → Bool := fun f => f 0

theorem flagFromWireZero_ignores_one : IgnoresWire flagFromWireZero 1 := by
  intro f v
  simp [flagFromWireZero, update]

/-- …and on the states where wire `1` mirrors wire `0`, it recovers the flag, so §1 applies. -/
theorem flagFromWireZero_recovers (f : Nat → Bool) (h : f 1 = f 0) :
    f 1 = flagFromWireZero f := h

/-- The accepted set for that witness: wire `1` mirrors wire `0`. -/
def mirrorsWireZero : (Nat → Bool) → Prop := fun f => f 1 = f 0

/-- **★★★★★ THE WITNESS, JOINTLY SATISFIABLE — and it accepts a SET wire.**

All three of `releaseVentCert_of_flag`'s inputs hold together at `j = 1`, `φ = ·0`, `P = mirrors`,
AND the accepted set contains a state whose released wire is `true`.  Both halves matter:

* without joint satisfiability the constructor is the vacuous one this module just refuted;
* without a set wire in `P` we would be back at `release_alone_forces_degenerate_Pre`, certifying a
  release only on the states it is not for.

The earlier witness proved the two facts SEPARATELY and never checked them against the constructor's
actual hypotheses — which is precisely how the unsatisfiable form survived. -/
theorem ventWitness_is_jointly_satisfiable :
    IgnoresWire flagFromWireZero 1
      ∧ (∀ f, mirrorsWireZero f → f 1 = flagFromWireZero f)
      ∧ (∃ f, mirrorsWireZero f ∧ f 1 = true) := by
  refine ⟨flagFromWireZero_ignores_one, fun f h => h, ⟨fun _ => true, rfl, rfl⟩⟩

/-- …so the certificate itself exists at that witness. -/
def ventWitnessCert : GadgetCert :=
  releaseVentCert_of_flag 1 true mirrorsWireZero flagFromWireZero
    flagFromWireZero_ignores_one (fun f h => h)

/-- …and it accepts the set-wire state, which a bare release could not. -/
theorem ventWitnessCert_accepts_set_wire : ventWitnessCert.Pre (fun _ => true) := rfl

/-- **★ THE HYPOTHESIS `IgnoresWire` IS LOAD-BEARING** — a `φ` that READS the released wire cannot
survive the reset: after `update f j false` it returns the reset value, not the flag. -/
theorem ignoresWire_is_load_bearing (j : Nat) (f : Nat → Bool) (hf : f j = true) :
    (fun g : Nat → Bool => g j) (update f j false) ≠ (fun g : Nat → Bool => g j) f := by
  simp [update, hf]

/-- **★ THE CONVERSE IS NOT VACUOUS** — two states differing only at the released wire genuinely
exist, so §2 rules out a real possibility rather than an empty one. -/
theorem vent_counterexample_pair_exists (j : Nat) :
    (∀ q, q ≠ j → (update (fun _ => false) j true) q = (fun _ => false) q)
      ∧ (update (fun _ => false) j true) j ≠ (fun _ : Nat => false) j := by
  constructor
  · intro q hq; simp [update, hq]
  · simp [update]

#verify_clean vent_of_flagRecoverable
#verify_clean flagRecoverable_unconditional_is_contradictory
#verify_clean vent_forces_flagRecoverable
#verify_clean releaseVentCert_of_flag_pre
#verify_clean flagFromWireZero_ignores_one
#verify_clean flagFromWireZero_recovers
#verify_clean ventWitness_is_jointly_satisfiable
#verify_clean ventWitnessCert_accepts_set_wire
#verify_clean ignoresWire_is_load_bearing
#verify_clean vent_counterexample_pair_exists

end FormalRV.Shor.ProgramAdapters.SignedBasis
