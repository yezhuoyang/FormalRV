/-
  FormalRV.Arithmetic.AdderContract
  ─────────────────────────────────
  THE SECOND GADGET on the generic contract layer — and the evidence that the
  layer is reusable rather than a rewrite of one pilot.

  `FormalRV/Arithmetic/Adder.lean` defines `Adder`: an interface with SEVEN
  proof fields bundled into one structure (`sumCorrect`, `addendRestored`,
  `ancRestored`, `frame`, `wellTyped`, plus the layout side conditions).  It is
  exactly the shape the micro-contract layer exists to unbundle — a consumer
  that needs only the frame condition must today import, and rebuild behind, the
  whole bundle including its correctness proof.

  This module derives the SEPARATE certificates from that bundle, once, for
  every `Adder` backend at once (`cuccaroAdder`, `gidneyAdder`, and any future
  one).  **`Adder.lean` is not edited** — it is on the R9 high-fan-in freeze
  allowlist at 47.3 % reverse closure (`ARCHITECTURE.md` §4), so the obligations
  land in this new leaf module, which is what R9 requires.

  ## Why this gadget is the right second instance

  It differs from the Phase-1B pilot on every axis the generic layer
  parameterises, so a vocabulary that fits both is not fitted to either:

  | | controlled mod-add (pilot) | adder (here) |
  |---|---|---|
  | call site | `(x, controlIdx, control)` | `(n, q, f)` — the STATE is part of the configuration |
  | entry state | ENCODED from the datum | supplied by the caller, arbitrary |
  | precondition | five sizing/placement conditions | one workspace invariant, `ancClean` |
  | width | a function of `bits` alone | a function of the base offset AND the width |
  | workspace | a finite wire set | addend register **plus an INFINITE frame** |
  | restoration | wires read `0` | an abstract state predicate, `ancClean` |

  ## The finding this instance produced

  Two of those rows did not fit the vocabulary as the pilot left it, and both
  were generalised rather than worked around:

  * **The frame condition is `RestoresBorrowed`.**  "Every wire outside
    `[q, q + span n)` is untouched" is borrowed-workspace restoration over an
    infinite index set.  It could not be said with list-valued roles, which is
    why `WorkspaceRoles` takes PREDICATES.  Every gadget in this repo restates
    a frame condition by hand; they are all this one obligation.
  * **`ancClean` is not a reading.**  `Adder.ancRestored` says an abstract state
    predicate is re-established, not that some wire reads `0`.  That is
    `PreservesInvariant`, of which `ReturnsZero` is the special case
    (`Contract.returnsZero_iff_preservesInvariant`).

  Neither generalisation was visible from the pilot alone.  That is the point of
  building the second instance before declaring the abstraction finished.
-/
import FormalRV.Arithmetic.Adder
import FormalRV.Contract.Instances.GateIR

namespace FormalRV.Arithmetic.AdderContract

open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Contract

/-! ## §1. The instantiation -/

/-- **`AddSite`** — one invocation of an adder: the register width, the base
offset of the block, and the entry wire state.

The state belongs in the configuration here (and did not for the pilot) because
`Adder` is specified over an ARBITRARY input state satisfying `ancClean`, not
over an encoding of one datum. -/
structure AddSite where
  /-- Register width. -/
  n : Nat
  /-- Base offset of the adder block. -/
  q : Nat
  /-- The caller's entry wire state. -/
  f : Nat → Bool

/-- The interpretation: the `Gate` IR acting on the site's own entry state.
Independent of which adder backend is used — the IR and the entry state are the
same for all of them, which is precisely why `Interp` is a separate parameter
from the implementation. -/
def interp : Interp AddSite Gate (Nat → Bool) := GateIR.interp AddSite.f

variable (A : Adder)

/-- The implementation. -/
def impl : AddSite → Gate := fun c => A.circuit c.n c.q

/-- The precondition: the adder's workspace invariant holds on entry. -/
def Pre : AddSite → Prop := fun c => A.ancClean c.f c.n c.q

/-- Where the answer is: the augend register. -/
def decode : AddSite → (Nat → Bool) → Nat :=
  fun c st => decodeReg (A.augendIdx c.q) c.n st

/-- What the answer must be. -/
def eval : AddSite → Nat :=
  fun c => (decodeReg (A.augendIdx c.q) c.n c.f + decodeReg (A.addendIdx c.q) c.n c.f) % 2 ^ c.n

/-- Static well-formedness at the block's declared dimension. -/
def wt : AddSite → Gate → Prop := GateIR.wellTyped (fun c => c.q + A.span c.n)

/-- The workspace invariant, as a state predicate. -/
def ancInv : AddSite → (Nat → Bool) → Prop := fun c s => A.ancClean s c.n c.q

/-- **The role assignment.**  `borrowed` carries BOTH the addend register (whose
wires are handed back bit-for-bit) and the whole frame (everything outside the
block).  They are the same obligation, so they are one role — which is only
expressible because roles are predicates. -/
def roles : WorkspaceRoles AddSite (Nat → Bool) where
  clean _ _ := False
  borrowed c o :=
    (∃ i, i < c.n ∧ o = GateIR.wire (A.addendIdx c.q i)) ∨
      (∃ p, ¬ inBlock c.q (A.span c.n) p ∧ o = GateIR.wire p)
  reset _ _ _ := False

@[simp] theorem out_eq (c : AddSite) :
    (interp).out (impl A) c = Gate.applyNat (A.circuit c.n c.q) c.f := rfl

/-! ## §2. The certificates, derived from the bundle

Each is a projection of one `Adder` field.  A downstream consumer now imports
the obligation it needs; it does not import a bundle in which correctness and
cost travel together. -/

/-- **Functional correctness** — from `Adder.sumCorrect` alone. -/
theorem functionalCorrect :
    FunctionalCorrect (interp) (Pre A) (decode A) (eval A) (impl A) :=
  fun c hc => A.sumCorrect c.n c.q c.f hc

/-- **Borrowed restoration — addend register AND frame in one certificate.**
Derived from `Adder.addendRestored` and `Adder.frame`, which the interface
carries as two unrelated fields. -/
theorem restoresBorrowed :
    RestoresBorrowed (interp) (Pre A) (roles A) (impl A) := by
  intro c hc o ho
  rcases ho with ⟨i, hi, rfl⟩ | ⟨p, hp, rfl⟩
  · exact (GateIR.wire_eq_wire_iff _ _ _).mpr (A.addendRestored c.n c.q c.f hc i hi)
  · exact (GateIR.wire_eq_wire_iff _ _ _).mpr (A.frame c.n c.q c.f p hp)

/-- **The workspace invariant is re-established** — from `Adder.ancRestored`.
This is `PreservesInvariant`, not `ReturnsZero`: `ancClean` is an abstract state
predicate, and forcing it into a reading-reads-zero shape would have been a
mis-statement. -/
theorem preservesInvariant :
    PreservesInvariant (interp) (Pre A) (ancInv A) (impl A) :=
  fun c hc => A.ancRestored c.n c.q c.f hc

/-- **Clean-ancilla restoration** — vacuous here, because this gadget declares
its workspace obligation as an invariant rather than as readings.  Recorded
rather than omitted, so the role slot's emptiness is a fact and not an
oversight. -/
theorem returnsZero : ReturnsZero (interp) (Pre A) (roles A) (impl A) :=
  fun _ _ _ h => absurd h (fun x => x)

/-- **Reset safety** — vacuous: the adder is fully reversible, so it has no
measured/reset workspace.  Via the generic lemma, not by hand. -/
theorem resetSafe : ResetSafe (interp) (Pre A) (roles A) (impl A) :=
  resetSafe_of_no_reset (fun _ _ _ h => h)

/-- **The workspace bundle**, assembled from the three above. -/
theorem ancillaRestored : AncillaRestored (interp) (Pre A) (roles A) (impl A) :=
  ⟨returnsZero A, restoresBorrowed A, resetSafe A⟩

/-- **Layout** — from `Adder.wellTyped`, at the weakest possible precondition:
typing holds unconditionally, so `Pre` is `True`.  Making that explicit is the
point of separating layout from semantics. -/
theorem layoutSafe : LayoutSafe (wt A) (fun _ => True) (impl A) :=
  fun c _ => A.wellTyped c.n c.q

/-- **Space** — the block's declared extent, as a layout fact with no typing and
no semantics attached. -/
theorem spaceBound (Q : Nat) (h : ∀ c : AddSite, Pre A c → c.q + A.span c.n ≤ Q) :
    SpaceBound (fun c _ => c.q + A.span c.n) (Pre A) (impl A) Q :=
  fun c hc => h c hc

/-! ## §3. The payoff — composition, from the GENERIC rules

Nothing below reasons about adders.  Each statement applies a lemma from
`Contract.Transfer` to the certificates of §2. -/

/-- **Two adds in sequence keep the workspace legal.**  This is what makes
repeated calls in-contract, and it is `Sequential.preservesInvariant_seq`
applied to `preservesInvariant` — no adder-specific argument. -/
theorem ancInv_seq :
    PreservesInvariant (interp) (Pre A) (ancInv A)
      (fun c => Gate.seq (impl A c) (impl A c)) :=
  (GateIR.sequential AddSite.f).preservesInvariant_seq
    (fun c hc => preservesInvariant A c hc)
    (fun c s _ hs => A.ancRestored c.n c.q s hs)

/-- **The frame survives a sequence too** — same generic rule, applied to the
borrowed role.  A composite gadget's frame condition therefore need not be
re-proved from its parts' circuits. -/
theorem frame_seq :
    PreservesInvariant (interp) (Pre A)
      (fun c s => ∀ p, ¬ inBlock c.q (A.span c.n) p → s p = c.f p)
      (fun c => Gate.seq (impl A c) (impl A c)) :=
  (GateIR.sequential AddSite.f).preservesInvariant_seq
    (fun c hc p hp => A.frame c.n c.q c.f p hp)
    (fun c s _ hs p hp => by
      show Gate.applyNat (A.circuit c.n c.q) s p = c.f p
      rw [A.frame c.n c.q s p hp]
      exact hs p hp)

/-- **Cross-IR transport is available to every adder backend.**  Any circuit, in
any IR, whose action matches the adder's inherits its functional certificate —
the lemma a weld against a program-language term or a lowered `BaseCom` needs.
Proved by `Contract.Transfer`, used here. -/
theorem functionalCorrect_transport {C : Type} (ψ : Interp AddSite C (Nat → Bool))
    (j : AddSite → C) (hin : ∀ c, ψ.inState c = c.f)
    (hact : ∀ c, Pre A c → ψ.run (j c) = Gate.applyNat (impl A c)) :
    FunctionalCorrect ψ (Pre A) (decode A) (eval A) j :=
  SameAction.functionalCorrect (φ₁ := interp) (φ₂ := ψ) (i₁ := impl A) (i₂ := j)
    hact hin (functionalCorrect A)

/-- **A refinement of any adder inherits its certificates.**  Generic
`Refines.functionalCorrect`; the point is that a future optimised backend needs
only an action-equality proof, not a new correctness proof. -/
theorem functionalCorrect_of_refines (low : AddSite → Gate)
    (h : Refines (interp) (Pre A) (impl A) low) :
    FunctionalCorrect (interp) (Pre A) (decode A) (eval A) low :=
  h.functionalCorrect (functionalCorrect A)

end FormalRV.Arithmetic.AdderContract

-- Axiom-cleanliness gates: unbundling introduces no new axioms.
#verify_clean FormalRV.Arithmetic.AdderContract.functionalCorrect
#verify_clean FormalRV.Arithmetic.AdderContract.restoresBorrowed
#verify_clean FormalRV.Arithmetic.AdderContract.preservesInvariant
#verify_clean FormalRV.Arithmetic.AdderContract.returnsZero
#verify_clean FormalRV.Arithmetic.AdderContract.resetSafe
#verify_clean FormalRV.Arithmetic.AdderContract.ancillaRestored
#verify_clean FormalRV.Arithmetic.AdderContract.layoutSafe
#verify_clean FormalRV.Arithmetic.AdderContract.spaceBound
#verify_clean FormalRV.Arithmetic.AdderContract.ancInv_seq
#verify_clean FormalRV.Arithmetic.AdderContract.frame_seq
#verify_clean FormalRV.Arithmetic.AdderContract.functionalCorrect_transport
#verify_clean FormalRV.Arithmetic.AdderContract.functionalCorrect_of_refines
