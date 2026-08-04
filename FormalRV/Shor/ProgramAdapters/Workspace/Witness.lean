/-
  FormalRV.Shor.ProgramAdapters.Workspace.Witness
  ───────────────────────────────────────────────
  COMPOSITION tier.  The anti-vacuity witnesses and the axiom gates for the four workspace
  composition rules added to `Contract/Transfer.lean` §4.

  ## Why this module exists rather than a comment in `Transfer.lean`

  Two reasons, and both are structural.

  1. **`Contract/` carries no `#verify_clean` by design.**  `#verify_clean` lives in
     `FormalRV.Verifier.ProofGate`, and `Contract/README.md`'s second invariant is that
     `Obligation.lean` and `Transfer.lean` import nothing from `FormalRV`.  Gating from OUTSIDE
     keeps the invariant and still checks the axioms, so the gates for
     `resetSafe_seq_of_stages`, `restoresBorrowed_seq_of_stages`,
     `ancillaRestored_seq_of_stages` and `PreservesInvariant.imp` live here.

  2. **A composition rule that type-checks is not a composition rule that FIRES.**  Each of the
     four is trivially true if nobody can produce its hypotheses — `hlink` in particular has never
     been produced for a real gadget anywhere in the repo (`returnsZero_seq_of_stages`, its
     nearest sibling, has zero call sites).  §2 below produces them, on a concrete two-stage
     program, and §3 records the non-degeneracy facts that stop the example being a statement
     about an identity: stage 1 genuinely dirties the wire stage 2 resets, and the composite
     genuinely acts.

  ## The example, and why it is the right shape

  `st1 ⨾ st2` on the `Circ.denote` rail:

  * `st1 = X 2` — DIRTIES wire 2.  This is the point: a `ResetSafe` composite whose first stage
    left the wire clean would prove nothing about resetting.
  * `st2 = mz 2` — measure-and-reset.  Under `Circ.denote` this ends wire 2 at `false` from ANY
    entry state, which is exactly the "property of the exit state alone" that makes the one-sided
    `hrun`/`hlink` shape sound for `ResetSafe` and UNSOUND for `RestoresBorrowed`.
  * wire 5 is touched by neither, and is the `borrowed` role — so the two-sided
    `restoresBorrowed_seq_of_stages` is exercised with both stage certificates supplied.

  `ψ`'s entry state is DEFINED to be stage 1's exit state, which is what makes `hlink` close by
  `rfl`.  That is not a cheat: it is the honest reading of "stage 2 was certified from the state
  stage 1 lands on", and a caller with an independently-certified stage 2 discharges `hlink` by
  proving its own gadget's entry condition instead.

  No `sorry`, no `native_decide`.
-/
import FormalRV.Contract.Instances.CircIR
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.Workspace.Witness

open FormalRV.Contract
open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. The two-stage program and its roles -/

/-- A `Nat`-valued reading of qubit wire `w` — the shape `WorkspaceRoles` demands. -/
def rd (w : Nat) : ((Nat → Bool) × (Nat → Bool)) → Nat := fun s => if s.1 w then 1 else 0

/-- The declared workspace: wire 2 is a RESET wire (ends at 0, not reversibly restored), wire 5 is
BORROWED (must come back to its entry value).  `clean` is empty — this gadget has no wire that both
starts and ends at 0, and saying so is the honest use of the slot. -/
def demoRoles : WorkspaceRoles Unit ((Nat → Bool) × (Nat → Bool)) where
  clean _ _ := False
  borrowed _ o := o = rd 5
  reset _ o v := o = rd 2 ∧ v = 0

/-- Stage 1 — DIRTIES the reset wire. -/
def st1 : Unit → Circ := fun _ => Circ.X (.lit 2)

/-- Stage 2 — measures and resets it. -/
def st2 : Unit → Circ := fun _ => Circ.mz (.lit 2)

/-- The composite's entry state: everything low. -/
def s0 : Unit → (Nat → Bool) × (Nat → Bool) := fun _ => (fun _ => false, fun _ => false)

/-- The composite's interpretation — the measured rail, since `Circ.mz` is invisible to
`applyNat`. -/
noncomputable def phi : Interp Unit Circ ((Nat → Bool) × (Nat → Bool)) :=
  CircIR.denoteInterp [] [] s0

/-- Stage 2's OWN interpretation, entered at the state stage 1 lands on. -/
noncomputable def psi : Interp Unit Circ ((Nat → Bool) × (Nat → Bool)) :=
  CircIR.denoteInterp [] [] (fun c => phi.out st1 c)

/-! ## §2. The rules FIRE -/

/-- **★ `resetSafe_seq_of_stages` produces a real certificate.**  Stage 2's reset obligation alone
certifies the composite — stage 1 supplies only the link, which is the whole content of the
one-sided shape. -/
theorem demo_resetSafe :
    ResetSafe phi (fun _ => True) demoRoles (fun c => Circ.seq (st1 c) (st2 c)) := by
  refine (CircIR.denoteSequential [] [] s0).resetSafe_seq_of_stages (ψ := psi)
    rfl (fun c _ => rfl) ?_
  rintro c _ o v ⟨ho, hv⟩
  subst ho; subst hv
  rfl

/-- **★ `restoresBorrowed_seq_of_stages` produces a real certificate.**  Here BOTH stage
certificates are consumed, which is the difference from the rule above and the reason that rule's
shape must not be copied to this obligation. -/
theorem demo_restoresBorrowed :
    RestoresBorrowed phi (fun _ => True) demoRoles (fun c => Circ.seq (st1 c) (st2 c)) := by
  refine (CircIR.denoteSequential [] [] s0).restoresBorrowed_seq_of_stages (ψ := psi)
    rfl (fun c _ => rfl) ?_ ?_
  · rintro c _ o ho; subst ho; rfl
  · rintro c _ o ho; subst ho; rfl

/-- The aggregate, from the same two stages. -/
theorem demo_ancillaRestored :
    AncillaRestored phi (fun _ => True) demoRoles (fun c => Circ.seq (st1 c) (st2 c)) := by
  refine (CircIR.denoteSequential [] [] s0).ancillaRestored_seq_of_stages (ψ := psi)
    rfl (fun c _ => rfl) ?_ ⟨?_, ?_, ?_⟩
  · rintro c _ o ho; subst ho; rfl
  · rintro c _ o ho; exact absurd ho (fun h => h)
  · rintro c _ o ho; subst ho; rfl
  · rintro c _ o v ⟨ho, hv⟩; subst ho; subst hv; rfl

/-- **★ `PreservesInvariant.imp` fires.**  A certificate at the strong invariant "wire 2 reads 0
AND wire 5 reads 0" is spent against the weaker "wire 2 reads 0" — the move a composite needs when
its parts were stated at gadget-local predicates. -/
theorem demo_preservesInvariant_imp :
    PreservesInvariant phi (fun _ => True) (fun _ s => rd 2 s = 0)
      (fun c => Circ.seq (st1 c) (st2 c)) := by
  refine PreservesInvariant.imp
    (inv := fun _ s => rd 2 s = 0 ∧ rd 5 s = 0) ?_ (fun _ _ _ h => h.1)
  intro c _
  exact ⟨rfl, rfl⟩

/-! ## §2b. ★ THE LOOP RULE fires

`Contract.Sequential` is binary, so before `CircIR.preservesInvariant_forRange` a workspace claim
could not cross a loop at all — and every GE2021 gadget is a loop.  The example: a three-wire
measure-and-reset sweep over `[10, 13)` preserving "wire 5 is clean", which is the shape a fold's
ancilla column has (own-band work, other-band frame).

⚠ The step hypothesis is discharged **from an arbitrary state satisfying the invariant**, not from
the loop's entry state — that is the price of a loop rule, and this example pays it rather than
dodging it. -/

/-- The sweep: `for k in [0,3): mz (10+k)`. -/
def sweep : Unit → Circ :=
  fun _ => Circ.forRange "k" (.lit 0) (.lit 3) (Circ.mz (.add (.lit 10) (.var "k")))

/-- **★ The loop rule produces a real certificate.**  Wire 5 is clean on entry and clean on exit,
across all three iterations. -/
theorem demo_loop_preservesInvariant :
    PreservesInvariant phi (fun _ => True) (fun _ s => s.1 5 = false) sweep := by
  refine CircIR.preservesInvariant_forRange [] [] s0 (fun _ => True) (fun _ s => s.1 5 = false)
    "k" (.lit 0) (.lit 3) (fun _ => Circ.mz (.add (.lit 10) (.var "k"))) (fun _ _ => rfl) ?_
  intro c s k _ hs
  -- `Circ.mz (10+k)` writes only wire `10+k`, which is never 5.
  rw [CircEGateBridge.denote_mz, Function.update_apply]
  have hne : ¬ ((5 : Nat) = (GExpr.add (GExpr.lit 10) (GExpr.var "k")).eval
      (("k", (GExpr.lit 0).eval [] [] + k) :: []) []) := by
    show ¬ ((5 : Nat) = 10 + (0 + k))
    omega
  rw [if_neg hne]
  exact hs

/-- **…and the loop is not the identity**: all three swept wires start high and end low, so the
invariant above is preserved BY a circuit that acts, not by one that does nothing. -/
theorem sweep_acts :
    (Circ.denote [] [] (sweep ()) (fun _ => true, fun _ => false)).1 10 = false
      ∧ (Circ.denote [] [] (sweep ()) (fun _ => true, fun _ => false)).1 11 = false
      ∧ (Circ.denote [] [] (sweep ()) (fun _ => true, fun _ => false)).1 12 = false
      ∧ (Circ.denote [] [] (sweep ()) (fun _ => true, fun _ => false)).1 5 = true := by decide

/-! ## §3. Anti-vacuity — the example is not a statement about an identity

`#verify_clean` cannot see vacuity, and a workspace certificate is exactly the kind of claim that
is silently trivial when the gadget does nothing.  These four are the refutations. -/

/-- Stage 1 genuinely DIRTIES the reset wire: after `st1` alone, wire 2 reads 1. -/
theorem st1_dirties_wire2 : rd 2 (phi.out st1 ()) = 1 := by decide

/-- …so the composite's `ResetSafe` conclusion is a real reset, not an untouched wire. -/
theorem composite_resets_wire2 :
    rd 2 (phi.out (fun c => Circ.seq (st1 c) (st2 c)) ()) = 0 := by decide

/-- The borrowed wire is genuinely borrowed rather than accidentally absent: the role is
INHABITED. -/
theorem demoRoles_borrowed_inhabited : demoRoles.borrowed () (rd 5) := rfl

/-- **The composite is not the identity.**  `Circ.mz` writes the pre-measurement value of wire 2
into classical bit 2, so the composite's exit state differs from its entry state — the certificates
above are about a circuit that acts. -/
theorem composite_not_identity :
    (phi.out (fun c => Circ.seq (st1 c) (st2 c)) ()).2 2 = true
      ∧ (phi.inState ()).2 2 = false := by decide

/-- …and `clean` really is the empty slot here, so `demo_ancillaRestored`'s `ReturnsZero` component
carries no content and is not being read as if it did. -/
theorem demoRoles_clean_empty (o : ((Nat → Bool) × (Nat → Bool)) → Nat) :
    ¬ demoRoles.clean () o := fun h => h

end FormalRV.Shor.ProgramAdapters.Workspace.Witness

/-! ## §4. Axiom gates

The four Contract rules are gated HERE, from outside the layer, so `Contract/Transfer.lean` keeps
its "imports nothing from FormalRV" invariant while its axioms are still checked. -/

#verify_clean FormalRV.Contract.Sequential.resetSafe_seq_of_stages
#verify_clean FormalRV.Contract.Sequential.restoresBorrowed_seq_of_stages
#verify_clean FormalRV.Contract.Sequential.ancillaRestored_seq_of_stages
#verify_clean FormalRV.Contract.PreservesInvariant.imp
#verify_clean FormalRV.Contract.CircIR.foldl_invariant
#verify_clean FormalRV.Contract.CircIR.denote_forRange_invariant
#verify_clean FormalRV.Contract.CircIR.denote_forRange_invariant_lt
#verify_clean FormalRV.Contract.CircIR.denote_forRangeH_invariant_lt
#verify_clean FormalRV.Contract.CircIR.denote_forRange_invariant_of_forall
#verify_clean FormalRV.Contract.CircIR.denote_forRangeH_invariant
#verify_clean FormalRV.Contract.CircIR.denote_forRangeDown_invariant
#verify_clean FormalRV.Contract.CircIR.preservesInvariant_forRange
#verify_clean FormalRV.Contract.CircIR.preservesInvariant_forRangeDown
#verify_clean FormalRV.Contract.CircIR.applyNat_forRange_invariant
-- The generic `denote` FRAME (2026-07-28): the semantic half that `confinedTo`/`confinedIn` — being
-- syntactic by charter — could not supply.  The last gate is the counterexample proving the
-- `embedFree` hypothesis is not defensive noise: `embed` shifts qubit indices but NOT the classical
-- register, while `Circ.wires` shifts both, so the classical frame is FALSE without it.
#verify_clean FormalRV.Contract.accumulates_foldRun_mem
#verify_clean FormalRV.Contract.CircIR.foldl_invariant_mem
#verify_clean FormalRV.Contract.CircIR.denote_frame
#verify_clean FormalRV.Contract.CircIR.denote_frame_qubit
#verify_clean FormalRV.Contract.CircIR.denote_frame_classical
#verify_clean FormalRV.Contract.CircIR.denote_frame_of_confinedIn
#verify_clean FormalRV.Contract.CircIR.denote_frame_classical_needs_embedFree
-- The TARGET-ONLY frame (2026-07-29): `Circ.wires` cannot tell a CCX control from its target, so
-- `denote_frame` cannot say "this register is READ but never WRITTEN" — the commonest frame in a
-- lookup circuit.  `Circ.writeWires` is that notion, and its known unsoundness (`.measure q _ => [q]`
-- names the qubit) over-approximates the qubit writes, i.e. points the SAFE way for a frame.  The
-- last gate exhibits why only the QUBIT component may be stated this way.
#verify_clean FormalRV.Contract.CircIR.denote_frame_loadUnload
#verify_clean FormalRV.Contract.CircIR.denote_loadUnload_reduces_to_inner
#verify_clean FormalRV.Contract.CircIR.denote_two_pass_accumulates
#verify_clean FormalRV.Contract.CircIR.two_pass_zero_accumulator_is_contradictory
#verify_clean FormalRV.Contract.CircIR.denote_preserves_family
#verify_clean FormalRV.Contract.CircIR.denote_frame_qubit_of_writeWires
#verify_clean FormalRV.Contract.CircIR.writeWires_sees_controls
#verify_clean FormalRV.Contract.CircIR.denote_frame_classical_needs_writeWires

/-! ★ `WritesAbove` — the half-space write bound and its combinators.  Gated here because
`Contract/Instances/CircSyntax.lean` is SYNTAX tier and carries no `#verify_clean` of its own. -/
#verify_clean FormalRV.Contract.CircIR.notMem_writeWires_of_writesAbove
#verify_clean FormalRV.Contract.CircIR.writeWires_X
#verify_clean FormalRV.Contract.CircIR.writeWires_CX
#verify_clean FormalRV.Contract.CircIR.writeWires_CCX
#verify_clean FormalRV.Contract.CircIR.writeWires_measure
#verify_clean FormalRV.Contract.CircIR.writeWires_Z
#verify_clean FormalRV.Contract.CircIR.writeWires_CZ
#verify_clean FormalRV.Contract.CircIR.writeWires_H
#verify_clean FormalRV.Contract.CircIR.writesAbove_of_nil
#verify_clean FormalRV.Contract.CircIR.writesAbove_X
#verify_clean FormalRV.Contract.CircIR.writesAbove_CX
#verify_clean FormalRV.Contract.CircIR.writesAbove_CCX
#verify_clean FormalRV.Contract.CircIR.writesAbove_measure
#verify_clean FormalRV.Contract.CircIR.writesAbove_seq
#verify_clean FormalRV.Contract.CircIR.writesAbove_cif
#verify_clean FormalRV.Contract.CircIR.writesAbove_ctrl
#verify_clean FormalRV.Contract.CircIR.writesAbove_ite
#verify_clean FormalRV.Contract.CircIR.writesAbove_forRange
#verify_clean FormalRV.Contract.CircIR.writesAbove_forRangeH
#verify_clean FormalRV.Contract.CircIR.writesAbove_forRangeDown

-- …and the witnesses that they fire on a real, non-degenerate program.
#verify_clean FormalRV.Shor.ProgramAdapters.Workspace.Witness.demo_resetSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Workspace.Witness.demo_restoresBorrowed
#verify_clean FormalRV.Shor.ProgramAdapters.Workspace.Witness.demo_ancillaRestored
#verify_clean FormalRV.Shor.ProgramAdapters.Workspace.Witness.demo_preservesInvariant_imp
#verify_clean FormalRV.Shor.ProgramAdapters.Workspace.Witness.demo_loop_preservesInvariant
#verify_clean FormalRV.Shor.ProgramAdapters.Workspace.Witness.sweep_acts
#verify_clean FormalRV.Shor.ProgramAdapters.Workspace.Witness.st1_dirties_wire2
#verify_clean FormalRV.Shor.ProgramAdapters.Workspace.Witness.composite_resets_wire2
#verify_clean FormalRV.Shor.ProgramAdapters.Workspace.Witness.demoRoles_borrowed_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.Workspace.Witness.composite_not_identity
#verify_clean FormalRV.Shor.ProgramAdapters.Workspace.Witness.demoRoles_clean_empty
