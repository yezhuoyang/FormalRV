import FormalRV.Shor.ProgramAdapters.SignedDeferredVent

/-!
# ★★★★★★ THE FIRST MEASURED GADGET CELL CLOSED — `powerProductRelease`, on a real arithmetic spec

## Why this one is closable and `mxDescending` is not

`powerProductRelease`'s inner cell (`GE2021/Unlookup/Bodies.lean:50-57`) is

    H      (ppBase + S + 2^i)
    measure(ppBase + S + 2^i)  →  slot of the same index
    cif    (ppBase + S + 2^i):
        CZ (ppBase + S) (addrBase + i)          -- ★ THE VENT
        X  (ppBase + S + 2^i)                   -- the reset

Three facts make it the easy case, and all three are visible in that body:

1. the vent is ADJACENT to the release, so `releaseVentCert_of_flag` is the right shape (unlike
   `ventCorrectAt`, which needs `DeferredVent`);
2. the `CZ` lands on two wires OTHER than the released one, so the flag function
   `φ f = f (ppBase+S) && f (addrBase+i)` genuinely ignores the released wire (unlike `mxDescending`,
   which has no correction at all and therefore no certificate);
3. and the value fact it needs is not about the circuit — it is the arithmetic identity

       ppSpec k addr (S + 2^i) = ppSpec k addr S && addr i                    (`ppSpec_add_two_pow`)

   which `GE2021/Unlookup/Value.lean:174` ALREADY PROVES, complete with a negative control
   (`ppSpec_add_two_pow_needs_bound`) showing the `S < 2^i` hypothesis is required.

So the vent obligation for this gadget reduces to a lemma the repo has had all along.  The reached
set is "the pp band holds the power products of the address bits", which is `ppBody`'s OWN
postcondition — so this certificate composes with `powerProductCert` rather than assuming its own
world.

## ⚠ SCOPE, stated precisely

This closes ONE CELL, at a fixed `(i, S)`.  The full gadget is `forRangeDown i, forRange S` over those
cells; folding them is `SignedFactorList`'s job and is NOT done here.  Reporting this as "the gadget
is closed" would be an overclaim, so the module does not say it.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue

set_option autoImplicit false

/-! ## §1. THE SPEC — the reached set is `ppBody`'s postcondition -/

/-- **The states `powerProductRelease` is reached at**: the pp band holds the power products of the
address bits.  This is exactly the conclusion of `ppBody_value`, so the release's precondition is the
previous gadget's guarantee. -/
def ppReached (k ppBase addrBase : Nat) : (Nat → Bool) → Prop :=
  fun f => ∀ T, T < 2 ^ k → f (ppBase + T) = ppSpec k (fun j => f (addrBase + j)) T

/-- **The flag the `CZ` computes**: the AND of its two controls.  This is what the released ancilla
holds, and the content of measured uncomputation is that it stays recoverable after the wire is
gone — which it is, because neither control IS the released wire. -/
def ppReleaseFlag (ppBase addrBase S i : Nat) : (Nat → Bool) → Bool :=
  fun f => f (ppBase + S) && f (addrBase + i)

/-! ## §2. THE TWO OBLIGATIONS, DISCHARGED -/

/-- The flag ignores the released wire.  `ppBase + S` differs from it because `2^i > 0`, and
`addrBase + i` differs by band disjointness — the only hypothesis. -/
theorem ppReleaseFlag_ignoresWire (ppBase addrBase S i : Nat)
    (hdisj : addrBase + i ≠ ppBase + S + 2 ^ i) :
    IgnoresWire (ppReleaseFlag ppBase addrBase S i) (ppBase + S + 2 ^ i) := by
  intro f v
  -- `ppBase + S ≠ ppBase + S + 2^i` is discharged by `simp`'s arithmetic (`2^i > 0`); only the band
  -- hypothesis has to be supplied.
  simp [ppReleaseFlag, update, hdisj]

/-- **★★★★★★ THE VENT EQUATION FOR `powerProductRelease`.**

On the reached states the released ancilla holds exactly the AND of the `CZ`'s two controls.  The
proof is `ppSpec_add_two_pow` — the arithmetic recurrence of the power products — plus the band
hypothesis.  No new assumption, and nothing about the circuit. -/
theorem ppRelease_flag_recoverable (k ppBase addrBase S i : Nat)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k) :
    ∀ f, ppReached k ppBase addrBase f →
      f (ppBase + S + 2 ^ i) = ppReleaseFlag ppBase addrBase S i f := by
  intro f hf
  have hlt : S < 2 ^ k := by omega
  simp only [ppReleaseFlag]
  rw [show ppBase + S + 2 ^ i = ppBase + (S + 2 ^ i) from by omega]
  rw [hf _ hSk, hf _ hlt, ppSpec_add_two_pow k i S hi hS (fun j => f (addrBase + j))]

/-! ## §3. THE CERTIFICATE -/

/-- **★★★★★★ `powerProductRelease`'s cell, CERTIFIED.**

Both inputs to the measured class's entry point are supplied: the flag ignores the released wire, and
it is recoverable on the reached states.  The correction is then CONSTRUCTED by
`vent_of_flagRecoverable` — the certificate assumes no table and no vent equation. -/
def ppReleaseCert (k ppBase addrBase S i : Nat) (o : Bool)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k)
    (hdisj : addrBase + i ≠ ppBase + S + 2 ^ i) : GadgetCert :=
  releaseVentCert_of_flag (ppBase + S + 2 ^ i) o (ppReached k ppBase addrBase)
    (ppReleaseFlag ppBase addrBase S i)
    (ppReleaseFlag_ignoresWire ppBase addrBase S i hdisj)
    (ppRelease_flag_recoverable k ppBase addrBase S i hi hS hSk)

/-- The certificate's phase obligation — `hclean` for this cell — holds on every reached state. -/
theorem ppReleaseCert_phase (k ppBase addrBase S i : Nat) (o : Bool)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k)
    (hdisj : addrBase + i ≠ ppBase + S + 2 ^ i) (f : Nat → Bool)
    (hf : ppReached k ppBase addrBase f) :
    (ppReleaseCert k ppBase addrBase S i o hi hS hSk hdisj).map.sg f = false :=
  (ppReleaseCert k ppBase addrBase S i o hi hS hSk hdisj).phase f hf

/-- …and it registers, so the count is checked against the frozen classification. -/
def powerProductReleaseClosed (k ppBase addrBase S i : Nat) (o : Bool)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k)
    (hdisj : addrBase + i ≠ ppBase + S + 2 ^ i) : ClosedGadget where
  name := "powerProductRelease"
  cls := GadgetClass.measured
  cert := ppReleaseCert k ppBase addrBase S i o hi hS hSk hdisj
  classOk := rfl

/-! ## §4. NON-VACUITY — a state that is BOTH reached AND has the released wire set -/

/-- With every address bit set, every power product is `1`. -/
theorem ppSpec_allTrue (k T : Nat) : ppSpec k (fun _ => true) T = true := by
  simp [ppSpec]

/-- The all-set state is reached. -/
theorem ppReached_allTrue (k ppBase addrBase : Nat) :
    ppReached k ppBase addrBase (fun _ => true) := by
  intro T _
  exact (ppSpec_allTrue k T).symm

/-- **★★★★★ THE JOINT WITNESS, INSTANTIATED INTO THE CONSTRUCTOR.**

The all-set state satisfies the certificate's precondition AND has the released wire set — so the
certificate is not the degenerate one `release_alone_forces_degenerate_Pre` describes, and its
premises are jointly satisfiable by inspection of the term.

⚠ Both halves are checked here rather than as separate lemmas.  Proving them apart is exactly how the
unsatisfiable vent hypothesis survived in `SignedVentClosure` until this session. -/
theorem ppReleaseCert_jointly_satisfiable (k ppBase addrBase S i : Nat) (o : Bool)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k)
    (hdisj : addrBase + i ≠ ppBase + S + 2 ^ i) :
    (ppReleaseCert k ppBase addrBase S i o hi hS hSk hdisj).Pre (fun _ => true)
      ∧ (fun _ : Nat => true) (ppBase + S + 2 ^ i) = true :=
  ⟨ppReached_allTrue k ppBase addrBase, rfl⟩

/-- …and the sign really vanishes there, which is the claim the certificate exists to make. -/
theorem ppReleaseCert_phase_at_witness (k ppBase addrBase S i : Nat) (o : Bool)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k)
    (hdisj : addrBase + i ≠ ppBase + S + 2 ^ i) :
    (ppReleaseCert k ppBase addrBase S i o hi hS hSk hdisj).map.sg (fun _ => true) = false :=
  ppReleaseCert_phase k ppBase addrBase S i o hi hS hSk hdisj _ (ppReached_allTrue k ppBase addrBase)

/-! ## §5. THE ATTRIBUTABLE NEGATIVE CONTROLS -/

/-- **★ `hdisj` IS LOAD-BEARING.**  If the address wire coincides with the released ancilla, the flag
READS the wire it is supposed to survive: after the reset it returns `false` where it should return
the flag.  So the band hypothesis is what makes the flag recoverable, not an incidental side
condition. -/
theorem ppReleaseFlag_hdisj_is_load_bearing (ppBase addrBase S i : Nat)
    (heq : addrBase + i = ppBase + S + 2 ^ i) (f : Nat → Bool)
    (h1 : f (ppBase + S) = true) (h2 : f (addrBase + i) = true) :
    ppReleaseFlag ppBase addrBase S i (update f (ppBase + S + 2 ^ i) false)
      ≠ ppReleaseFlag ppBase addrBase S i f := by
  have hpow : (1 : Nat) ≤ 2 ^ i := Nat.one_le_two_pow
  have hne : ppBase + S ≠ ppBase + S + 2 ^ i := by omega
  simp only [ppReleaseFlag, heq, update, if_neg hne, h1]
  simp [heq] at h2
  simp [h2]

/-- **★ THE REACHED SET IS LOAD-BEARING.**  Off it the flag equation is simply false: here the
ancilla is set while both `CZ` controls are clear, so no correction could cancel the kickback.  The
certificate therefore says something about `ppReached`, not about all states. -/
theorem ppReached_is_load_bearing :
    ∃ f : Nat → Bool, f (0 + 0 + 2 ^ 0) ≠ ppReleaseFlag 0 8 0 0 f := by
  refine ⟨fun q => decide (q = 1), ?_⟩
  simp [ppReleaseFlag]

/-- **★ AND `ppSpec_add_two_pow`'s OWN BOUND IS LOAD-BEARING**, which the imported negative control
already proves — recorded here so the dependency is visible at the use site rather than only at the
definition. -/
theorem ppRelease_depends_on_a_bounded_recurrence :
    ppSpec 2 (fun j => decide (j = 1)) (1 + 2 ^ 0)
      ≠ (ppSpec 2 (fun j => decide (j = 1)) 1 && (fun j => decide (j = 1)) 0) :=
  ppSpec_add_two_pow_needs_bound

#verify_clean ppReleaseFlag_ignoresWire
#verify_clean ppRelease_flag_recoverable
#verify_clean ppReleaseCert_phase
#verify_clean ppSpec_allTrue
#verify_clean ppReached_allTrue
#verify_clean ppReleaseCert_jointly_satisfiable
#verify_clean ppReleaseCert_phase_at_witness
#verify_clean ppReleaseFlag_hdisj_is_load_bearing
#verify_clean ppReached_is_load_bearing
#verify_clean ppRelease_depends_on_a_bounded_recurrence

end FormalRV.Shor.ProgramAdapters.SignedBasis
