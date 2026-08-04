/-
  FormalRV.Shor.ProgramAdapters.GE2021.Coset.Workspace
  ────────────────────────────────────────────────────
  CERTIFICATE tier.  THE ANCILLA / WORKSPACE COLUMN for the shipped `relocAdder`, and nothing else.

  Every theorem here is a one-line transport of a finished `RelocatedTransport.lean` obligation
  along `Coset/Anchor.lean`'s `relocAdder_represents`.  Nothing is re-derived; that is the point of
  keeping the cross-IR column separate — one action agreement, proved once, spends an entire
  obligation bundle.

  ## ⚠ The gap frame is a REAL obligation, not a corollary of the block frame

  `relocated_frame` covers everything outside `[accBase, addBase+n]`.  It does NOT cover the GAP
  `[accBase+n, addBase)` between the two registers, because `relocate` maps the interleaved fill
  positions ONTO the gap (`RelocatedTransport.lean:38`, branch `else if p ≤ addBase + n then
  p - n - 1`) — so the gap sits inside the coarse block and needs its own theorem,
  `relocated_gap_frame`.  Both are transported below; plan note B-3 argues the gap is "an artefact"
  of the relabel and that a directly-contiguous gadget would not need it, and that is right about
  the GADGET — but the certificate is stated about `relocatedAdderCircuit`, which IS the relabel,
  so the obligation is real on this rail.

  ## What is `RestoresBorrowed` and what is not

  * the addend register `[addBase, addBase+n)` — restored bit for bit (`relocAdder_addendRestored`)
  * the carry-in `addBase + n` — returned to `false` (`relocAdder_ancRestored`); ⚠ this is a
    `ReturnsZero`/clean obligation, not `RestoresBorrowed`: it is only guaranteed FROM a clean
    entry, which is why `hclean` appears in the hypothesis.
  * everything outside the block, and the gap — framed.

  The accumulator `[accBase, accBase+n)` is deliberately absent: it is the OUTPUT, and its value is
  `Coset/Functional.lean`'s `relocAdder_sumCorrect`.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Anchor
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor

set_option autoImplicit false

/-! ## §1. ★★ The borrowed registers -/

/-- **★★ The ADDEND REGISTER is restored, bit for bit.**  On the shipped program, at every
parameter, every index below the width, and every basis state. -/
theorem relocAdder_addendRestored (n accBase addBase : Nat) (f : Nat → Bool)
    (hv : accBase + n ≤ addBase) (i : Nat) (hi : i < n) :
    Circ.applyNat (rEnv n accBase addBase) relocX f (addBase + i) = f (addBase + i) := by
  rw [relocAdder_represents n accBase addBase f]
  exact relocated_addendRestored n accBase addBase f hv i hi

/-- **★★ The CARRY-IN ancilla comes back to `false`.**

⚠ A `ReturnsZero`-shaped obligation, not a `RestoresBorrowed` one: it holds only from a clean
entry (`hclean`), so the wire is CLEAN workspace rather than BORROWED.  Stating it with the
hypothesis visible is the honest form. -/
theorem relocAdder_ancRestored (n accBase addBase : Nat) (f : Nat → Bool)
    (hv : accBase + n ≤ addBase) (hclean : f (addBase + n) = false) :
    Circ.applyNat (rEnv n accBase addBase) relocX f (addBase + n) = false := by
  rw [relocAdder_represents n accBase addBase f]
  exact relocated_ancRestored n accBase addBase f hv hclean

/-! ## §2. ★★ The frames -/

/-- **★★ Outside the block `[accBase, addBase+n]`, nothing moves.** -/
theorem relocAdder_frame (n accBase addBase : Nat) (f : Nat → Bool) (p : Nat)
    (hv : accBase + n ≤ addBase)
    (hp : ¬ inBlock accBase (addBase + n + 1 - accBase) p) :
    Circ.applyNat (rEnv n accBase addBase) relocX f p = f p := by
  rw [relocAdder_represents n accBase addBase f]
  exact relocated_frame n accBase addBase f p hv hp

/-- **★★ …and the GAP `[accBase+n, addBase)` is untouched too** — the separate obligation the
coarse frame cannot express, because `relocate` maps the interleaved fill positions onto it. -/
theorem relocAdder_gap_frame (n accBase addBase : Nat) (f : Nat → Bool) (p : Nat)
    (hv : accBase + n ≤ addBase) (h1 : accBase + n ≤ p) (h2 : p < addBase) :
    Circ.applyNat (rEnv n accBase addBase) relocX f p = f p := by
  rw [relocAdder_represents n accBase addBase f]
  exact relocated_gap_frame n accBase addBase f p hv h1 h2

/-! ## §3. ANTI-VACUITY

Every theorem above is guarded by `accBase + n ≤ addBase` (non-overlap) and some by `hclean`.  A
jointly-unsatisfiable guard would make the whole column empty. -/

/-- **The guards are jointly SATISFIABLE**, at a non-degenerate configuration: two 2-bit registers
at `accBase = 0`, `addBase = 2`, entered clean. -/
theorem guards_satisfiable :
    (0 + 2 ≤ 2) ∧ ((fun p => decide (p = 0 ∨ p = 2)) (2 + 2) = false) := ⟨by omega, by decide⟩

/-- **★ …and the adder is NOT the identity at those parameters**: the accumulator's low bit is
cleared by the carry out of `1 + 1`.  So the frames above are about a circuit that acts. -/
theorem relocAdder_nonidentity :
    Circ.applyNat (rEnv 2 0 2) relocX (fun p => decide (p = 0 ∨ p = 2)) 0 = false
      ∧ (fun p => decide (p = 0 ∨ p = 2)) 0 = true := by
  refine ⟨?_, by decide⟩
  rw [relocAdder_represents 2 0 2]
  decide

/-- **★ …while the addend register really is left alone** at the same instance — the two facts
together are what "restores borrowed" means. -/
theorem relocAdder_addend_untouched_witness :
    Circ.applyNat (rEnv 2 0 2) relocX (fun p => decide (p = 0 ∨ p = 2)) 2 = true := by
  rw [relocAdder_represents 2 0 2]
  decide

end FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace.relocAdder_addendRestored
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace.relocAdder_ancRestored
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace.relocAdder_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace.relocAdder_gap_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace.guards_satisfiable
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace.relocAdder_nonidentity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace.relocAdder_addend_untouched_witness
