/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Workspace
  ══════════════════════════════════════════════════════════
  CERTIFICATE tier.  The WORKSPACE obligations for the QROM gadget, at **every address depth**:
  `RestoresBorrowed` (the frame) and `ResetSafe` (the AND-tree ancilla reset).

  Both are stated against the SAME `WorkspaceRoles`, which is why they share a module — they are
  two projections of one workspace discipline, not two unrelated obligations.  The value
  obligation lives in `Forall/Functional.lean`; the term-level facts in `Forall/Lowering.lean`.

  ## Why this matters more than it looks

  A QROM read that computed the right word but left the `d` AND-tree ancillas dirty would be
  useless inside the modexp fold: the next window would inherit garbage on `ancBase … ancBase+d-1`.
  `ResetSafe` is what says the measure-uncompute really lands them at `0`, and `RestoresBorrowed`
  is what says nothing OUTSIDE the output word and the ancilla block moved.

  As with `Forall/Functional.lean`, the mathematics is already in `Shipped/Workspace.lean:72,93`
  (`restoresBorrowed_of_lowersToReader`, `resetSafe_of_lowersToReader`), both ∀-`SegCfg`.  What
  was missing was `hlow` at ∀-`d`.  `Forall/Lowering.lean` supplies it.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Lowering
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Workspace
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForallWorkspace

open FormalRV.Contract
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering

set_option autoImplicit false

/-! ## §1. The roles, named once

The two obligations below must be stated against the SAME roles or they say nothing jointly —
this is the mistake the adversarial pass caught earlier in this refactor (an "inhabited" fact about
arithmetic masquerading as a fact about the role). Naming the roles makes the sharing checkable. -/

/-- The per-state configuration, as in `Forall/Functional.lean`. -/
def cfgAt (W addrBase ancBase posBase posStride segLen segStride tOff : Nat) (aenv : ArrEnv)
    (d ctrl base : Nat) : CircIR.DState → SegCfg :=
  fun s => cfgOf W addrBase ancBase posBase posStride segLen segStride tOff aenv d ctrl base s.1

/-- **The QROM's workspace discipline**, verbatim from `Shipped/Workspace.lean`:
`borrowed` = every wire that is neither an output-word position nor an AND-tree ancilla (must be
returned untouched); `reset` = each of the `d` AND-tree ancillas, at value `0`. -/
def qromRoles (W addrBase ancBase posBase posStride segLen segStride tOff : Nat) (aenv : ArrEnv)
    (d ctrl base : Nat) : WorkspaceRoles CircIR.DState CircIR.DState :=
  WorkspaceRoles.pull Prod.fst
    { clean := fun _ _ => False
      borrowed := fun s o =>
        ∃ p, (∀ j, j < (cfgAt W addrBase ancBase posBase posStride segLen segStride tOff aenv
                d ctrl base s).W →
              p ≠ (cfgAt W addrBase ancBase posBase posStride segLen segStride tOff aenv
                d ctrl base s).pos j)
          ∧ (∀ i, i < (cfgAt W addrBase ancBase posBase posStride segLen segStride tOff aenv
                d ctrl base s).d →
              p ≠ (cfgAt W addrBase ancBase posBase posStride segLen segStride tOff aenv
                d ctrl base s).ancBase + i)
          ∧ o = EGateIR.wire p
      reset := fun s o v =>
        (∃ i, i < (cfgAt W addrBase ancBase posBase posStride segLen segStride tOff aenv
              d ctrl base s).d
          ∧ o = EGateIR.wire ((cfgAt W addrBase ancBase posBase posStride segLen segStride tOff
              aenv d ctrl base s).ancBase + i))
        ∧ v = 0 }

/-! ## §2. ★★★ THE FRAME, at every address depth -/

/-- **★★★ `RestoresBorrowed` for the frozen QROM gadget, ∀ `d`.**

Every wire outside the output word and the AND-tree ancilla block leaves the gadget with the value
it entered with — at every address depth, not just `d = 3`. -/
theorem qromX_restoresBorrowed (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (env : VarEnv) (aenv : ArrEnv) (d ctrl base : Nat) :
    RestoresBorrowed (CircIR.denoteInterp env aenv id) (fun _ => True)
      (qromRoles W addrBase ancBase posBase posStride segLen segStride tOff aenv d ctrl base)
      (fun _ => qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base) :=
  restoresBorrowed_of_lowersToReader env aenv id
    (cfgAt W addrBase ancBase posBase posStride segLen segStride tOff aenv d ctrl base)
    (fun _ => qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base)
    (fun _ => qromX_mzFragment W addrBase ancBase posBase posStride segLen segStride tOff
      d ctrl base)
    (fun _ => rfl)
    (fun s => qromX_lowersToReader W addrBase ancBase posBase posStride segLen segStride tOff
      env aenv d ctrl base s.1)

/-! ## §3. ★★★ THE ANCILLA RESET, at every address depth -/

/-- **★★★ `ResetSafe` for the frozen QROM gadget, ∀ `d`.**

All `d` AND-tree ancillas end at `0`.  This is what makes the gadget reusable inside the modexp
fold: the next window inherits a clean ancilla block. -/
theorem qromX_resetSafe (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (env : VarEnv) (aenv : ArrEnv) (d ctrl base : Nat) :
    ResetSafe (CircIR.denoteInterp env aenv id) (fun _ => True)
      (qromRoles W addrBase ancBase posBase posStride segLen segStride tOff aenv d ctrl base)
      (fun _ => qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base) :=
  resetSafe_of_lowersToReader env aenv id
    (cfgAt W addrBase ancBase posBase posStride segLen segStride tOff aenv d ctrl base)
    (fun _ => qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base)
    (fun _ => qromX_mzFragment W addrBase ancBase posBase posStride segLen segStride tOff
      d ctrl base)
    (fun _ => rfl)
    (fun s => qromX_lowersToReader W addrBase ancBase posBase posStride segLen segStride tOff
      env aenv d ctrl base s.1)

/-! ## §4. ANTI-VACUITY

The failure mode `#verify_clean` cannot see: roles so narrow that §2 and §3 are about nothing.
Two facts pin them from opposite sides. -/

/-- **The `reset` role is INHABITED and grows with `d`** — at `d = 4` the four ancillas
`200, 201, 202, 203` are all claimed reset, so §3 is not an empty conjunction.  (`d = 0` would make
it vacuous, which is exactly why the depth is exhibited.) -/
theorem reset_role_inhabited (i : Nat) (hi : i < 4) (s : CircIR.DState) :
    (∃ j, j < (cfgAt 3 100 200 10 1 3 5 0 [("T", fun _ => 5)] 4 50 0 s).d
      ∧ EGateIR.wire (200 + i)
        = EGateIR.wire ((cfgAt 3 100 200 10 1 3 5 0 [("T", fun _ => 5)] 4 50 0 s).ancBase + j))
    ∧ (0 : Nat) = 0 :=
  ⟨⟨i, hi, rfl⟩, rfl⟩

/-- **The `borrowed` role is NOT everything** — the ancilla wire `200` fails the borrowed
predicate, so §2 is a genuine frame condition rather than "nothing moved anywhere". A gadget that
moved no bits at all would satisfy a `borrowed`-is-everything role trivially; this refutes that
reading, and pairs with §3, which asserts that same wire ends at `0`. -/
theorem borrowed_role_excludes_ancilla (s : CircIR.DState) :
    ¬ ((∀ j, j < (cfgAt 3 100 200 10 1 3 5 0 [("T", fun _ => 5)] 4 50 0 s).W →
            200 ≠ (cfgAt 3 100 200 10 1 3 5 0 [("T", fun _ => 5)] 4 50 0 s).pos j)
        ∧ (∀ i, i < (cfgAt 3 100 200 10 1 3 5 0 [("T", fun _ => 5)] 4 50 0 s).d →
            200 ≠ (cfgAt 3 100 200 10 1 3 5 0 [("T", fun _ => 5)] 4 50 0 s).ancBase + i)) := by
  rintro ⟨-, ha⟩
  exact ha 0 (show (0 : Nat) < 4 by decide) rfl

end FormalRV.Shor.ProgramAdapters.GE2021QROMForallWorkspace

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallWorkspace.qromX_restoresBorrowed
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallWorkspace.qromX_resetSafe
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallWorkspace.reset_role_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallWorkspace.borrowed_role_excludes_ancilla
