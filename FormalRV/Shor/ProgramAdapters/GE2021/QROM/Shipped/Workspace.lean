/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Workspace
  ──────────────────────────────────────────────────────────
  OBLIGATIONS DISCHARGED: **`Contract.RestoresBorrowed`** and **`Contract.ResetSafe`** ON THE
  SHIPPED `Circ` PROGRAM — at the configuration the frozen library instantiates, and generically for
  ANY program that lowers to the reader.  Nothing else.

  Both are UNCONDITIONAL.  `ResetSafe` is the obligation only a MEASURED gadget has and only a
  measured rail can carry.

  ## What this module DELIBERATELY does not import

  * `GE2021/QROM/Functional.lean` and `GE2021/QROM/Shipped/Functional.lean` — the program-side
    workspace column never sees the read.

  Moved verbatim from `GE2021QROMForall` §5–§6.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Lowering
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Workspace
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForall

open FormalRV.Contract
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.CircEGateRail
open FormalRV.Shor.ProgramAdapters.EGateFlatten
open FormalRV.Shor.ProgramAdapters.CircEGateWeld (restoresBorrowed_of_weld resetSafe_of_weld)

set_option autoImplicit false
set_option maxRecDepth 100000

/-- The shipped reader's roles, as the program-side pullback of the `EGate`-level ones. -/
def roles3 : WorkspaceRoles CircIR.DState CircIR.DState :=
  WorkspaceRoles.pull Prod.fst
    { clean := fun _ _ => False
      borrowed := fun s o => ∃ p, (∀ j, j < 6 → p ≠ (cfg3 s.1).pos j)
        ∧ (∀ i, i < 3 → p ≠ 13 + i) ∧ o = EGateIR.wire p
      reset := fun _ o v => (∃ i, i < 3 ∧ o = EGateIR.wire (13 + i)) ∧ v = 0 }

/-- **★ THE FRAME, on the shipped program** — every wire outside the word slots and the AND-tree
comes back to its entry value.  Unconditional. -/
theorem segProg_restoresBorrowed :
    RestoresBorrowed
      (CircIR.denoteInterp segEnv FormalRV.Shor.Program.GidneyPrograms.arrs id)
      (fun _ => True) roles3 (fun _ => segProg) := by
  refine restoresBorrowed_of_egate (fun _ _ => segProg_mzFragment) ?_
  rintro s _ o ⟨p, hw, ha, rfl⟩
  show (if EGate.applyNat (toEGate segEnv _ segProg) s.1 p then 1 else 0) = _
  rw [show toEGate segEnv FormalRV.Shor.Program.GidneyPrograms.arrs segProg = eSeg from rfl,
      eSeg_action s.1, ← cfg3_impl s.1]
  exact restoresBorrowed_reader (cfg3 s.1) trivial (EGateIR.wire p) ⟨p, hw, ha, rfl⟩

/-- **★ THE AND-TREE IS CLEARED, on the shipped program** — `ResetSafe`, the obligation only a
MEASURED gadget has and only a measured rail can carry.  Unconditional. -/
theorem segProg_resetSafe :
    ResetSafe
      (CircIR.denoteInterp segEnv FormalRV.Shor.Program.GidneyPrograms.arrs id)
      (fun _ => True) roles3 (fun _ => segProg) := by
  refine resetSafe_of_egate (fun _ _ => segProg_mzFragment) ?_
  rintro s _ o v ⟨⟨i, hi, rfl⟩, rfl⟩
  show (if EGate.applyNat (toEGate segEnv _ segProg) s.1 (13 + i) then 1 else 0) = 0
  rw [show toEGate segEnv FormalRV.Shor.Program.GidneyPrograms.arrs segProg = eSeg from rfl,
      eSeg_action s.1, ← cfg3_impl s.1]
  exact resetSafe_reader (cfg3 s.1) trivial (EGateIR.wire (13 + i)) 0 ⟨⟨i, hi, rfl⟩, rfl⟩

/-! ### The generic forms

★ Both used to inline a COPY of `readerRoles` with `c` replaced by `cf c`, and to re-derive the
transport by hand.  Both are now the composition of three named generic rules — `Interp.eq_comap`,
the obligation's own `.comap`, and the weld transport — and the role record is literally
`readerRoles.comap cf`.

That `WorkspaceRoles.comap` and `WorkspaceRoles.pull` BOTH appear, and in this order, is the point:
`comap` moves the CONFIGURATION the role is declared at (gadget parameter record → caller), `pull`
moves the STATE it observes (fine `(qubits, classical)` → coarse qubits).  They are orthogonal, and
a program-side workspace certificate needs exactly one of each. -/

/-- **★ THE FRAME AND THE AND-TREE RESET, for any program that lowers to the reader.** -/
theorem restoresBorrowed_of_lowersToReader {Cfg : Type}
    (env : VarEnv) (aenv : ArrEnv) (inState : Cfg → CircIR.DState)
    (cf : Cfg → SegCfg) (prog : Cfg → Circ)
    (hfrag : ∀ c, mzFragment (prog c) = true)
    (hst : ∀ c, (cf c).st = (inState c).1)
    (hlow : ∀ c, LowersToReader env aenv (prog c) (cf c)) :
    RestoresBorrowed (CircIR.denoteInterp env aenv inState) (fun _ => True)
      (WorkspaceRoles.pull Prod.fst
        { clean := fun _ _ => False
          borrowed := fun c o => ∃ p, (∀ j, j < (cf c).W → p ≠ (cf c).pos j)
            ∧ (∀ i, i < (cf c).d → p ≠ (cf c).ancBase + i) ∧ o = EGateIR.wire p
          reset := fun c o v => (∃ i, i < (cf c).d ∧ o = EGateIR.wire ((cf c).ancBase + i))
            ∧ v = 0 })
      prog := by
  have hI : EGateIR.interp (fun c => (inState c).1) = (EGateIR.interp SegCfg.st).comap cf :=
    Interp.eq_comap cf (fun _ _ => rfl) (fun c => (hst c).symm)
  refine restoresBorrowed_of_weld env aenv inState _ prog (fun c => (cf c).impl) _
    (fun c _ => hfrag c) (weld_of_lowersToReader (fun c _ => hlow c)) ?_
  rw [hI]
  exact restoresBorrowed_reader.comap cf

theorem resetSafe_of_lowersToReader {Cfg : Type}
    (env : VarEnv) (aenv : ArrEnv) (inState : Cfg → CircIR.DState)
    (cf : Cfg → SegCfg) (prog : Cfg → Circ)
    (hfrag : ∀ c, mzFragment (prog c) = true)
    (hst : ∀ c, (cf c).st = (inState c).1)
    (hlow : ∀ c, LowersToReader env aenv (prog c) (cf c)) :
    ResetSafe (CircIR.denoteInterp env aenv inState) (fun _ => True)
      (WorkspaceRoles.pull Prod.fst
        { clean := fun _ _ => False
          borrowed := fun c o => ∃ p, (∀ j, j < (cf c).W → p ≠ (cf c).pos j)
            ∧ (∀ i, i < (cf c).d → p ≠ (cf c).ancBase + i) ∧ o = EGateIR.wire p
          reset := fun c o v => (∃ i, i < (cf c).d ∧ o = EGateIR.wire ((cf c).ancBase + i))
            ∧ v = 0 })
      prog := by
  have hI : EGateIR.interp (fun c => (inState c).1) = (EGateIR.interp SegCfg.st).comap cf :=
    Interp.eq_comap cf (fun _ _ => rfl) (fun c => (hst c).symm)
  refine resetSafe_of_weld env aenv inState _ prog (fun c => (cf c).impl) _
    (fun c _ => hfrag c) (weld_of_lowersToReader (fun c _ => hlow c)) ?_
  rw [hI]
  exact resetSafe_reader.comap cf

end FormalRV.Shor.ProgramAdapters.GE2021QROMForall

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.segProg_restoresBorrowed
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.segProg_resetSafe
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.restoresBorrowed_of_lowersToReader
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.resetSafe_of_lowersToReader
