/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Functional
  ───────────────────────────────────────────────────────────
  OBLIGATION DISCHARGED: **`Contract.FunctionalCorrect` ON THE SHIPPED `Circ` PROGRAM** — at the
  configuration the frozen library instantiates, and generically for ANY program that lowers to the
  reader.  Nothing else.

  The chain is: `unaryQROMAt_selects_word` (the existing depth induction) → `QROM/Functional.lean`
  (∀ parameters) → `QROM/Shipped/Lowering.lean` (the atom-flattener transport) →
  `CircEGateRail.functionalCorrect_of_egate` (`SimulatesVia Prod.fst`).  No new induction anywhere.

  ## What this module DELIBERATELY does not import

  * `GE2021/QROM/Workspace.lean` and `GE2021/QROM/Shipped/Workspace.lean` — the program-side value
    column is independent of the program-side workspace column.

  Moved verbatim from `GE2021QROMForall` §5–§6.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Lowering
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Functional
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
open FormalRV.Shor.ProgramAdapters.CircEGateWeld (functionalCorrect_of_weld)

set_option autoImplicit false
set_option maxRecDepth 100000

/-- The precondition at the shipped configuration. -/
def Pre3 (s : CircIR.DState) : Prop := SegPre (cfg3 s.1) ∧ s.1 20 = true

/-- The `EGate` side of the shipped reader's functional correctness. -/
theorem egate_functionalCorrect3 :
    FunctionalCorrect (EGateIR.interp (fun s : CircIR.DState => (id s).1)) Pre3
      (fun s f => decodeWord (cfg3 s.1) f) (fun s => (cfg3 s.1).word % 2 ^ 6)
      (fun _ => toEGate segEnv FormalRV.Shor.Program.GidneyPrograms.arrs segProg) := by
  rintro s ⟨h, hctrl⟩
  show decodeWord (cfg3 s.1) (EGate.applyNat eSeg s.1) = _
  rw [eSeg_action s.1, ← cfg3_impl s.1]
  exact functionalCorrect_reader (cfg3 s.1) ⟨h, hctrl⟩

/-- **★★★ THE PAYOFF — the SHIPPED GE2021 lookup reader's read, as a `FunctionalCorrect`
obligation on the PROGRAM, at every entry state satisfying the layout precondition.** -/
theorem segProg_functionalCorrect :
    FunctionalCorrect
      (CircIR.denoteInterp segEnv FormalRV.Shor.Program.GidneyPrograms.arrs id) Pre3
      (fun s t => decodeWord (cfg3 s.1) (Prod.fst t)) (fun s => (cfg3 s.1).word % 2 ^ 6)
      (fun _ => segProg) :=
  functionalCorrect_of_egate (fun _ _ => segProg_mzFragment) egate_functionalCorrect3

/-- **★ FUNCTIONAL CORRECTNESS FOR ANY PROGRAM THAT LOWERS TO THE READER**, at ANY depth, width and
layout — the generic form of `segProg_functionalCorrect`.  The `Circ.instantiate` induction on `d`
plugs into `hlow` and gets this for free.

★ THE PROOF IS NOW ASSEMBLY, NOT ARGUMENT.  It used to re-derive the transport by hand; it is now
exactly three moves, each a named generic rule:

* `Interp.eq_comap` — the reader is certified at its OWN configuration type `SegCfg` with entry
  state `SegCfg.st`, and the caller's interpretation merely AGREES with it after reindexing along
  `cf`.  That is what `hst` says, and `Contract.Transfer` §1b turns it into an `Interp` equality
  carrying every obligation family at once.
* `FunctionalCorrect.comap` — move the reader's certificate from `SegCfg` to `Cfg`.
* `functionalCorrect_of_weld` — ride the weld onto the program.

`hst` is the only GE2021-specific ingredient left, and it is a statement about layouts, not about
circuits. -/
theorem functionalCorrect_of_lowersToReader {Cfg : Type}
    (env : VarEnv) (aenv : ArrEnv) (inState : Cfg → CircIR.DState)
    (cf : Cfg → SegCfg) (prog : Cfg → Circ)
    (hfrag : ∀ c, mzFragment (prog c) = true)
    (hst : ∀ c, (cf c).st = (inState c).1)
    (hlow : ∀ c, LowersToReader env aenv (prog c) (cf c)) :
    FunctionalCorrect (CircIR.denoteInterp env aenv inState)
      (fun c => SegPre (cf c) ∧ (cf c).st (cf c).ctrl = true)
      (fun c t => decodeWord (cf c) (Prod.fst t)) (fun c => (cf c).word % 2 ^ (cf c).W)
      prog := by
  have hI : EGateIR.interp (fun c => (inState c).1) = (EGateIR.interp SegCfg.st).comap cf :=
    Interp.eq_comap cf (fun _ _ => rfl) (fun c => (hst c).symm)
  refine functionalCorrect_of_weld env aenv inState _ prog (fun c => (cf c).impl)
    (fun c => decodeWord (cf c)) (fun c => (cf c).word % 2 ^ (cf c).W)
    (fun c _ => hfrag c) (weld_of_lowersToReader (fun c _ => hlow c)) ?_
  rw [hI]
  exact functionalCorrect_reader.comap cf

end FormalRV.Shor.ProgramAdapters.GE2021QROMForall

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.egate_functionalCorrect3
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.segProg_functionalCorrect
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.functionalCorrect_of_lowersToReader
