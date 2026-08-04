/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.WorkspaceE
  ═══════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★ **The AT-INDEXED read clears its own ancillas** — `WindowInv.anc_clean`'s
  own-window leg, on the `Circ.denote` rail.

  ## Why `qromX_resetSafe` was not already this

  `QROM/Forall/Workspace.qromX_resetSafe` proves exactly this content for `qromX` — the read at
  `Nat` arguments.  It cannot be used inside the modexp fold, and the reason is a theorem, not a
  technicality: `Fold/WorkspaceAt.qromX_is_window_independent` is proved by `rfl`, i.e. `qromX`'s
  term does not depend on the window index at all.  A fold body must be the `GExpr`-argument
  `qromXE`, whose window-dependence is likewise a theorem
  (`LoweringE.qromXE_is_window_dependent`, `by decide` at two windows).

  ## What this costs, and why it is short

  Nothing new is proved about the AND-tree.  The whole content is
  `unaryQROMAt_anc_cleared` (`Shor/MeasUncomputeAt.lean:223`), which is ∀-depth, ∀-state and
  hypothesis-free, and the three links that carry it across:

  | link | supplies |
  |---|---|
  | `qromXE_mzFragment` (`LoweringE.lean:243`) | the measured-fragment guard, ∀ `d`, no hypotheses |
  | `qromXE_lowersToReader` (`LoweringE.lean:228`) | the weld to the certified reader, ∀ `d` |
  | `denote_eq_reader_of_lowersToReader` (`Shipped/Lowering.lean:112`) | `Circ.denote` = `EGate.applyNat c.impl` |
  | `SegCfg.impl` (`QROM/Config.lean:83`) | `c.impl` IS `unaryQROMAt …`, by `rfl` |

  Its three side conditions are the SAME three `qromXE_toEGate` already needs — `"j"` free in none
  of `tOffE`, `ancBaseE`, `ctrlE` — decidable properties of the argument expressions, not of the
  state.

  ## Scope — this is ONE of three legs, and it is not the hard one

  `WindowInv.anc_clean` asks that EVERY window's ancillas are clean at the window body's EXIT.  The
  body is `qromXE ⨾ rwAdder ⨾ unlkAt`, so this module supplies the first factor only, and only for
  the RUNNING window.  The other two factors need frames, and the other windows need frames from
  all three factors.  Do not read this as closing the field.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.LoweringE
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Lowering
import FormalRV.Shor.MeasUncomputeAt
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForallWorkspaceE

open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo
open FormalRV.Contract
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering (cfgOf)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (denote_eq_reader_of_lowersToReader)
open FormalRV.Shor.MeasUncomputeAt (unaryQROMAt unaryQROMAt_anc_cleared)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. ★★ THE CLEARING -/

/-- **★★ The window-indexed QROM read leaves every AND-tree ancilla at `0`** — from ANY input
state, at every depth.

∀-state is the load-bearing quantifier, exactly as in `rwAdder_preserves_IterReadyAt`: a fold's
per-iteration obligation is discharged at whatever state the previous windows produced, never at the
gadget's declared entry state. -/
theorem qromXE_anc_cleared (W posBase posStride segLen segStride : Nat)
    (addrBaseE ancBaseE tOffE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hjt : "j" ∉ tOffE.freeVars []) (hja : "j" ∉ ancBaseE.freeVars [])
    (d : Nat) (ctrlE : GExpr) (hjc : "j" ∉ ctrlE.freeVars []) (base : Nat)
    (s : CircIR.DState) (i : Nat) (hi : i < d) :
    (Circ.denote env aenv
        (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE d ctrlE base) s).1
      (ancBaseE.eval env aenv + i) = false := by
  rw [denote_eq_reader_of_lowersToReader env aenv _
    (cfgOf W (addrBaseE.eval env aenv) (ancBaseE.eval env aenv) posBase posStride segLen
      segStride (tOffE.eval env aenv) aenv d (ctrlE.eval env aenv) base s.1)
    (qromXE_mzFragment W posBase posStride segLen segStride addrBaseE ancBaseE tOffE d ctrlE base)
    (qromXE_lowersToReader W posBase posStride segLen segStride addrBaseE ancBaseE tOffE env aenv
      hjt hja d ctrlE hjc base s.1) s]
  exact unaryQROMAt_anc_cleared _ _ _ _ _ d (ctrlE.eval env aenv) base s.1 i hi

/-! ## §2. ★ ANTI-VACUITY

`i < d` is empty at `d = 0`, so §1 at depth `0` is a theorem about nothing.  The sibling module
`QROM/Forall/Workspace.reset_role_inhabited` records the same hazard for `qromX` and exhibits a
depth; this does the same on the `denote` rail. -/

/-- ★ **The read really drives the ancilla it then clears**, at the LIVE parameters.

`QROM/Live/Config.liveEnv` is the real call site: `d = 3, W = 5, addrBase = 19, ancBase = 22,
posBase = 2, posStride = 2, segLen = 3, segStride = 9, ctrl = 900, base = 0, tOff = 0`.  Wire `22`
is in the read's write set there, so §1 is not the observation that a gadget which touches nothing
leaves everything at its initial value.

This is the control the `d = 0` hazard actually needs: `i < d` empty is one way to be vacuous, and
"the gadget is `skip`" is the other.

⚠ Corrected 2026-07-29 by an adversarial pass: first stated at `W = 3, posStride = 3, segLen = 4,
segStride = 12, d = 2, ctrl = 18` — six of eleven arguments wrong, including `d`, which is the very
parameter the anti-vacuity argument turns on.  A control at numbers the program never uses proves
nothing about the program. -/
theorem qromXE_really_drives_its_ancilla :
    (22 : Nat) ∈ (qromXE 5 2 2 3 9 (.lit 19) (.lit 22) (.lit 0) 3 (.lit 900) 0).writeWires [] [] := by
  decide

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallWorkspaceE.qromXE_anc_cleared
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallWorkspaceE.qromXE_really_drives_its_ancilla

end FormalRV.Shor.ProgramAdapters.GE2021QROMForallWorkspaceE
