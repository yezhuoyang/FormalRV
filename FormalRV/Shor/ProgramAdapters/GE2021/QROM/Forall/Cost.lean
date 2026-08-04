/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Cost
  ═════════════════════════════════════════════════════
  The COST column for the frozen QROM gadget, at **every address depth**.

  ## Tier

  CERTIFICATE, not SYNTAX — and that is not a naming convenience.  `*.Cost` defaults to SYNTAX
  because a cost is normally a property of the emitted TERM, and SYNTAX may import essentially
  nothing.  Here the cost is transported ACROSS `LowersToReader`, so the module needs the
  certificate; and even a direct induction would need `toEGate_seq` (TRANSLATION).  This is the
  same situation `scripts/check_layering.py` already records for the `QROM/Live/` family, and the
  tier table carries a matching `*.QROM.Forall.*` entry for the same stated reason.

  ## Why it is nearly proof-free

  `MeasUncomputeAt.tcount_unaryQROMAt` / `toffoli_unaryQROMAt` (`MeasUncomputeAt.lean:101,114`)
  are ALREADY ∀-`d` on the `EGate` rail — they never needed the shipped configuration.  What was
  missing was a way to move them onto the frozen PROGRAM.  `Forall/Lowering.lean` gives the `eflat`
  equality and `EGateFlatten.tcount_eq_of_eflat_eq` / `CircEGateRail.toffoli_eq_of_eflat_eq` transport the
  cost across it.  (The Toffoli bridge was already in the tree; only the `tcount` one is new.)

  So: no cost arithmetic is redone here.  The content is the transport.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Lowering
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForallCost

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.ProgramAdapters.EGateFlatten (tcount_eq_of_eflat_eq)
open FormalRV.Shor.ProgramAdapters.CircEGateRail (toffoli_eq_of_eflat_eq)
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (posSeg)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering

set_option autoImplicit false

/-! ## §1. ★★★ THE T-COUNT, at every address depth -/

/-- **★★★ The frozen QROM gadget's T-count is `7 · (2^d − 1)`, ∀ `d`.**

The AND-tree is the whole cost: `2^d − 1` Toffolis, one per internal node, and the leaf CNOT
cascade is T-free.  Transported from `tcount_unaryQROMAt` across `qromX_eflat`. -/
theorem qromX_tcount (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (env : VarEnv) (aenv : ArrEnv) (d ctrl base : Nat) :
    EGate.tcount (toEGate env aenv
        (qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base))
      = 7 * (2 ^ d - 1) := by
  rw [tcount_eq_of_eflat_eq
    (qromX_eflat W addrBase ancBase posBase posStride segLen segStride tOff env aenv d ctrl base)]
  exact tcount_unaryQROMAt _ W _ addrBase ancBase d ctrl base

/-- **★★★ ...hence `2^d − 1` Toffolis, ∀ `d`** — the paper's per-window lookup constant, now on the
frozen program rather than only on the repo circuit. -/
theorem qromX_toffoli (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (env : VarEnv) (aenv : ArrEnv) (d ctrl base : Nat) :
    EGate.toffoli (toEGate env aenv
        (qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base))
      = 2 ^ d - 1 := by
  rw [toffoli_eq_of_eflat_eq
    (qromX_eflat W addrBase ancBase posBase posStride segLen segStride tOff env aenv d ctrl base)]
  exact toffoli_unaryQROMAt _ W _ addrBase ancBase d ctrl base

/-! ## §2. ANTI-VACUITY

A cost theorem is vacuous in a way `#verify_clean` cannot see if the number is `0` — a gadget that
emitted nothing would satisfy §1 at `d = 0`.  Two facts rule that out. -/

/-- **The count is not identically zero and it GROWS with the depth.**  At `d = 10` — GE2021's
actual window width — the gadget costs `1023` Toffolis, so §1 is a claim about a real circuit. -/
theorem toffoli_at_ge2021_width (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (env : VarEnv) (aenv : ArrEnv) (ctrl base : Nat) :
    EGate.toffoli (toEGate env aenv
        (qromX W addrBase ancBase posBase posStride segLen segStride tOff 10 ctrl base))
      = 1023 := by
  rw [qromX_toffoli]; decide

/-- **The `d = 0` case really IS free** — the leaf is a CNOT cascade, which is Clifford. So §1 is
not a constant function dressed up as a formula: it separates the leaf from every node. -/
theorem toffoli_at_leaf_is_zero (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (env : VarEnv) (aenv : ArrEnv) (ctrl base : Nat) :
    EGate.toffoli (toEGate env aenv
        (qromX W addrBase ancBase posBase posStride segLen segStride tOff 0 ctrl base))
      = 0 := by
  rw [qromX_toffoli]; decide

end FormalRV.Shor.ProgramAdapters.GE2021QROMForallCost

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallCost.qromX_tcount
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallCost.qromX_toffoli
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallCost.toffoli_at_ge2021_width
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallCost.toffoli_at_leaf_is_zero
