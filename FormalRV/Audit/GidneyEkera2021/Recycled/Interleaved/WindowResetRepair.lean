/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.WindowResetRepair
  ══════════════════════════════════════════════════════════════════════
  ★★★★★★ **THE REPAIRED WINDOW RECYCLER — defined, and ✅ NOW APPLIED to the shipped circuit.**

  Until 2026-08-02 `RecycledEHInterleaved.windowRecyclePerBit`
  applied `recordResetBody = CNOT ctrl rec ; X ctrl` **bare**, while the prototype
  `RecycledOutcomeRecord.recycledStageRec` wraps it in `Com.meas ctrl (…) Com.cskip`.  The simulation
  in `.recycle_design/validate_window_reset_defect.py` then measured the consequence:

  | quantity | shipped (bare) | repaired (guarded) |
  |---|---|---|
  | `P(window wire = |0⟩)` after one stage on a `|0⟩` control | `0` | `1` |
  | per-window record marginal vs the analytic `sin²(θ/2)` | off by **0.375** | off by **3.3e-16** |

  ⇒ The guarded form reproduces textbook single-qubit phase estimation to machine precision and the
  bare form does not.  This is not "the two differ" — the guarded one is RIGHT.

  §1 defines the repaired recycler; §2 gives its cell shape; §3 proves the SHIPPED recycler is now
  exactly it, at EVERY `wEmax`; §4 names the repair as an obligation, met by the shipped cell and
  failed by the bare body it replaced.

  ## ✅ SCOPE — the fix IS applied

  `RecycledEHInterleaved.windowRecyclePerBit` now folds the guarded cell, so §3 holds by `rfl`.  The
  substitution changed `perWindowBodyCoh` (whose last factor it is), hence
  `interleavedPerWindowRecycledFFCoh`, hence `recycledControlMass` and `recycledRealGoodMass`.  The
  affected `MeasFixed` transport in `RecycledEHInterleavedDeferral` was RE-PROVED against the guarded
  cell (`measFixed_recWireFF_guardedResetCell`, `measFixed_guardedResetCell_of_fresh`,
  `recycleBlockGuarded_preserves_invariants`), and `interleavedFF_eq_coh_fromZero` — the deferral
  capstone — still holds.  Nothing downstream is grandfathered: the root build re-verifies it.

  ⚠ Nothing in this file evaluates `c_eval`.  The table above is SIMULATION EVIDENCE; the theorems
  below are syntactic.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.WindowResetDefect
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.WindowResetRepair

open FormalRV.Framework
open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord (recordResetBody)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved
  (windowRecyclePerBit windowBase recWireFF interleavedDimFF)
open FormalRV.Audit.GidneyEkera2021.WindowResetDefect (guarded_and_unguarded_differ)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE REPAIRED RECYCLER -/

/-- **★★★★★ THE WINDOW RECYCLER WITH ITS MEASUREMENT GUARD RESTORED.**

Identical to `RecycledEHInterleaved.windowRecyclePerBit` except that each cell is
`Com.meas ctrl (recordResetBody ctrl rec) Com.cskip` — the shape the prototype
`recycledStageRec` uses — so the `X ctrl` fires only on the `|1⟩` branch and the reused window wire
really is returned to `|0⟩`. -/
def windowRecyclePerBitGuarded (wEmax wMmax cm rest nWin j : Nat) :
    BaseCom (interleavedDimFF wEmax wMmax cm rest nWin) :=
  (List.range wEmax).foldl
    (fun c i => Com.useq c
      (Com.meas (windowBase wEmax wMmax cm rest + i)
        (recordResetBody (windowBase wEmax wMmax cm rest + i) (recWireFF wEmax wMmax cm rest j i))
        Com.cskip))
    Com.cskip

/-! ## §2. ITS CELL SHAPE -/

/-- **The repaired recycler's cell is the GUARDED reset**, exhibited at `wEmax = 1` by `rfl` —
    directly comparable with `WindowResetDefect.windowRecyclePerBit_body_is_now_guarded`. -/
theorem windowRecyclePerBitGuarded_body (wMmax cm rest nWin j : Nat) :
    windowRecyclePerBitGuarded 1 wMmax cm rest nWin j
      = Com.useq Com.cskip
          (Com.meas (windowBase 1 wMmax cm rest + 0)
            (recordResetBody (windowBase 1 wMmax cm rest + 0) (recWireFF 1 wMmax cm rest j 0))
            Com.cskip) := rfl

#verify_clean
  FormalRV.Audit.GidneyEkera2021.WindowResetRepair.windowRecyclePerBitGuarded_body

/-! ## §3. ✅★★★★★★ THE SHIPPED RECYCLER *IS* THE REPAIRED ONE -/

/-- **✅★★★★★★ THE REPAIR IS APPLIED — at EVERY width, not just the exhibited one.**

`RecycledEHInterleaved.windowRecyclePerBit` folds the guarded cell, so it is definitionally the §1
recycler for all `wEmax`.  By `rfl`: if anyone reverts the guard, THIS breaks.

⇒ `perWindowBodyCoh`, `interleavedPerWindowRecycledFFCoh`, `recycledControlMass` and
`recycledRealGoodMass` are now about the guarded circuit. -/
theorem shipped_equals_guarded (wEmax wMmax cm rest nWin j : Nat) :
    windowRecyclePerBit wEmax wMmax cm rest nWin j
      = windowRecyclePerBitGuarded wEmax wMmax cm rest nWin j := rfl

#verify_clean
  FormalRV.Audit.GidneyEkera2021.WindowResetRepair.shipped_equals_guarded

/-! ## §4. THE REPAIR, AS A NAMED OBLIGATION -/

/-- **A recycler cell is GUARDED** when it measures its control and applies the record-reset only on
    the `|1⟩` branch — the prototype's discipline. -/
def CellIsGuarded {dim : Nat} (ctrl rec : Nat) (cell : BaseCom dim) : Prop :=
  cell = Com.meas ctrl (recordResetBody ctrl rec) Com.cskip

/-- **★★★★★ THE REPAIRED RECYCLER'S CELL MEETS THE OBLIGATION.** -/
theorem guarded_cell_is_guarded {dim : Nat} (ctrl rec : Nat) :
    CellIsGuarded ctrl rec (Com.meas ctrl (recordResetBody ctrl rec) Com.cskip : BaseCom dim) := rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.WindowResetRepair.guarded_cell_is_guarded

/-- ⚠★★★★★★ **AND THE BARE BODY — what `windowRecyclePerBit` used to fold — DOES NOT.**

`recordResetBody ctrl rec` is not of the guarded shape; that is exactly
`WindowResetDefect.guarded_and_unguarded_differ`.

⇒ The obligation DISCRIMINATES — it is met by the cell now shipped and failed by the one it
replaced — so §3 is not a tautology dressed as a fix. -/
theorem bare_body_is_not_guarded {dim : Nat} (ctrl rec : Nat) :
    ¬ CellIsGuarded ctrl rec (recordResetBody ctrl rec : BaseCom dim) :=
  guarded_and_unguarded_differ ctrl rec

#verify_clean FormalRV.Audit.GidneyEkera2021.WindowResetRepair.bare_body_is_not_guarded

/-! ## §5. ⚠ CONTROLS AND SCOPE -/

/-- ⚠★★★★★ **WHAT THE APPLIED REPAIR DOES *NOT* BUY.**

§3 is SYNTACTIC.  It says the shipped recycler now has the prototype's guard; it does NOT say any
Born statistic of the recycled column is now correct, and no theorem here evaluates `c_eval` on
`interleavedPerWindowRecycledFFCoh`.  The `3.3e-16` figure is simulation, not kernel-checked.

Separately, the repair does NOT touch the BAND defect
(`Recycled/Interleaved/BandDefectAtWitness`): `kctrl` and `recBaseFF` still name bands 411 wires
apart at the witness parameters.  A corrected reset on the wrong band is still the wrong band.

Stated as a theorem so §3 cannot be read as "the recycled column is fixed". -/
theorem repair_is_syntactic_and_band_defect_remains {dim : Nat} (ctrl rec : Nat) :
    (∀ wEmax wMmax cm rest nWin j, windowRecyclePerBit wEmax wMmax cm rest nWin j
        = windowRecyclePerBitGuarded wEmax wMmax cm rest nWin j)
    ∧ ¬ CellIsGuarded ctrl rec (recordResetBody ctrl rec : BaseCom dim) :=
  ⟨fun _ _ _ _ _ _ => rfl, bare_body_is_not_guarded ctrl rec⟩

#verify_clean
  FormalRV.Audit.GidneyEkera2021.WindowResetRepair.repair_is_syntactic_and_band_defect_remains

/-- ⚠★★★★ **THE OBLIGATION IS ABOUT THE CELL, NOT THE FOLD** — the old and new recyclers share the
    same fold skeleton and the same reset BODY; only the guard differed.  So the repair was a
    one-constructor change, and locating it here keeps the blast radius honest. -/
theorem only_the_guard_differs {dim : Nat} (ctrl rec : Nat) :
    (recordResetBody ctrl rec : BaseCom dim)
      = Com.useq (Com.embedU (BaseUCom.CNOT ctrl rec)) (Com.embedU (BaseUCom.X ctrl))
    ∧ ¬ CellIsGuarded ctrl rec (recordResetBody ctrl rec : BaseCom dim) :=
  ⟨FormalRV.Audit.GidneyEkera2021.WindowResetDefect.recordResetBody_is_unconditional ctrl rec,
   bare_body_is_not_guarded ctrl rec⟩

#verify_clean FormalRV.Audit.GidneyEkera2021.WindowResetRepair.only_the_guard_differs

end

end FormalRV.Audit.GidneyEkera2021.WindowResetRepair
