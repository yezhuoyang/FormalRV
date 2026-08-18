/-
  FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.WorkspaceAt
  ══════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★ **One whole window re-establishes `word_clean`, ∀-parameter** — the
  footprint hypotheses of `LookupAdd/Workspace.lean` discharged.

  ## What changes

  `laWindow_word_clean` is ∀-parameter in everything except its four `∉ wires` facts, which it takes
  as hypotheses.  `Unlookup/WorkspaceAt.pp_stages_off` supplies exactly those from ONE layout
  inequality plus the decidable `PPArgsOK` bundle, so the window-level obligation reduces to the
  same two things the unlookup level reduced to:

  * the word sits strictly below the address zone (`RunwayChain/Layout.pos_lt_addrBase`);
  * no gadget argument captures a loop binder or reads a table (`decide`).

  Nothing about the read, the add or the release is re-proved: this is one `obtain` and one
  application.

  ## Why the hypotheses survive the read and the add

  `pp_stages_off`'s conclusion is about the ENVIRONMENT — which wires the power-product stages can
  touch — not about the state.  So it holds unchanged at the state the read-and-add leaves behind,
  which is what lets a per-stage footprint fact discharge a whole-window obligation.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.WorkspaceAt
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspaceAt

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (posSeg)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace (wAt)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt (PPArgsOK pp_stages_off)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering (laWindow)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspace (laWindow_word_clean)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. ★★★ THE WINDOW'S WORKSPACE OBLIGATION, ∀-PARAMETER -/

/-- **★★★ After one whole window, every word wire is back to `|0⟩`** — with the four footprint
hypotheses replaced by the single layout fact `pos j < addrBase`.

This is the form the fold of Step 8 consumes: `Fold/Workspace.mulAddFold_word_clean`'s per-window
hypothesis is precisely this statement at window `k`. -/
theorem laWindow_word_clean_at (env : VarEnv) (aenv : ArrEnv)
    (W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE)
    (s : DState) (j : Nat)
    (hj : j < WE.eval env aenv)
    (hinj : ∀ a b, a < WE.eval env aenv → b < WE.eval env aenv →
      wAt env aenv posBaseE posStrideE segLenE segStrideE a
        = wAt env aenv posBaseE posStrideE segLenE segStrideE b → a = b)
    (hlt : wAt env aenv posBaseE posStrideE segLenE segStrideE j < addrBaseE.eval env []) :
    (Circ.denote env aenv
        (laWindow W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1
      (wAt env aenv posBaseE posStrideE segLenE segStrideE j) = false := by
  obtain ⟨h1, h2, h3, h4⟩ := pp_stages_off env aenv wE addrBaseE ppLowE ppHighE H _ hlt
  exact laWindow_word_clean env aenv W addrBase ancBase posBase posStride segLen segStride tOff
    d ctrl base WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE s j
    hj hinj
    h1 h2 h3 h4

/-! ## §2. THE SHIPPED INSTANCE, THROUGH THE ∀-PARAMETER ROUTE

Re-derived from §1 rather than from a `decide`d footprint, so the general theorem is the
load-bearing one and the numerals are only a witness. -/

/-- **★★★ The shipped window re-establishes `word_clean`, from any entry state.** -/
theorem shipped_laWindow_word_clean_at (s : DState) (j : Nat) (hj : j < 5) :
    (Circ.denote FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.envShipped []
        (laWindow 5 19 22 2 2 3 9 0 3 900 0
          (.var "W") (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride")
          (.var "w") (.var "addrBase") (.var "ppLow") (.var "ppHigh") (.var "tOff")) s).1
      (wAt FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.envShipped []
        (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride") j) = false := by
  refine laWindow_word_clean_at _ [] 5 19 22 2 2 3 9 0 3 900 0 _ _ _ _ _ _ _ _ _ _
    FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.shipped_PPArgsOK s j
    (by simpa using hj)
    (fun a b ha hb =>
      FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.shipped_wAt_inj a b
        (by simpa using ha) (by simpa using hb)) ?_
  interval_cases j <;> decide

/-- **★ …and the layout fact §1 rests on is the one `RunwayChain/Layout` proves.**  At the shipped
numbers the five word wires `{2,4,6,11,13}` all sit strictly below `addrBase = 19`, with the
accumulator top at `18` — so the margin is the `+1` guard wire, not slack. -/
theorem shipped_word_below_addrBase :
    ((List.range 5).map (fun j => posSeg 2 9 2 3 j)) = [2, 4, 6, 11, 13]
    ∧ ((List.range 5).map (fun j => posSeg 2 9 2 3 j)).all (fun p => p < 19) = true
    ∧ 2 * (2 * 4 + 1) = 18 := by
  refine ⟨by decide, by decide, by decide⟩

end FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspaceAt

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspaceAt.laWindow_word_clean_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspaceAt.shipped_laWindow_word_clean_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspaceAt.shipped_word_below_addrBase
