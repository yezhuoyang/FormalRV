/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.WorkspaceAt
  ═════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★ **Step 8's workspace column, INSTANTIATED** — the window fold's
  `word_clean` invariant on a body whose regions genuinely depend on the window index.

  ## The structural fact that shapes this module

  A fold body is ONE `Circ` term, evaluated at `("k", 0+k) :: env`.  So anything that must differ
  between windows has to be a `GExpr` mentioning `.var "k"`, not a `Nat`.

  * The UNLOOKUP half qualifies: `unlkAt` takes `GExpr` regions, and `RunwayChain/Bodies` supplies
    exactly the `k`-dependent ones (`rwAddrBaseE`, `rwPpLowE`, `rwPpHighE`).
  * The QROM half does NOT: `QROM/Forall/Lowering.qromX` takes `Nat` layout parameters and injects
    them as `.lit` (`:87-98`).  A fold body containing `qromX` at literal `addrBase` is therefore the
    SAME window repeated — which is the wrong circuit, since window `k` reads window `k`'s address
    zone.  §4 pins that rather than leaving it implicit.

  This module is the half that is reachable anyway, and it is reachable for a reason rather than by
  luck: **`word_clean` comes from the unlookup alone.**  `unlkAt_clears_word_at` drives every word
  wire to `false` from an ARBITRARY entry state, so the prefix — read, add, anything — can stay
  abstract.  §1 states the window with the prefix as a parameter, and the fold instantiates it.

  The VALUE fold is a different matter: there the QROM's output is the whole content, so it is
  blocked on a `GExpr`-parameterised `qromX`.  See §4.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.WorkspaceAt
import FormalRV.Shor.ProgramAdapters.GE2021.RunwayChain.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Lowering
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspaceAt

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace (wAt)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt (PPArgsOK unlkAt_clears_word_at)
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate (rwAdder)
open FormalRV.Shor.ProgramAdapters.GE2021FoldBodies (mulAddFold)
open FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspace (mulAddFold_word_clean)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. THE WINDOW, WITH ITS PREFIX ABSTRACT

`word_clean` is re-established by the release, and the release does not care what ran before it.
Abstracting the prefix is what lets the fold body be a real `k`-dependent term despite `qromX`'s
`Nat` parameters (§4). -/

/-- One window: an arbitrary prefix, the carry-runway add, and the measured release. -/
def windowBody (prog : Circ)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr) : Circ :=
  Circ.seq prog
    (Circ.seq rwAdder
      (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE))

/-- **★★ One window clears the word register, whatever ran before the release.** -/
theorem windowBody_word_clean_at (env : VarEnv) (aenv : ArrEnv) (prog : Circ)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE)
    (s : DState) (j : Nat)
    (hj : j < WE.eval env aenv)
    (hinj : ∀ a b, a < WE.eval env aenv → b < WE.eval env aenv →
      wAt env aenv posBaseE posStrideE segLenE segStrideE a
        = wAt env aenv posBaseE posStrideE segLenE segStrideE b → a = b)
    (hlt : wAt env aenv posBaseE posStrideE segLenE segStrideE j < addrBaseE.eval env []) :
    (Circ.denote env aenv
        (windowBody prog WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)
        s).1 (wAt env aenv posBaseE posStrideE segLenE segStrideE j) = false := by
  show (Circ.denote env aenv
      (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)
      (Circ.denote env aenv rwAdder (Circ.denote env aenv prog s))).1 _ = false
  exact unlkAt_clears_word_at env aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE
    ppLowE ppHighE tOffE H _ j hj hinj hlt

/-! ## §2. ★★★ THE FOLD

Five hypotheses, all ∀-`k` and all about the LAYOUT rather than about term footprints — which is
what the substitution thread bought.  ⚠ They are quantified over EVERY `k`, not only `k < numWin`:
`Fold/Workspace.mulAddFold_preserves` inherits `foldl_invariant`'s unrestricted step, and that is
sound here because the window's obligations get EASIER as `k` grows (window `k`'s address zone moves
up, so the word stays below it). -/

/-- **★★★ The window fold preserves `word_clean`**, with the per-window body's regions depending on
the window index.

`hpos` is the fold's real content: the output layout does NOT depend on `k`, i.e. **the windows share
one output register**.  That is exactly why `word_clean` has to be an invariant rather than a
frame — each window dirties the shared register and the release cleans it again. -/
theorem foldWindow_word_clean (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (prog : Circ)
    (WE posBaseE posStrideE segLenE segStrideE wE : GExpr)
    (addrBaseK ppLowK ppHighK tOffK : GExpr) (pos : Nat → Nat) (W : Nat)
    (hW : ∀ n, WE.eval (("k", n) :: env) aenv = W)
    (hpos : ∀ n j, wAt (("k", n) :: env) aenv posBaseE posStrideE segLenE segStrideE j = pos j)
    (HP : ∀ n, PPArgsOK (("k", n) :: env) wE addrBaseK ppLowK ppHighK)
    (hinj : ∀ a b, a < W → b < W → pos a = pos b → a = b)
    (hlt : ∀ n j, j < W → pos j < addrBaseK.eval (("k", n) :: env) []) :
    ∀ s, (∀ j, j < W → s.1 (pos j) = false) →
      ∀ j, j < W →
        (Circ.denote env aenv (mulAddFold numWinE
          (windowBody prog WE posBaseE posStrideE segLenE segStrideE wE addrBaseK ppLowK ppHighK
            tOffK))
          s).1 (pos j) = false := by
  refine mulAddFold_word_clean env aenv numWinE _ pos W (fun t k j hj => ?_)
  have hjW : j < WE.eval (("k", (0 : Nat) + k) :: env) aenv := by rw [hW]; exact hj
  have := windowBody_word_clean_at (("k", (0 : Nat) + k) :: env) aenv prog WE posBaseE posStrideE
    segLenE segStrideE wE addrBaseK ppLowK ppHighK tOffK (HP _) t j hjW
    (fun a b ha hb hab => by
      refine hinj a b ?_ ?_ ?_
      · rw [hW] at ha; exact ha
      · rw [hW] at hb; exact hb
      · rw [← hpos ((0 : Nat) + k) a, ← hpos ((0 : Nat) + k) b]; exact hab)
    (by rw [hpos]; exact hlt ((0 : Nat) + k) j hj)
  rw [hpos] at this
  exact this

/-! ## §3. ANTI-VACUITY — the body is `k`-DEPENDENT

`Fold/Workspace.shipped_fold_denote_is_identity` already proves that a fold of the SHIPPED
(un-inlined) `.call` body moves nothing.  The complementary risk here is subtler: a fold whose body
is expanded but `k`-INDEPENDENT is a real circuit that runs the same window `numWin` times, which is
equally wrong.  §3 pins that the regions actually move. -/

/-- **★ Window `k`'s address zone really depends on `k`.**  At the shipped `w = 3` the stride is
`2·3 + 2^1 + 2^2 = 12`, so consecutive windows are 12 wires apart — not the same wires. -/
theorem window_regions_move :
    (FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies.rwAddrBaseE
      (.lit 6) (.lit 3) (.lit 4) (.lit 0) (.lit 3) (.lit 0)).eval [] []
      ≠ (FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies.rwAddrBaseE
      (.lit 6) (.lit 3) (.lit 4) (.lit 0) (.lit 3) (.lit 1)).eval [] []
    ∧ (FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies.rwAddrBaseE
      (.lit 6) (.lit 3) (.lit 4) (.lit 0) (.lit 3) (.lit 1)).eval [] []
      - (FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies.rwAddrBaseE
      (.lit 6) (.lit 3) (.lit 4) (.lit 0) (.lit 3) (.lit 0)).eval [] [] = 12 := by
  constructor <;> decide

/-! ## §4. ⚠ WHY THE VALUE FOLD IS NOT HERE — a structural blocker, pinned

`QROM/Forall/Lowering.qromX` takes its layout parameters as `Nat` and injects them as `.lit`.  Inside
`forRange "k"` the body is one term, so a `qromX` in it is FIXED: it reads the same address zone at
every window.  §1 sidesteps that by abstracting the prefix, which is sound for `word_clean` because
the release clears the word from any entry state — but the VALUE fold cannot sidestep it, since the
QROM's output IS the content being accumulated.

So `Fold/Functional.mulAddFold_accumulates` (proved, ∀-parameter) cannot yet be instantiated at the
shipped window body.  What it needs is a `GExpr`-parameterised expansion of the segmented QROM —
`qromX` with `addrBase`/`ancBase`/`posBase`/… as `GExpr` — together with the corresponding
`qromX_eflat` at those arguments.  That is a real piece of work and it is NOT a footprint problem,
so none of the substitution machinery shortens it. -/

/-- **⚠ THE BLOCKER, EXHIBITED.**  `qromX` at literal layout parameters is the same term whatever
the surrounding environment binds `"k"` to — so a fold body containing it reads ONE address zone at
every window. -/
theorem qromX_is_window_independent (n₁ n₂ : Nat) (aenv : ArrEnv) :
    (FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.qromX 5 19 22 2 2 3 9 0 3 900 0).wires
        (("k", n₁) :: []) aenv
      = (FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.qromX 5 19 22 2 2 3 9 0 3 900 0).wires
        (("k", n₂) :: []) aenv := rfl

end FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspaceAt

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspaceAt.windowBody_word_clean_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspaceAt.foldWindow_word_clean
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspaceAt.window_regions_move
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspaceAt.qromX_is_window_independent
