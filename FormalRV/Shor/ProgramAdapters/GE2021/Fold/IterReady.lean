/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.IterReady
  ═══════════════════════════════════════════════════
  CERTIFICATE tier.  ★★ **`WindowInv.iter_ready` through the UNLOOKUP** — the one stage of the window
  body that had no coverage at all.

  ## The gap this closes

  `IterReadyAt` had a supplier for two of the window's three stages and none for the third:

  | stage | supplier |
  |---|---|
  | read (`qromXE`) | `LookupAdd/Functional.iterReady_after_read` |
  | add (`rwAdder`) | `Runway/Workspace.rwAdder_preserves_IterReadyAt` |
  | release (`unlkAt`) | ✘ — `grep IterReady GE2021/Unlookup/` returned NOTHING |

  ## Why it is cheap, and what that says about the predicate

  `iterReadyAt_iff` (`Runway/Workspace.lean:83-88`) is `Iff.rfl`: the predicate is *literally* a
  conjunction over `m < k` of two wire readings — the piece's carry-in ancilla at
  `segBase gSep m + q` and its addend top bit at `cuccaroAdder.addendIdx (segBase gSep m) gSep + q`.
  So preserving it is not an invariant argument at all; it is a FRAME at `2k` specific wires, and
  `unlkAt_frame_at` already frames anything below the address zone that is not a word position.

  That is worth stating explicitly, because the same reduction does NOT work for the sibling fields.
  `word_clean` is destroyed and re-established inside the window, so it needs a value theorem;
  `no_overflow` bounds a running SUM, so no frame can reach it.  A field being "obviously
  preserved" is a property of how the predicate is defined, not of the gadget — `IterReadyAt` is
  frame-reducible because it is pointwise, and that is exactly why `iterReadyAt_iff` is `Iff.rfl`.

  ## Scope

  `Circ.denote` only, and only the release stage.  Composing the three stages into a whole-window
  preservation theorem is a separate step: `iterReady_after_read` is NOT ∀-state (it is conditioned
  on `LaPre`), so the composition is not the trivial chaining the table above suggests.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.WorkspaceAt
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Workspace
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldIterReady

open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo
open FormalRV.Contract.CircIR (DState)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace (wAt)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate (IterReadyAt iterReadyAt_iff)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional (segBase)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. The reusable shape — a frame for ACCUMULATOR wires

`unlkAt_frame_at` takes its reset obligation as a bare `∉ wires`.  Every accumulator-side caller
discharges it the same way — the wire is not one of the `W` word positions — so that step is done
once here and never again. -/

/-- **★ The unlookup does not move any accumulator wire.**

Two hypotheses, and they are the two genuinely different kinds of layout fact: `hlt` says the wire is
below the address zone (which separates it from the power-product stages), `hword` says it is not a
word position (which separates it from the measure/reset stages, the only ones that act ON the word).
No third kind is needed, because `flipStage` drives nothing. -/
theorem unlkAt_frame_acc (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE)
    (s : DState) (p : Nat)
    (hlt : p < addrBaseE.eval env [])
    (hword : ∀ j, j < WE.eval env aenv →
      p ≠ wAt env aenv posBaseE posStrideE segLenE segStrideE j) :
    (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE) s).1 p
      = s.1 p :=
  unlkAt_frame_at env aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE
    H s p hlt (resetStage_notMem_wires env aenv WE posBaseE posStrideE segLenE segStrideE p hword)

/-! ## §2. ★★ THE PRESERVATION

`iterReadyAt_iff` is `Iff.rfl`, so this is `intro m` followed by two applications of §1. -/

/-- **★★ The unlookup re-establishes `IterReadyAt` — from ANY state that satisfies it.**

The ∀-state quantification is the load-bearing part, and it is what `rwAdder_preserves_IterReadyAt`
also has: `mulAddFold_accumulates_inv`'s `hpres` demands preservation from an arbitrary state, not
from the gadget's declared entry state.  The read stage's supplier does NOT have it, which is where
the whole-window composition will have to do real work. -/
theorem unlkAt_preserves_IterReadyAt (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE)
    (gSep q k : Nat) (s : DState)
    (hlt : ∀ m, m < k →
      segBase gSep m + q < addrBaseE.eval env []
      ∧ cuccaroAdder.addendIdx (segBase gSep m) gSep + q < addrBaseE.eval env [])
    (hword : ∀ m, m < k → ∀ j, j < WE.eval env aenv →
      segBase gSep m + q ≠ wAt env aenv posBaseE posStrideE segLenE segStrideE j
      ∧ cuccaroAdder.addendIdx (segBase gSep m) gSep + q
          ≠ wAt env aenv posBaseE posStrideE segLenE segStrideE j)
    (h : IterReadyAt gSep q k s.1) :
    IterReadyAt gSep q k
      (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE) s).1 := by
  rw [iterReadyAt_iff] at h ⊢
  intro m hm
  obtain ⟨hc, ha⟩ := h m hm
  obtain ⟨hlt1, hlt2⟩ := hlt m hm
  refine ⟨?_, ?_⟩
  · rw [unlkAt_frame_acc env aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE
      ppHighE H s _ hlt1 (fun j hj => (hword m hm j hj).1)]
    exact hc
  · rw [unlkAt_frame_acc env aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE
      ppHighE H s _ hlt2 (fun j hj => (hword m hm j hj).2)]
    exact ha

/-! ## §3. ★ ANTI-VACUITY

`IterReadyAt gSep q 0 f` is `∀ m, m < 0 → …`, i.e. TRUE of every state.  So §2 at `k = 0` is a
theorem about nothing, and a reader is entitled to know that the `k` it is used at is not `0`. -/

/-- ★ **The predicate is vacuous at `k = 0`** — recorded so that any instantiation of §2 has to say
what `k` it uses.  At the shipped parameters (`bits = 6`, `gSep = 3`) the fold runs at
`pieceCount bits gSep = 2`, not `0`. -/
theorem iterReadyAt_zero_is_vacuous (gSep q : Nat) (f : Nat → Bool) : IterReadyAt gSep q 0 f := by
  rw [iterReadyAt_iff]
  intro m hm
  exact absurd hm (Nat.not_lt_zero m)

/-- ★ **…and it is NOT vacuous at `k = 1`**: a state with the carry-in ancilla SET fails it.  So §2
says something at every `k` the fold actually uses. -/
theorem iterReadyAt_one_is_not_vacuous :
    ¬ IterReadyAt 3 0 1 (fun p => decide (p = segBase 3 0)) := by
  rw [iterReadyAt_iff]
  intro h
  have := (h 0 (by decide)).1
  simp at this

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldIterReady.unlkAt_frame_acc
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldIterReady.unlkAt_preserves_IterReadyAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldIterReady.iterReadyAt_zero_is_vacuous
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldIterReady.iterReadyAt_one_is_not_vacuous

end FormalRV.Shor.ProgramAdapters.GE2021FoldIterReady
