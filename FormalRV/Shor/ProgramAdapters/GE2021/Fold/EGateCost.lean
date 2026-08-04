/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.EGateCost
  ───────────────────────────────────────────────────
  CERTIFICATE tier.  The window fold's Toffoli count **on the EGate rail** — the route that does
  NOT wait on the QROM's ∀-depth theory.

  ## Why this exists alongside `Fold/Cost.lean`

  `Fold/Cost.lean` counts in `Circ.costN?`, the AST-native vector model.  That is the right model
  for the paper's ledger, and its per-window hypothesis is discharged only by expanding the window
  body — which at symbolic `w` is blocked on plan item 17 (`Circ.expand` provably cannot resolve
  `unaryQROMSeg`; `Circ.instantiate` can, but only at concrete parameters).

  This module counts the same fold in `EGate.tcount`, where the per-window hypothesis has an
  entirely different discharger: `MeasUncomputeAt.toffoli_unaryQROMAt` and `tcount_unaryQROMAt` are
  ALREADY ∀-parameter on that rail.  So the two routes are blocked on different things, and stating
  both is not duplication — it is the difference between "waiting on item 17" and "not".

  ## The definitional coincidence that makes it three lines

  `CircEGateBridge.toEGate_forRange_foldl_map` (added this session) says

      toEGate env aenv (.forRange v lo hi b)
        = ((List.range n).map (fun k => toEGate ((v, lo.eval + k) :: env) aenv b)).foldl
            EGate.seq (EGate.base Gate.I)

  and `Shor.WindowedComposed.seqAll gs = gs.foldl EGate.seq (EGate.base Gate.I)` — the SAME term.
  So the frozen program's loop IS `seqAll` of its mapped bodies, definitionally, and
  `tcount_seqAll_const` / `tcount_foldl_seq_const` apply with no unfolding on the consumer's side.
  That is exactly what plan §3's Arm-A row "resource (EGate acceptance shape)" predicted, and it
  could not be used until the loop rule existed.

  ## ⚠ A T-COUNT, not a Toffoli count — and the two are NOT interconvertible

  `EGate.tcount` scores `CCX ↦ 7` (`Core/Gate.lean:51`).  `Gate`/`EGate` have no Toffoli counter,
  and dividing by 7 is illegal in any program containing rotations.  There is also provably no
  bridge between `Circ.costN?` and `EGate.tcount`: `toGate`/`toEGate` DROP a `Circ.ctrl` while
  `costN?` RAISES the gate class under it.  So this module's numbers must never be quoted against
  the paper's Toffoli ledger — `Fold/Cost.lean` is the module for that.  §3 states the gap.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Bodies
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateBridge
import FormalRV.Shor.WindowedComposed
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldEGateCost

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.ProgramAdapters.GE2021FoldBodies
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.WindowedComposed (seqAll tcount_seqAll_const tcount_foldl_seq_const)

set_option autoImplicit false

/-! ## §1. The fold IS `seqAll` -/

/-- **★ The frozen program's window loop lowers to `WindowedComposed.seqAll`** — definitionally, so
the ~20 `seqAll` theorems apply to it with nothing to re-prove.  This is the identification plan §3
Arm A names and that no lemma could state before `toEGate_forRange_foldl_map`. -/
theorem toEGate_mulAddFold_seqAll (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (laB : Circ) :
    toEGate env aenv (mulAddFold numWinE laB)
      = seqAll ((List.range (numWinE.eval env aenv)).map
          (fun k => toEGate (("k", (0 : Nat) + k) :: env) aenv laB)) :=
  -- `seqAll` IS the fold, `(lit 0).eval = 0`, and `n - 0` reduces to `n`, so this is the bridge
  -- lemma verbatim.  ⚠ do NOT close it with `simpa`: simp normalises `0 + k` to `k` in the GOAL
  -- only, leaving the binder spellings different on the two sides.
  toEGate_forRange_foldl_map env aenv "k" (.lit 0) numWinE laB

/-! ## §2. ★ The T-count, at ALL parameters -/

/-- **★ The window fold's T-count is `numWin · c`**, given a constant per-window T-count.

⚠ Unlike `Fold/Cost.lean`'s `mulAddFold_toff`, this does NOT wait on plan item 17: the per-window
hypothesis is about `EGate.tcount` of the lowered body, and `MeasUncomputeAt.tcount_unaryQROMAt` /
`toffoli_unaryQROMAt` are already ∀-parameter on that rail. -/
theorem mulAddFold_tcount (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (laB : Circ) (c : Nat)
    (hbody : ∀ k, EGate.tcount (toEGate (("k", (0 : Nat) + k) :: env) aenv laB) = c) :
    EGate.tcount (toEGate env aenv (mulAddFold numWinE laB))
      = numWinE.eval env aenv * c := by
  rw [toEGate_mulAddFold_seqAll]
  rw [tcount_seqAll_const _ c ?hmem]
  · rw [List.length_map, List.length_range]
  · intro g hg
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
    exact hbody k

/-- The two-pass multiplication doubles it — `toEGate` of a `.seq` off the measure peephole is
componentwise, and `EGate.tcount` is additive over `seq`. -/
theorem mulSeq_tcount (env : VarEnv) (aenv : ArrEnv) (pass0 pass1 : Circ) (c0 c1 : Nat)
    (hpeep : mzPeep? (Circ.seq pass0 pass1) = none)
    (h0 : EGate.tcount (toEGate env aenv pass0) = c0)
    (h1 : EGate.tcount (toEGate env aenv pass1) = c1) :
    EGate.tcount (toEGate env aenv (mulSeq pass0 pass1)) = c0 + c1 := by
  show EGate.tcount (toEGate env aenv (Circ.seq pass0 pass1)) = _
  rw [toEGate_seq env aenv pass0 pass1 hpeep]
  show EGate.tcount (toEGate env aenv pass0) + EGate.tcount (toEGate env aenv pass1) = _
  rw [h0, h1]

/-! ## §3. ⚠ THE GAP between this rail and the paper's ledger, stated

`EGate.tcount` scores a `CCX` as 7 and has no Toffoli field at all.  So a number proved here is a
T-count, and the paper's `ToffoliCount` is not `tcount / 7` in any program containing rotations —
the semi-classical QFT is nothing but rotations.  Recorded as a Prop rather than a comment. -/

/-- **A single Toffoli costs 7 on this rail and 1 in the paper's ledger.**  The two models
disagree by construction, and `Fold/Cost.lean` is the one that answers the paper. -/
theorem tcount_ccx_is_seven : EGate.tcount (EGate.base (Gate.CCX 0 1 2)) = 7 := rfl

/-- …while the AST-native model books the same gate as `toff = 1` (and `t = 7`).  So the rails
carry different information and neither is derivable from the other by a scalar. -/
theorem costN_ccx_is_one_toffoli :
    ((Circ.CCX (.lit 0) (.lit 1) (.lit 2)).costN? 0 [] []).map (·.toff) = some 1 := rfl

/-! ## §4. ANTI-VACUITY — the rule fires, and the `.call` trap is exhibited -/

/-- **★ The rule FIRES on a real loop**: three windows, each one Toffoli, gives `3 · 7 = 21`. -/
theorem mulAddFold_tcount_witness :
    EGate.tcount (toEGate [] [] (mulAddFold (.lit 3) (Circ.CCX (.lit 0) (.lit 1) (.lit 2))))
      = 3 * 7 := by
  refine mulAddFold_tcount [] [] (.lit 3) _ 7 (fun _ => rfl)

/-- …and the count is not zero, so §2 is not a theorem about an empty loop. -/
theorem mulAddFold_tcount_witness_pos :
    0 < EGate.tcount (toEGate [] [] (mulAddFold (.lit 3) (Circ.CCX (.lit 0) (.lit 1) (.lit 2)))) := by
  rw [mulAddFold_tcount_witness]; omega

/-- **★ THE `.call` TRAP on this rail too.**  `toEGate` sends an un-inlined `Circ.call` to
`base I`, whose T-count is 0, so the fold over the SHIPPED window body counts ZERO at every trip
count.  Any use of §2 must be paired with `hasCall = false`. -/
theorem shipped_fold_tcount_is_zero (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr)
    (wE WE bitsE gSepE pieceLenE qStartE mE tSizeE ctrlE cbE : GExpr) :
    EGate.tcount (toEGate env aenv
        (mulAddFold numWinE
          (laCall wE WE bitsE gSepE pieceLenE qStartE mE numWinE tSizeE ctrlE cbE)))
      = numWinE.eval env aenv * 0 :=
  mulAddFold_tcount env aenv numWinE _ 0 (fun _ => rfl)

end FormalRV.Shor.ProgramAdapters.GE2021FoldEGateCost

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldEGateCost.toEGate_mulAddFold_seqAll
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldEGateCost.mulAddFold_tcount
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldEGateCost.mulSeq_tcount
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldEGateCost.tcount_ccx_is_seven
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldEGateCost.costN_ccx_is_one_toffoli
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldEGateCost.mulAddFold_tcount_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldEGateCost.mulAddFold_tcount_witness_pos
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldEGateCost.shipped_fold_tcount_is_zero
