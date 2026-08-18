/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.Bodies
  ────────────────────────────────────────────────
  SYNTAX tier.  SHARED SUPPORT: the ASTs of Arm A's two fold levels — `gMultiplyAddRw` (window
  fold) and `gMultiplicationRw` (two-pass multiplication) — with `rfl` anchors to the frozen
  program.  **Discharges NO obligation.**

  ## The shape is forced by the `.call` trap, and that is the point

  Both shipped bodies are folds over an un-inlined `Circ.call`:

      gMultiplyAddRw   = forRange "k" 0 numWin (call "gLaRwAt"   [...])
      gMultiplicationRw = call "gMultiplyAddRw" [... 2m ...] ⨾ call "gMultiplyAddRw" [... 2m+1 ...]

  `Circ.wires` has no `.call` arm and `Circ.costN? .call = none` (`GateLang.lean:723`, `:1085`), so
  ANY resource or footprint theorem stated directly about these terms is a true theorem about the
  identity circuit.  §3 proves that rather than warning about it: `laCall_cost_none` and
  `mulAddCall_cost_none` are the refutations.

  The repair is to abstract the CALLEE.  `mulAddFold numWinE laB` takes the loop body as an
  argument, so a caller supplies whatever expanded term it has a certificate for, and the anchor
  `mulAddFold_is_library` pins that the SHIPPED instance of that schema is the frozen gadget.  The
  fold algebra is then provable at all parameters, and the per-window certificate is a hypothesis
  the caller must discharge on a `hasCall = false` term — which is exactly where the QROM's
  ∀-depth count (plan item 17) is the remaining blocker, honestly located.
-/
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldBodies

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. The schemas -/

/-- The window fold's shipped callee: one runway lookup-addition, at window `k`'s own table slice
`tOff = (m·numWin + k)·tSize`.  ⚠ This is a `Circ.call` — see §3. -/
def laCall (wE WE bitsE gSepE pieceLenE qStartE mE numWinE tSizeE ctrlE cbE : GExpr) : Circ :=
  Circ.call "gLaRwAt"
    [wE, WE, bitsE, gSepE, pieceLenE, qStartE, .var "k", ctrlE
    , .mul (.add (.mul mE numWinE) (.var "k")) tSizeE, cbE] MapExpr.idM

/-- **The window fold, with the loop body abstracted.**  `laB` is whatever term the caller holds a
per-window certificate for; the shipped instance is `laCall …`. -/
def mulAddFold (numWinE : GExpr) (laB : Circ) : Circ :=
  Circ.forRange "k" (.lit 0) numWinE laB

/-- One multiplication pass's shipped callee, at table-slice parity `passE` (`2m` for the squaring
pass, `2m+1` for the multiply pass). -/
def mulAddCall (wE WE bitsE gSepE pieceLenE qStartE passE numWinE tSizeE ctrlE cbE : GExpr) :
    Circ :=
  Circ.call "gMultiplyAddRw"
    [wE, WE, bitsE, gSepE, pieceLenE, qStartE, passE, numWinE, tSizeE, ctrlE, cbE] MapExpr.idM

/-- **The multiplication, with both passes abstracted.** -/
def mulSeq (pass0 pass1 : Circ) : Circ := Circ.seq pass0 pass1

/-! ## §2. Anchors — the schemas, at the bare parameter names, ARE the frozen program -/

theorem mulAddFold_is_library :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gMultiplyAddRw").map (·.body))
      = some (mulAddFold (.var "numWin")
          (laCall (.var "w") (.var "W") (.var "bits") (.var "gSep") (.var "pieceLen")
            (.var "qStart") (.var "m") (.var "numWin") (.var "tSize") (.var "ctrl")
            (.var "cb"))) := rfl

theorem mulSeq_is_library :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gMultiplicationRw").map (·.body))
      = some (mulSeq
          (mulAddCall (.var "w") (.var "W") (.var "bits") (.var "gSep") (.var "pieceLen")
            (.var "qStart") (.mul (.lit 2) (.var "m")) (.var "numWin") (.var "tSize")
            (.var "ctrl") (.var "cb"))
          (mulAddCall (.var "w") (.var "W") (.var "bits") (.var "gSep") (.var "pieceLen")
            (.var "qStart") (.add (.mul (.lit 2) (.var "m")) (.lit 1)) (.var "numWin")
            (.var "tSize") (.var "ctrl") (.var "cb"))) := rfl

/-! ## §3. ★ THE `.call` TRAP, PROVED

Not a warning.  These are the refutations that make the abstraction in §1 necessary rather than
stylistic. -/

/-- The shipped window callee IS an un-inlined call. -/
theorem laCall_hasCall (wE WE bitsE gSepE pieceLenE qStartE mE numWinE tSizeE ctrlE cbE : GExpr) :
    (laCall wE WE bitsE gSepE pieceLenE qStartE mE numWinE tSizeE ctrlE cbE).hasCall = true := rfl

/-- **★ …so its cost is `none`.**  A resource theorem about the shipped fold, taken literally,
would be about a circuit that emits nothing. -/
theorem laCall_cost_none (env : VarEnv) (aenv : ArrEnv)
    (wE WE bitsE gSepE pieceLenE qStartE mE numWinE tSizeE ctrlE cbE : GExpr) :
    (laCall wE WE bitsE gSepE pieceLenE qStartE mE numWinE tSizeE ctrlE cbE).costN? 0 env aenv
      = none := rfl

/-- **★ …and it touches NO wires**, which is the same trap in the layout column. -/
theorem laCall_wires_nil (env : VarEnv) (aenv : ArrEnv)
    (wE WE bitsE gSepE pieceLenE qStartE mE numWinE tSizeE ctrlE cbE : GExpr) :
    (laCall wE WE bitsE gSepE pieceLenE qStartE mE numWinE tSizeE ctrlE cbE).wires env aenv
      = [] := rfl

/-- The same, one level up. -/
theorem mulAddCall_cost_none (env : VarEnv) (aenv : ArrEnv)
    (wE WE bitsE gSepE pieceLenE qStartE passE numWinE tSizeE ctrlE cbE : GExpr) :
    (mulAddCall wE WE bitsE gSepE pieceLenE qStartE passE numWinE tSizeE ctrlE cbE).costN? 0
      env aenv = none := rfl

/-- **★ The fold over the SHIPPED callee costs zero at every trip count** — the concrete shape of
the trap.  A `#guard` reporting "0 Toffolis" here would be reporting the truth about nothing. -/
theorem mulAddFold_of_call_cost_zero (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr)
    (wE WE bitsE gSepE pieceLenE qStartE mE tSizeE ctrlE cbE : GExpr)
    (hzero : numWinE.eval env aenv = 0) :
    (mulAddFold numWinE
      (laCall wE WE bitsE gSepE pieceLenE qStartE mE numWinE tSizeE ctrlE cbE)).costN? 0 env aenv
      = some {} := by
  show (List.range _).foldl _ (some ({} : Cost)) = _
  rw [hzero]
  rfl

end FormalRV.Shor.ProgramAdapters.GE2021FoldBodies

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldBodies.mulAddFold_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldBodies.mulSeq_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldBodies.laCall_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldBodies.laCall_cost_none
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldBodies.laCall_wires_nil
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldBodies.mulAddCall_cost_none
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldBodies.mulAddFold_of_call_cost_zero
