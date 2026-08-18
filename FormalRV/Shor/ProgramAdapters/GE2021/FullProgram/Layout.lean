/-
  FormalRV.Shor.ProgramAdapters.GE2021.FullProgram.Layout
  ───────────────────────────────────────────────────────
  SYNTAX tier.  The WIRING column for the WHOLE GE2021 program, `ge2021FullShorInst`.

  ## What this retires

  Three checks that `GE2021Paper.lean` carried only as `#guard`s — an untrusted evaluator run that
  creates no declaration, that `#verify_clean` cannot see, and that a `sorry` could not break
  because there is nothing to break:

  | was | now |
  |---|---|
  | `#guard` "the runway modexp is well-scoped" (`GE2021Paper.lean:709–714`) | `gModExpRw_wellScoped`, a theorem by `rfl` |
  | the `classicalOK` discipline, checked nowhere as a Prop | `ge2021FullShorInst_classicalSlotsOK`, the Contract obligation itself |
  | (implicit) that the instantiation actually inlined | `ge2021FullShorInst_hasCall`, the pairing obligation |

  ## The `.call` pairing is the point, not bookkeeping

  `Circ.classicalOK` returns **`false`** on an un-inlined `.call` (`GateLang.lean:688–690`) — the
  language authors chose the conservative direction precisely because returning `true` made the
  check vacuous on a program that is a sequence of calls, which `ge2021FullShor` is.  So the
  `classicalSlotsOK` claim below is only meaningful about the INSTANTIATED program, and
  `ge2021FullShorInst_hasCall` is the fact that makes it meaningful.  Stated together, deliberately.

  ## ⚠ What is NOT here, and why

  Plan §3's Arm-C table asks for three further `#guard`s (`GE2021Paper.lean:1493`, `:1506`,
  `:1517` — the qubit-recycling counts) to be restated as Props.  **They do not `decide`.**
  Measured this session: each routes through `Circ.wires` / `Circ.writeWires` over the whole
  901-wire instantiated program, and the kernel hits `maxHeartbeats` on the two `.length` goals and
  `deep recursion detected` on `wireBound`.  That is the wall `Contract/Instances/CircSyntax.lean`
  measures at ~2364 wire touches, and no `maxRecDepth` raise gets past it.

  The evaluator agrees with the guards — 2 live exponent qubits, 6 record slots, `wireBound = 901`,
  all reproduced this session — but an `#eval` is not a proof and is not claimed as one.  Closing
  those three needs a structural `wires`-of-`forRange` lemma, not a bigger budget; that is Tier-2
  work (plan item 10) and is left open rather than papered over with `native_decide`.
-/
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Contract.Instances.CircSyntax
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FullProgramLayout

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GE2021Paper
open FormalRV.Contract

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! ## §1. The instantiation is REAL — the pairing obligation

Every claim below is about `ge2021FullShorInst`, and every one of them would be a statement about
a shell if the instantiation had left calls behind. -/

/-- **★ The full program's instantiation left no un-inlined `call`.**  Without this,
`Circ.wires` sees nothing, `Circ.costN?` is `none`, and `classicalOK` is `false` — the three
different ways the `.call` trap fires. -/
theorem ge2021FullShorInst_hasCall : ge2021FullShorInst.hasCall = false := by decide

/-! ## §2. The classical-slot discipline, as a Prop -/

/-- **★ Every `measure q c` in the shipped program stores into its own wire's slot.**

This is `GateLangLower`'s stated precondition.  Violating it makes a later `cif` measure an
unrelated data wire — typically a coset-register data wire — which corrupts the reset AND the
semi-classical feed-forward.  Until now nothing but an `#eval` checked it. -/
theorem ge2021FullShorInst_classicalOK : ge2021FullShorInst.classicalOK = true := by decide

/-- The same fact as the CONTRACT obligation, so a consumer can require it by name. -/
theorem ge2021FullShorInst_classicalSlotsOK :
    CircIR.classicalSlotsOK (Cfg := Unit) () ge2021FullShorInst := by decide

/-- …and the obligation is not vacuous by absence: `classicalSlotsOK` is `p.classicalOK = true`,
and `classicalOK` REFUTES the un-instantiated program, so the two theorems above are about
genuinely different terms and the instantiated one really passed. -/
theorem ge2021FullShor_uninstantiated_classicalOK_false :
    (Circ.call "ge2021FullShor" [] MapExpr.idM).classicalOK = false := rfl

/-! ## §3. Well-scopedness of the runway modexp

`Circ.wellScoped params arrNames` (`GateLang.lean:789`) checks that every variable a term mentions
is a declared parameter and every array symbol is declared.  `#guard` created no declaration for
it; this does. -/

/-- **★ The runway modexp is well-scoped at the paper's own parameter names.**  Retires the
`#guard` at `GE2021Paper.lean:709–714`. -/
theorem gModExpRw_wellScoped :
    (Circ.call "gModExpRw"
      [.var "w", .var "W", .var "bits", .var "gSep", .var "pieceLen", .var "qStart"
      , .var "numMults", .var "numWin", .var "tSize", .var "ctrl", .var "cb"] MapExpr.idM).wellScoped
      ["w","W","bits","gSep","pieceLen","qStart","numMults","numWin","tSize","ctrl","cb"] ["T"]
      = true := rfl

/-- **⚠ …and `wellScoped` is a WEAK check, which is why it is stated about the call and not sold as
more.**  It runs on the UNEXPANDED term, where every gadget body sits behind a `.call`, so an
undeclared array read inside a callee's body is invisible to it.  Exhibited: a call mentioning an
undeclared parameter IS caught, so the check is not vacuous — but the scope is the argument list,
not the program. -/
theorem wellScoped_rejects_undeclared :
    (Circ.call "gModExpRw" [.var "notAParam"] MapExpr.idM).wellScoped ["w"] ["T"] = false := rfl

end FormalRV.Shor.ProgramAdapters.GE2021FullProgramLayout

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021FullProgramLayout.ge2021FullShorInst_hasCall
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021FullProgramLayout.ge2021FullShorInst_classicalOK
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021FullProgramLayout.ge2021FullShorInst_classicalSlotsOK
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021FullProgramLayout.ge2021FullShor_uninstantiated_classicalOK_false
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021FullProgramLayout.gModExpRw_wellScoped
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021FullProgramLayout.wellScoped_rejects_undeclared
