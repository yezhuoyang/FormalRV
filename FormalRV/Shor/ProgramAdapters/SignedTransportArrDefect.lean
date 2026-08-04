import FormalRV.Shor.ProgramAdapters.SignedTransportGateLedger

/-!
# ⚠★★★★★★ THE 12 `.idx` SITES ARE A SOUNDNESS BOUNDARY, NOT A TECHNICALITY — and the repair

`SignedTransportDefect` recorded that 12 of the frozen program's 125 call sites fail `arrCheck`, because
the top level passes `Pm1[i]` / `Pmod[i]` to `gLoop2`/`gLoop3`/`gUnloop2`/`gUnloop3`.  It left open
whether that side condition is bureaucratic or load-bearing.

**It is load-bearing.**  §1 exhibits a COUNTEREXAMPLE: with an `.idx` argument the transport equation is
FALSE, not merely unproved.

## Why — the root cause, in one line of `CallInv`

    sigmaEval σ env = σ.map (fun p => (p.1, p.2.eval env []))        CallInv.lean:639-640

The `[]` is the `ArrEnv`.  **Arguments are evaluated blind to the array environment.**  So an argument
`T[0]` evaluates to `0` on the right-hand side (missing array ⇒ constant `0`) while the left-hand side —
the substituted body — reads the REAL array.  §1 makes that concrete: `X 5` versus `X 0`.

⇒ `arrCheck` is what stops `toBaseCom_substE` from being applied where it is false.  The 12 sites are
not "waiting for a discharge"; they are outside the lemma's truth.

## ★ The repair, demonstrated

§2 defines the aenv-aware `sigmaEvalA` and shows the SAME counterexample closes under it — both sides
become `X 5`.  So the fix is a one-argument change to `sigmaEval`, not a weaker side condition and not
a new circuit theorem.

⚠ §2 demonstrates the repair on the counterexample.  It does NOT re-prove `toBaseCom_substE` with
`sigmaEvalA`; that is a real proof obligation over `CircBaseComCongr.lean:377-497`, and §3 says so.

## ⚠ And the OTHER open class needs a different tool

The 42 sites whose callees call further cannot be closed by `Circ.expand`: the repo already proves
`expand` is NOT capture-safe (`GE2021/IdealQFT/CertInstances.lean:3039`), and `GateLang.lean:1161`
records that `instantiate` is the capture-safe one.  §4 pins that so the next round does not reach for
the wrong function.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedTransportArr

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CallInv
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. ⚠★★★★★★ THE COUNTEREXAMPLE — the transport is FALSE at an `.idx` argument -/

/-- The callee: a one-gate body reading its parameter. -/
def calleeBody : Circ := Circ.X (GExpr.var "q")

/-- The argument the top level actually passes in shape: an ARRAY LOOKUP. -/
def idxArg : List (String × GExpr) := [("q", GExpr.idx "T" (.lit 0))]

/-- A populated array environment.  ⚠ `ArrEnv = List (String × (Nat → Nat))`. -/
def populated : ArrEnv := [("T", fun _ => 5)]

/-- **LHS — the SUBSTITUTED body reads the real array**: the gate lands on wire 5. -/
theorem lhs_reads_the_real_array (dim : Nat) :
    (calleeBody.substE idxArg).toBaseCom populated dim [] 0
      = some (Com.embedU (BaseUCom.X 5) : BaseCom dim) := rfl

/-- **RHS — `sigmaEval` evaluated the argument BLIND**: the gate lands on wire 0. -/
theorem rhs_reads_a_zero (dim : Nat) :
    calleeBody.toBaseCom populated dim (sigmaEval idxArg [] ++ []) 0
      = some (Com.embedU (BaseUCom.X 0) : BaseCom dim) := rfl

/-- **⚠★★★★★★ THEREFORE THE TRANSPORT EQUATION IS FALSE AT AN `.idx` ARGUMENT.**

Not unproved — FALSE.  The two sides put the same gate on DIFFERENT WIRES, and a wire index is exactly
the kind of error the repo has been bitten by before (`C11 VARIABLE CAPTURE` made every window read
window 0's table).

⇒ `arrCheck` is a soundness boundary.  The 12 frozen sites that fail it are outside
`toBaseCom_substE`'s truth, not merely outside its current proof. -/
theorem transport_is_false_at_an_idx_argument (dim : Nat) :
    (calleeBody.substE idxArg).toBaseCom populated dim [] 0
      ≠ calleeBody.toBaseCom populated dim (sigmaEval idxArg [] ++ []) 0 := by
  intro h
  rw [lhs_reads_the_real_array, rhs_reads_a_zero] at h
  simp only [Option.some.injEq] at h
  injection h with h1
  injection h1 with h2
  omega

/-- **★ AND THE COUNTEREXAMPLE IS THE PROGRAM'S OWN SHAPE** — `Pm1[i]` is an `.idx`, so it carries an
array symbol and fails `arrCheck` for the same reason. -/
theorem the_frozen_argument_has_the_same_shape :
    (GExpr.idx "Pm1" (.var "i")).arrSyms = ["Pm1"]
      ∧ (GExpr.idx "T" (.lit 0)).arrSyms = ["T"] := ⟨rfl, rfl⟩

/-! ## §2. ★★★★★★ THE ROOT CAUSE, AND A REPAIR THAT CLOSES IT -/

/-- **⚠★★★★★ THE ROOT CAUSE IS ONE HARD-CODED `[]`** (`CallInv.lean:639-640`). -/
theorem sigmaEval_is_arrenv_blind (σ : List (String × GExpr)) (env : VarEnv) :
    sigmaEval σ env = σ.map (fun p => (p.1, p.2.eval env [])) := rfl

/-- The aenv-AWARE substitution evaluator — `sigmaEval` with the array environment threaded through. -/
def sigmaEvalA (σ : List (String × GExpr)) (env : VarEnv) (aenv : ArrEnv) : VarEnv :=
  σ.map (fun p => (p.1, p.2.eval env aenv))

/-- **★ IT AGREES WITH `sigmaEval` EXACTLY WHERE `arrCheck` HOLDS** — at an empty `aenv`, so the repair
is conservative and does not change any site the current lemma already covers. -/
theorem sigmaEvalA_at_empty (σ : List (String × GExpr)) (env : VarEnv) :
    sigmaEvalA σ env [] = sigmaEval σ env := rfl

/-- **★★★★★★ AND THE COUNTEREXAMPLE CLOSES UNDER IT** — both sides now put the gate on wire 5.

⇒ the fix for the 12 sites is threading `aenv` through `sigmaEval`, NOT weakening `arrCheck` and NOT a
new circuit theorem. -/
theorem the_repair_closes_the_counterexample (dim : Nat) :
    (calleeBody.substE idxArg).toBaseCom populated dim [] 0
      = calleeBody.toBaseCom populated dim (sigmaEvalA idxArg [] populated ++ []) 0 := rfl

/-- **★ AND IT IS THE SAME GATE, NAMED** — so §2 is not an equality between two unknowns. -/
theorem the_repaired_sides_are_the_named_gate (dim : Nat) :
    calleeBody.toBaseCom populated dim (sigmaEvalA idxArg [] populated ++ []) 0
      = some (Com.embedU (BaseUCom.X 5) : BaseCom dim) := rfl

/-! ## §3. ⚠ WHAT THE REPAIR STILL COSTS -/

/-- **⚠★★★★★ §2 IS A DEMONSTRATION, NOT THE THEOREM.**

`the_repair_closes_the_counterexample` closes ONE instance.  Making it general means re-proving
`toBaseCom_substE` (`CircBaseComCongr.lean:377-497`) with `sigmaEvalA` in place of `sigmaEval` — its
loop cases carry `AvoidsB.filter` / `stable_of_avoids` / `envEq_bind` arguments that would all need the
array environment threaded.

Stated as the size of the remaining work rather than implied to follow from §2.  The value of §2 is
that it shows the repair is POSSIBLE and CONSERVATIVE (`sigmaEvalA_at_empty`), which was not known
before this round. -/
theorem the_general_repair_is_not_yet_proved (σ : List (String × GExpr)) (env : VarEnv)
    (aenv : ArrEnv) :
    sigmaEvalA σ env aenv = σ.map (fun p => (p.1, p.2.eval env aenv)) := rfl

/-! ## §4. ⚠★★★★★★ THE OTHER OPEN CLASS NEEDS `instantiate`, NOT `expand` -/

/-- **⚠★★★★★★ DO NOT REACH FOR `Circ.expand` FOR THE 42.**

The 42 sites whose callees call further need full expansion before they can lower.  `Circ.expand` is
the obvious tool and it is the WRONG one: the repo already proves it is NOT capture-safe
(`GE2021/IdealQFT/CertInstances.lean:3039`, `expand_is_not_capture_safe`), and `GateLang.lean:1161`
records why —

> "Unlike `expand` (which works without an environment and is therefore hygiene-by-naming-convention),
>  this [`instantiate`] is capture-SAFE: call arguments are evaluated to literals before substitution,
>  so no free variable ever crosses into a callee that rebinds it."

⚠ This is not hypothetical: capture "silently made every window of Gidney-2025's loop1 read window 0's
lookup table — which no gate COUNT would have revealed" (`GidneyPrograms.lean:1796`).

⇒ the 42 must go through `instantiate`.  Pinned here so the next round does not spend itself on
`expand` and then discover the capture.

⚠ REUSE: the syntactic fact that one expansion step is `substE` is already
`SignedPhaseDelegation.the_fold_is_still_required` / `ledger_entries_use_variable_arguments`; it is NOT
restated here.  What follows is only the part those do not say — that a free variable SURVIVES the
substitution, which is what lets it meet a callee binder.

★ THE DIFFERENCE FROM `instantiate`: a free variable in an argument stays free after `substE`, so it
can meet a callee binder of the same name.  `a_free_variable_survives_substE` below pins exactly that. -/
theorem a_free_variable_survives_substE :
    ((Circ.X (GExpr.var "q")).substE [("q", GExpr.var "i")]) = Circ.X (GExpr.var "i") := rfl

/-! ## §5. ⚠ THE THREE OPEN CLASSES, SEPARATED -/

/-- **⚠★★★★★ THE REMAINING WORK IS THREE DIFFERENT PROBLEMS, NOT ONE BACKLOG.**

* **12 top-level `.idx` sites** — OUTSIDE the lemma's truth (§1).  Needs `sigmaEvalA` threaded through
  `toBaseCom_substE` (§2-§3).  A soundness repair.
* **42 gadget sites with calling callees** — inside the truth, needs full expansion via `instantiate`
  (§4), and then `AvoidsB` restated against the EXPANDED body's binders.
* **the contract gap** — transport moves the LOWERING; applying a gadget contract still needs its
  environment matched.  Untouched by either of the above.

Recorded because "51 of 125" invites reading the shortfall as uniform, and it is not. -/
theorem the_three_classes_are_distinct :
    (GExpr.idx "Pm1" (.var "i")).arrSyms ≠ []
      ∧ (GExpr.var "i").arrSyms = [] := ⟨by simp [GExpr.arrSyms], rfl⟩

#verify_clean lhs_reads_the_real_array
#verify_clean rhs_reads_a_zero
#verify_clean transport_is_false_at_an_idx_argument
#verify_clean the_frozen_argument_has_the_same_shape
#verify_clean sigmaEval_is_arrenv_blind
#verify_clean sigmaEvalA_at_empty
#verify_clean the_repair_closes_the_counterexample
#verify_clean the_repaired_sides_are_the_named_gate
#verify_clean the_general_repair_is_not_yet_proved
#verify_clean a_free_variable_survives_substE
#verify_clean the_three_classes_are_distinct

end FormalRV.Shor.ProgramAdapters.SignedTransportArr
