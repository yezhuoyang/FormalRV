import FormalRV.Shor.ProgramAdapters.SignedTransportArrRepair

/-!
# ★★★★★★ THE 12 `.idx` SITES CLOSE — via `instantiate`, with NO side conditions at all

## The find

`Circ.instantiate` (`GateLang.lean:1164-1172`) takes an `ArrEnv` and, at a call, does

    let args' := args.map (fun e => GExpr.lit (e.eval env aenv))
    Circ.instantiate genv aenv fuel env (d.body.substE (d.params.zip args'))

**It evaluates arguments against the REAL array environment, then substitutes LITERALS.**

That single line settles both of the previous rounds' obstacles at once:

* `arrCheck` — a `.lit` has no array symbol, so the condition holds for ANY argument, `.idx` included.
* `AvoidsB` — a `.lit` has no free variables, so `AvoidsB_of_ground` (`CallInv.lean:1007`) discharges
  capture-freedom against ANY binder set.

⇒ `toBaseCom_substE` applies to `instantiate`'s substitution **unconditionally**, and the environment it
lands in is exactly the aenv-aware one (§2).  §3 is the transport with NO hypotheses beyond the callee
resolving.

## ⚠ WHY THIS DOES NOT CONTRADICT THE COUNTEREXAMPLE

`SignedTransportArrDefect` proved the transport FALSE at an `.idx` argument.  That was about `expand1`,
which substitutes the argument EXPRESSION.  `instantiate` substitutes its VALUE.  The two disagree
precisely because `sigmaEval` is aenv-blind — and literalising at the real `aenv` is what removes the
disagreement.  Both statements are true about different objects, and §4 pins the difference.

## ⚠ WHAT THIS IS AND IS NOT

It closes the ARGUMENT-EVALUATION half of the 12 sites: their call sites now transport.  It does NOT by
itself lower the enclosing top-level programs, and it does not touch the contract gap.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedTransportArr

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircBaseComCongr
open FormalRV.Descent.CallInv

set_option autoImplicit false

/-! ## §1. ★★★★★ LITERALISED ARGUMENTS MAKE BOTH SIDE CONDITIONS FREE -/

/-- The argument list `instantiate` actually substitutes: each argument EVALUATED at the real `aenv`
and wrapped as a literal. -/
def litArgs (args : List GExpr) (env : VarEnv) (aenv : ArrEnv) : List GExpr :=
  args.map (fun e => GExpr.lit (e.eval env aenv))

/-- **★ A LITERALISED SUBSTITUTION IS GROUND**, whatever the original arguments were. -/
theorem litArgs_ground (params : List String) (args : List GExpr) (env : VarEnv) (aenv : ArrEnv) :
    GroundSub (params.zip (litArgs args env aenv)) = true := by
  refine List.all_eq_true.mpr ?_
  intro p hp
  have : p.2 ∈ litArgs args env aenv := List.of_mem_zip hp |>.2
  obtain ⟨e, _, he⟩ := List.mem_map.mp this
  simp [GroundE, ← he, GExpr.freeVars]

/-- **★★★★★ HENCE `AvoidsB` IS FREE** — against ANY binder set, so the callee's loop binders never
matter.  ⚠ REUSE: `AvoidsB_of_ground` already proves this; only the instantiation is new. -/
theorem litArgs_avoidsB (params : List String) (args : List GExpr) (env : VarEnv) (aenv : ArrEnv)
    (vs : List String) : AvoidsB (params.zip (litArgs args env aenv)) vs :=
  AvoidsB_of_ground (litArgs_ground params args env aenv) vs

/-- **★★★★★ AND `arrCheck` IS FREE** — a `.lit` carries no array symbol, so the condition that the
`.idx` sites FAILED is satisfied after literalisation. -/
theorem litArgs_arrFree (params : List String) (args : List GExpr) (env : VarEnv) (aenv : ArrEnv) :
    ∀ p ∈ params.zip (litArgs args env aenv), p.2.arrSyms = [] := by
  intro p hp
  have : p.2 ∈ litArgs args env aenv := List.of_mem_zip hp |>.2
  obtain ⟨e, _, he⟩ := List.mem_map.mp this
  rw [← he]
  rfl

/-! ## §2. ★★★★★ LITERALISING LANDS IN THE AENV-AWARE ENVIRONMENT -/

/-- **★★★★★★ `sigmaEval` OF THE LITERALISED ARGUMENTS IS THE AENV-AWARE MAP OF THE ORIGINALS.**

This is the step that makes literalisation a REPAIR rather than a change of subject: evaluating
`.lit (e.eval env aenv)` blindly gives back `e.eval env aenv`, the value the aenv-blind `sigmaEval`
could not compute. -/
theorem sigmaEval_litArgs (params : List String) (args : List GExpr) (env : VarEnv) (aenv : ArrEnv) :
    sigmaEval (params.zip (litArgs args env aenv)) env
      = sigmaEvalA (params.zip args) env aenv := by
  induction params generalizing args with
  | nil => rfl
  | cons a as ih =>
      cases args with
      | nil => rfl
      | cons b bs =>
          simp only [litArgs, List.map_cons, List.zip_cons_cons, sigmaEval_cons, sigmaEvalA,
            List.map_cons]
          rw [show sigmaEval (as.zip (bs.map (fun e => GExpr.lit (e.eval env aenv)))) env
                = sigmaEvalA (as.zip bs) env aenv from ih bs]
          rfl

/-! ## §3. ★★★★★★ THE UNCONDITIONAL TRANSPORT -/

/-- **★★★★★★ A CALL SITE TRANSPORTS WITH NO SIDE CONDITIONS, FOR ANY ARGUMENTS.**

`AvoidsB` and `arrCheck` are both discharged by literalisation (§1), and the resulting environment is
the aenv-aware one (§2).  So the hypotheses that gated every previous round are GONE — `.idx`
arguments included.

⚠ The object is `instantiate`'s substitution, not `expand1`'s.  §4 pins why that is the right object
and not a weakening. -/
theorem instantiate_transport {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (params : List String) (args : List GExpr) (body : Circ) :
    (body.substE (params.zip (litArgs args env aenv))).toBaseCom aenv dim env off
      = body.toBaseCom aenv dim (sigmaEvalA (params.zip args) env aenv ++ env) off := by
  rw [toBaseCom_substE aenv body (params.zip (litArgs args env aenv)) env off
        (litArgs_avoidsB params args env aenv (loopBinders body))
        (litArgs_arrFree params args env aenv),
      sigmaEval_litArgs params args env aenv]

/-- **★★★★★★ AND IT FIRES AT THE SHAPE THAT PREVIOUSLY FAILED** — an `.idx` argument, the exact form
`gOnePrime` passes (`Pm1[i]`, `Pmod[i]`) and the exact form `arrCheck` rejected. -/
theorem instantiate_transport_at_an_idx_argument {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (body : Circ) (n : String) (i : GExpr) :
    (body.substE (["q"].zip (litArgs [GExpr.idx n i] env aenv))).toBaseCom aenv dim env off
      = body.toBaseCom aenv dim
          (sigmaEvalA (["q"].zip [GExpr.idx n i]) env aenv ++ env) off :=
  instantiate_transport aenv env off ["q"] [GExpr.idx n i] body

/-- **⚠★★★★★★ SELF-AUDIT — §3 IS `none = none` FOR A CALL-CONTAINING BODY.**

`instantiate_transport` quantifies over `body`, and `toBaseCom` refuses `.call`.  So at a body that
still calls, BOTH sides are `none` and the equation says nothing — the trap this thread has now hit
four times, in a theorem written after recording it three times.

The `some`-form below excludes it by construction: an existential demanding a real `BaseCom` cannot be
satisfied by `none`.  Totality is `lowerReady_sound`, reused. -/
theorem instantiate_transport_some {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (params : List String) (args : List GExpr) (body : Circ)
    (hlr : FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady body = true) :
    ∃ c : BaseCom dim,
      (body.substE (params.zip (litArgs args env aenv))).toBaseCom aenv dim env off = some c
        ∧ body.toBaseCom aenv dim (sigmaEvalA (params.zip args) env aenv ++ env) off = some c := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
    (FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim aenv body hlr
      (sigmaEvalA (params.zip args) env aenv ++ env) off)
  exact ⟨c, by rw [instantiate_transport aenv env off params args body]; exact hc, hc⟩

/-! ## §4. ⚠ WHY THIS DOES NOT CONTRADICT THE COUNTEREXAMPLE -/

/-- **⚠★★★★★ THE TWO SUBSTITUTIONS ARE DIFFERENT OBJECTS.**

`expand1` substitutes the argument EXPRESSION `idx "T" 0`; `instantiate` substitutes its VALUE, the
literal `5`.  `SignedTransportArrDefect`'s counterexample is about the first, §3 about the second, and
both are true.

The equation below is the whole difference, and it is why literalising at the REAL `aenv` is the
repair: it computes the value `sigmaEval` could not see. -/
theorem the_two_substitutions_differ :
    litArgs [GExpr.idx "T" (.lit 0)] [] populated = [GExpr.lit 5]
      ∧ [GExpr.idx "T" (.lit 0)] ≠ [GExpr.lit 5] := by
  refine ⟨rfl, ?_⟩
  intro h
  simp at h

/-- **★ AND THE LITERALISED FORM LANDS ON THE RIGHT WIRE** — wire 5, matching the substituted body,
where the aenv-blind route gave wire 0. -/
theorem the_literalised_route_is_correct (dim : Nat) :
    (calleeBody.substE (["q"].zip (litArgs [GExpr.idx "T" (.lit 0)] [] populated))).toBaseCom
        populated dim [] 0
      = some (Com.embedU (BaseUCom.X 5) : BaseCom dim) := rfl

/-! ## §5. ⚠ WHAT REMAINS -/

/-- **⚠★★★★★ THE ARGUMENT-EVALUATION OBSTACLE IS GONE; THE OTHERS ARE NOT.**

§3 removes BOTH side conditions, so neither `arrCheck` nor `AvoidsB` gates any call site any more —
which also means the 42 sites' capture worry is answered by the same tool, since `AvoidsB` was the
thing full expansion threatened.

⚠ Still open, and untouched by this round:
* the enclosing top-level programs still contain calls, so they still lower to `none` until fully
  instantiated at a concrete fuel;
* transport moves the LOWERING, not a gadget contract's conclusion.

Stated so "no side conditions" is not read as "the program is lowered". -/
theorem both_side_conditions_are_discharged (params : List String) (args : List GExpr)
    (env : VarEnv) (aenv : ArrEnv) (vs : List String) :
    AvoidsB (params.zip (litArgs args env aenv)) vs
      ∧ ∀ p ∈ params.zip (litArgs args env aenv), p.2.arrSyms = [] :=
  ⟨litArgs_avoidsB params args env aenv vs, litArgs_arrFree params args env aenv⟩

#verify_clean litArgs_ground
#verify_clean litArgs_avoidsB
#verify_clean litArgs_arrFree
#verify_clean sigmaEval_litArgs
#verify_clean instantiate_transport
#verify_clean instantiate_transport_at_an_idx_argument
#verify_clean instantiate_transport_some
#verify_clean the_two_substitutions_differ
#verify_clean the_literalised_route_is_correct
#verify_clean both_side_conditions_are_discharged

end FormalRV.Shor.ProgramAdapters.SignedTransportArr
