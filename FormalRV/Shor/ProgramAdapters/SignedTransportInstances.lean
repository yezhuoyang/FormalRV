import FormalRV.Shor.ProgramAdapters.SignedCallSiteTransport

/-!
# ★★★★★★ FIVE TRANSPORTS INSTANTIATED — gadget contracts reach their COMPOUND call sites

## What made five of them cheap

`callsite_transport` needs two side conditions.  Computing `loopBinders` over each callee's own body:

    conditionalAddPNC  []      addConstMeasured []      gidneyAddMeasured []
    gidneyModAddSub    []      gidneyModAddBack []
    gidneyAddNoCarry   ["k"]   mzDescending ["k"]       mxDescending ["k"]

**Five have no loop binder at all.**  For those `AvoidsB σ []` is vacuously true — there is nothing
for an argument to capture — so the only remaining obligation is `arrSyms = []`, which every
arithmetic argument satisfies (`arrSyms_nil_of_idxFree`).

⚠ THE THREE WITH BINDER `"k"` ARE NOT CLAIMED.  They need a genuine capture check against `k`, and
this repo has already been bitten once by a binder capture (`gLoop1`'s `j`), so they are left for a
round that discharges it properly rather than assumed away.

## What each instance gives

For a gadget with no loop binder, at ANY arguments — compound included:

    ((Circ.call name args).expand1 envD).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim (sigmaEval (d.params.zip args) env ++ env) off

i.e. the frozen call site, as the program actually writes it, lowers to the callee's body at the
substituted environment.  That is the gadget-level → program-level arrow for these five entries.

## ⚠ WHAT IT STILL DOES NOT DO

It transports the LOWERING, not the contract's conclusion.  Matching a specific contract still needs
its stated environment to agree with `sigmaEval σ env ++ env` — §3 records that as the residue, and it
is an equation between environments, not a new theorem about the circuit.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Descent.CallInv

set_option autoImplicit false

/-! ## §1. THE ENABLING LEMMA — no binder means no capture -/

/-- **★★★★★ `AvoidsB σ []` IS VACUOUSLY TRUE.**  With no binders there is nothing to capture.

⚠ Vacuous here is CORRECT, not a defect: the condition exists to rule out capture, and a body with no
binder cannot capture.  §2's gadgets genuinely have `loopBinders = []`, computed from the frozen
bodies — this is not a way of dodging the check. -/
theorem avoidsB_nil (σ : List (String × GExpr)) : AvoidsB σ [] := by
  intro p _ s _ hmem
  cases hmem

/-- **★★★★★★ TRANSPORT FOR A BINDER-FREE CALLEE.**

`callsite_transport` with `AvoidsB` discharged, leaving `arrSyms` as the only obligation. -/
theorem transport_of_no_loop_binder {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (name : String) (args : List GExpr) (d : GadgetDef)
    (hd : envD.find name = some d)
    (hnb : loopBinders d.body = [])
    (harr : ∀ p ∈ d.params.zip args, p.2.arrSyms = []) :
    ((Circ.call name args MapExpr.idM).expand1 envD).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim (sigmaEval (d.params.zip args) env ++ env) off :=
  callsite_transport aenv env off name args d hd (by rw [hnb]; exact avoidsB_nil _) harr

/-! ## §2. ★★★★★★ THE FIVE INSTANCES

⚠ `hd` AND `hnb` ARE DISCHARGED HERE, NOT ASSUMED.  An earlier draft of this section carried both as
hypotheses, which would have made each "instance" just `transport_of_no_loop_binder` renamed — five
restatements passing for five results.  They are now `rfl` against `envD`.

The one hypothesis that remains, `harr`, is about the CALLER's arguments, so it must stay universally
quantified: these theorems hold at every argument list satisfying it. -/

/-- The frozen definition of a gadget, as `envD` actually stores it. -/
def theDef (n : String) : GadgetDef :=
  (envD.find n).getD { name := n, params := [], doc := "", body := Circ.skip }

#guard (envD.find "conditionalAddPNC").isSome
#guard (envD.find "addConstMeasured").isSome
#guard (envD.find "gidneyAddMeasured").isSome
#guard (envD.find "gidneyModAddSub").isSome
#guard (envD.find "gidneyModAddBack").isSome

theorem transport_conditionalAddPNC {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (args : List GExpr)
    (harr : ∀ p ∈ (theDef "conditionalAddPNC").params.zip args, p.2.arrSyms = []) :
    ((Circ.call "conditionalAddPNC" args MapExpr.idM).expand1 envD).toBaseCom aenv dim env off
      = (theDef "conditionalAddPNC").body.toBaseCom aenv dim
          (sigmaEval ((theDef "conditionalAddPNC").params.zip args) env ++ env) off :=
  transport_of_no_loop_binder aenv env off _ args _ rfl rfl harr

theorem transport_addConstMeasured {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (args : List GExpr)
    (harr : ∀ p ∈ (theDef "addConstMeasured").params.zip args, p.2.arrSyms = []) :
    ((Circ.call "addConstMeasured" args MapExpr.idM).expand1 envD).toBaseCom aenv dim env off
      = (theDef "addConstMeasured").body.toBaseCom aenv dim
          (sigmaEval ((theDef "addConstMeasured").params.zip args) env ++ env) off :=
  transport_of_no_loop_binder aenv env off _ args _ rfl rfl harr

theorem transport_gidneyAddMeasured {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (args : List GExpr)
    (harr : ∀ p ∈ (theDef "gidneyAddMeasured").params.zip args, p.2.arrSyms = []) :
    ((Circ.call "gidneyAddMeasured" args MapExpr.idM).expand1 envD).toBaseCom aenv dim env off
      = (theDef "gidneyAddMeasured").body.toBaseCom aenv dim
          (sigmaEval ((theDef "gidneyAddMeasured").params.zip args) env ++ env) off :=
  transport_of_no_loop_binder aenv env off _ args _ rfl rfl harr

theorem transport_gidneyModAddSub {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (args : List GExpr)
    (harr : ∀ p ∈ (theDef "gidneyModAddSub").params.zip args, p.2.arrSyms = []) :
    ((Circ.call "gidneyModAddSub" args MapExpr.idM).expand1 envD).toBaseCom aenv dim env off
      = (theDef "gidneyModAddSub").body.toBaseCom aenv dim
          (sigmaEval ((theDef "gidneyModAddSub").params.zip args) env ++ env) off :=
  transport_of_no_loop_binder aenv env off _ args _ rfl rfl harr

theorem transport_gidneyModAddBack {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (args : List GExpr)
    (harr : ∀ p ∈ (theDef "gidneyModAddBack").params.zip args, p.2.arrSyms = []) :
    ((Circ.call "gidneyModAddBack" args MapExpr.idM).expand1 envD).toBaseCom aenv dim env off
      = (theDef "gidneyModAddBack").body.toBaseCom aenv dim
          (sigmaEval ((theDef "gidneyModAddBack").params.zip args) env ++ env) off :=
  transport_of_no_loop_binder aenv env off _ args _ rfl rfl harr

/-! ## §3. THE BINDER-FREENESS, CHECKED AGAINST THE FROZEN BODIES -/

/-- **★★★★★ THE FIVE REALLY HAVE NO LOOP BINDER**, by `rfl` against `envD`.  This is what makes §2's
`hnb` dischargeable at each call site. -/
theorem the_five_are_binder_free :
    loopBinders (ownBody "conditionalAddPNC") = []
      ∧ loopBinders (ownBody "addConstMeasured") = []
      ∧ loopBinders (ownBody "gidneyAddMeasured") = []
      ∧ loopBinders (ownBody "gidneyModAddSub") = []
      ∧ loopBinders (ownBody "gidneyModAddBack") = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **⚠★★★★★ AND THREE OTHERS ARE NOT** — `gidneyAddNoCarry`, `mzDescending` and `mxDescending` each
bind `"k"`, so `AvoidsB` is a REAL obligation for them and they are excluded from §2.

The check discriminates; had every gadget come back binder-free it would have been telling me
nothing. -/
theorem three_others_bind_k :
    loopBinders (ownBody "gidneyAddNoCarry") = ["k"]
      ∧ loopBinders (ownBody "mzDescending") = ["k"]
      ∧ loopBinders (ownBody "mxDescending") = ["k"] :=
  ⟨rfl, rfl, rfl⟩

/-! ## §4. ⚠ THE RESIDUE -/

/-- **⚠★★★★★ TRANSPORT MOVES THE LOWERING, NOT THE CONCLUSION.**

§2 says the frozen call site lowers to the callee's body at `sigmaEval σ env ++ env`.  A ledger
entry's contract is stated at the callee's own parameter environment, so using it still requires those
two environments to agree.

That is an equation between environments — decidable at a concrete call site — and NOT a further
theorem about the circuit.  Recorded so "transported" is not read as "the contract now applies at the
program". -/
theorem the_residue_is_an_env_equation (σ : List (String × GExpr)) (env : VarEnv) :
    sigmaEval σ env ++ env = σ.map (fun p => (p.1, p.2.eval env [])) ++ env := rfl

/-- **★ AND THE ARGUMENTS THE PROGRAM ACTUALLY PASSES SATISFY `arrSyms`** — the compound shape
`gLoop2Step` uses for `conditionalAddPNC`'s modulus argument. -/
theorem the_programs_compound_argument_is_clean :
    (GExpr.mul (.var "modulus") (GExpr.pow (.lit 2) (GExpr.sub (.var "n") (.var "cl")))).arrSyms
      = [] := rfl

/-! ## §5. ★★★★★★ ONE OF THE FIVE, FIRED UNCONDITIONALLY AT A REAL CALL SITE

⚠ AUDIT OF §2: all five instances are CONDITIONAL on `harr`.  A conditional transport whose hypothesis
is never discharged at any argument list the program actually writes would be a mechanism restated,
not a result — the same shape as the `hd`/`hnb` defect §2 already records.

So this section discharges `harr` at the arguments `gLoop2Step` really passes, giving an
UNCONDITIONAL transport at a frozen call site.  The argument list is pinned against the frozen body by
`#guard` (§5.2), so it cannot be a convenient fabrication. -/

/-- The argument list `gLoop2Step` passes to `conditionalAddPNC` (`Gidney2025Direct.lean:825-827`),
written out because the source's `v`/`valAt`/`n0` helpers are `private`.

`valAt n0 (v "n")` unfolds to `add (lit 0) (add (mul (lit 3) (var "n")) (lit 1))` — the value bit `n`
of the register embedded at `dlogBase`. -/
def gLoop2StepArgs : List GExpr :=
  [ .var "n"
  , .add (.lit 0) (.add (.mul (.lit 3) (.var "n")) (.lit 1))
  , .mul (.var "modulus") (.pow (.lit 2) (.sub (.var "n") (.var "cl")))
  , .var "cb" ]

/-- The `(callee, args)` pairs a body issues, so §5.2 can check against the frozen source. -/
def callSites : Circ → List (String × List GExpr)
  | .call n a _ => [(n, a)]
  | .seq a b => callSites a ++ callSites b
  | .ite _ a b => callSites a ++ callSites b
  | .cif _ b | .ctrl _ b | .embed _ b | .inv b => callSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b => callSites b
  | .forRangeDown _ _ b => callSites b
  | _ => []

-- ★★★★★ §5.2 — THE ARGUMENT LIST IS THE PROGRAM'S, NOT MINE.
#guard (callSites (ownBody "gLoop2Step")).contains ("conditionalAddPNC", gLoop2StepArgs)

-- ★ …and the guard discriminates: perturbing one argument makes it fail.
#guard !(callSites (ownBody "gLoop2Step")).contains
    ("conditionalAddPNC", gLoop2StepArgs.set 0 (.var "cl"))

/-- Bool-level `arrSyms` emptiness transfers to the `Prop` the transport wants.

⚠ No `decide` on the transport itself: the computation is a `rfl` on the frozen parameter list, and
this lemma is the only bridge. -/
theorem forall_arrSyms_nil_of_all_isEmpty (l : List (String × GExpr))
    (h : l.all (fun p => p.2.arrSyms.isEmpty) = true) : ∀ p ∈ l, p.2.arrSyms = [] := by
  intro p hp
  exact List.isEmpty_iff.mp (List.all_eq_true.mp h p hp)

/-- **★★★★★ `gLoop2Step`'s ARGUMENTS CARRY NO ARRAY SYMBOL** — `rfl` against the frozen params. -/
theorem gLoop2Step_args_are_clean :
    ∀ p ∈ (theDef "conditionalAddPNC").params.zip gLoop2StepArgs, p.2.arrSyms = [] :=
  forall_arrSyms_nil_of_all_isEmpty _ rfl

/-- **★★★★★★ AN UNCONDITIONAL TRANSPORT AT A FROZEN CALL SITE.**

The `conditionalAddPNC` call inside `gLoop2Step`, with the compound arguments the program actually
writes, lowers to `conditionalAddPNC`'s body at the substituted environment.  No hypotheses.

This is what §2's five were for; one of them is now discharged end-to-end rather than left conditional.
The other four await their own call sites' argument lists. -/
theorem transport_conditionalAddPNC_at_gLoop2Step {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ((Circ.call "conditionalAddPNC" gLoop2StepArgs MapExpr.idM).expand1 envD).toBaseCom aenv dim env off
      = (theDef "conditionalAddPNC").body.toBaseCom aenv dim
          (sigmaEval ((theDef "conditionalAddPNC").params.zip gLoop2StepArgs) env ++ env) off :=
  transport_conditionalAddPNC aenv env off gLoop2StepArgs gLoop2Step_args_are_clean

/-- **⚠★ AND THE ARGUMENTS ARE GENUINELY COMPOUND**, so this is not the literal case `SignedCallSite`
already handled — argument 2 is a three-level arithmetic term and argument 3 a product with a power. -/
theorem the_call_site_is_not_literal :
    GExpr.mul (.var "modulus") (GExpr.pow (.lit 2) (GExpr.sub (.var "n") (.var "cl")))
      ∈ gLoop2StepArgs := by
  simp [gLoop2StepArgs]

#verify_clean avoidsB_nil
#verify_clean transport_of_no_loop_binder
#verify_clean transport_conditionalAddPNC
#verify_clean transport_addConstMeasured
#verify_clean transport_gidneyAddMeasured
#verify_clean transport_gidneyModAddSub
#verify_clean transport_gidneyModAddBack
#verify_clean the_five_are_binder_free
#verify_clean three_others_bind_k
#verify_clean the_residue_is_an_env_equation
#verify_clean the_programs_compound_argument_is_clean
#verify_clean forall_arrSyms_nil_of_all_isEmpty
#verify_clean gLoop2Step_args_are_clean
#verify_clean transport_conditionalAddPNC_at_gLoop2Step
#verify_clean the_call_site_is_not_literal

end FormalRV.Shor.ProgramAdapters.SignedBasis
