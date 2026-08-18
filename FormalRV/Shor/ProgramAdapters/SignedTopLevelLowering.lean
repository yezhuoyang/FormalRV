import FormalRV.Shor.ProgramAdapters.SignedInstantiateTransport

/-!
# ★★★★★★ THE FROZEN TOP-LEVEL PROGRAM STAYS LOWERABLE UNDER INSTANTIATION — residual is FUEL ONLY

## ⚠ FIRST, A CORRECTION TO MY OWN PREVIOUS ROUND

`SignedInstantiateTransport.instantiate_transport` **duplicates an existing theorem**.
`CircBaseComCongr.lean:633` already has `beta_call_instantiate_toBaseCom`:

    (Circ.instantiate genv aenv 1 env (Circ.call n args)).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim ((d.params.zip (args.map (·.eval env aenv))) ++ env) off

with the docstring already saying "No side conditions.  `Circ.instantiate` evaluates the arguments to
LITERALS before substituting, which is exactly what makes it capture-safe."  That is the same insight
and the same conclusion, proved before I got there.  §1 re-exports it.

⚠ This is the FOURTH round in a row where the decisive object was already in the repo.  The lesson is
now stronger than "search first": **assume the piece exists and go find it.**

## The chain, and what this round adds

`CircBaseComBridge` supplies the whole route to a lowering:

* `lowerReadyUC` (`:514`) — a guard that PERMITS `.call` and checks everything else.
* `lowerReadyUC_instantiate` (`:805`) — instantiation preserves it, at every fuel, GIVEN
  `∀ d ∈ genv, lowerReadyUC d.body = true`.
* `lowerReady_of_lowerReadyUC` (`:627`) — plus `hasCall = false`, that gives `lowerReady`.
* `lowerReady_sound` (`:409`) — which gives the lowering.

What was never measured is the library hypothesis.  §2 measures it on the frozen program:

    envD                                      140 gadgets, 2 FAIL: cosetPrep, perPrimeBody
    gadgets reachable from the TOP LEVEL       46 gadgets, 0 FAIL
    gOnePrime / gApproxModexp / gShor          all lowerReadyUC

⇒ the hypothesis is FALSE for `envD` as a whole and TRUE on everything the Gidney-2025 program can
reach — the two failures are GE2021 gadgets outside it.  §3 restricts the environment accordingly and
discharges it.

⇒ §4: **the frozen top-level program is `lowerReadyUC` at every fuel.**  The ONLY residual between that
and a real `BaseCom` is `hasCall = false`, i.e. that the fuel sufficed.  §5 names it and shows it is
decidable, not another theory gap.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedTopLevel

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
open FormalRV.Shor.ProgramAdapters.SignedBasis

set_option autoImplicit false

/-! ## §1. ⚠ THE DUPLICATION, RE-EXPORTED -/

/-- **⚠★★★★★ `instantiate_transport` WAS ALREADY PROVED** as `beta_call_instantiate_toBaseCom`.

Re-exported so downstream work uses the repo's own theorem.  My version is stated at the substitution
level and this one at the call level; the content is the same. -/
theorem beta_call_transport {dim : Nat} {genv : GadgetEnv} {n : String}
    {args : List GExpr} {d : GadgetDef} (hd : genv.find n = some d)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    (Circ.instantiate genv aenv 1 env (Circ.call n args MapExpr.idM)).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim
          ((d.params.zip (args.map (fun e => e.eval env aenv))) ++ env) off :=
  FormalRV.Shor.ProgramAdapters.CircBaseComCongr.beta_call_instantiate_toBaseCom hd aenv env off

/-! ## §2. ★★★★★★ THE LIBRARY HYPOTHESIS, MEASURED ON THE FROZEN PROGRAM -/

/-- The gadgets the TOP-LEVEL programs transitively reach.  ⚠ `g25Reach` does NOT include the top
level itself (`SignedTransportDefect`), so the closure is taken from the top level's own call sites. -/
def topReach : List String :=
  callClosure 12 ((callSites (gOnePrime (GExpr.var "i")) ++ callSites gApproxModexp
                   ++ callSites gShor).map (·.1))

-- ⚠ 2 OF 140 `envD` GADGETS FAIL THE LIBRARY HYPOTHESIS.
-- ⚠ +1 ACROSS THE BOARD on 2026-08-13 (MEASURED): the frozen environment gained
--   `gidneyModAddBackRec`, which is reachable from the top level.
#guard envD.length == 140
#guard (envD.filter (fun d => !lowerReadyUC d.body)).map (·.name) == ["cosetPrep", "perPrimeBody"]

-- ★★★★★ BUT NEITHER IS REACHABLE FROM THE FROZEN PROGRAM, AND ALL 46 REACHED GADGETS PASS.
-- ⚠ 45 → 46 WHEN `gidneyModAddBackRec` ENTERED THE PROGRAM (2026-08-13); before that,
--   46 → 45 WHEN THE `gidneyCompare` Z-BASIS RELEASE WAS REPAIRED.  `gidneyCompare` was
--   `gidneyCompareRaw`'s ONLY caller, and the repair inlined the sweep (the phase has to land
--   BETWEEN the two `CX`s), so `gidneyCompareRaw` is no longer reachable from the frozen program.
-- ★ The gadget is deliberately RETAINED in `envD`, byte-identical, because
--   `DensityParametric.gidneyCompareRawOn_{shape,dSafe,dFrag}` still certify it — it is now an
--   unreached library gadget, not dead code with no contract.
-- ⚠ So this count DROPPING is the expected signature of the repair.  It is not coverage loss:
--   `gidneyForward` and `gidneyMeasReverse` were already reached THROUGH `gidneyCompareRaw`, and
--   are now reached directly.
#guard topReach.length == 46
#guard !topReach.contains "cosetPrep" && !topReach.contains "perPrimeBody"
#guard (topReach.filter (fun n => !lowerReadyUC (ownBody n))).isEmpty

-- ★ …and the top-level programs themselves pass.
#guard lowerReadyUC (gOnePrime (GExpr.var "i"))
#guard lowerReadyUC gApproxModexp
#guard lowerReadyUC gShor

/-- **★★★★★ THE TOP-LEVEL PROGRAMS ARE `lowerReadyUC`.**  Nothing in them is outside the guard except
their calls, which the guard permits. -/
theorem the_top_level_is_lowerReadyUC :
    lowerReadyUC (gOnePrime (GExpr.var "i")) = true
      ∧ lowerReadyUC gApproxModexp = true
      ∧ lowerReadyUC gShor = true := ⟨rfl, rfl, rfl⟩

/-! ## §3. ★★★★★★ THE RESTRICTED ENVIRONMENT DISCHARGES THE HYPOTHESIS -/

/-- `envD` with the two non-conforming gadgets removed. -/
def envReady : GadgetEnv := envD.filter (fun d => lowerReadyUC d.body)

/-- **★★★★★★ THE LIBRARY HYPOTHESIS HOLDS ON `envReady`** — by construction, so no gadget-by-gadget
audit is needed and none can drift. -/
theorem envReady_all_lowerReadyUC : ∀ d ∈ envReady, lowerReadyUC d.body = true := by
  intro d hd
  have := List.of_mem_filter hd
  simpa using this

-- ⚠ AND THE RESTRICTION LOSES NOTHING THE PROGRAM USES: all 46 reached gadgets survive.
#guard topReach.all (fun n => (envReady.find n).isSome)
#guard envReady.length == 138
-- ★ the discarded pair is exactly the two blockers, so the filter is not over-broad.
#guard (envD.filter (fun d => !lowerReadyUC d.body)).length == 2

/-- **★ EVERY GADGET THE FROZEN PROGRAM REACHES IS STILL PRESENT.**  ⚠ Without this the restriction
would silently change which program is being discussed. -/
theorem envReady_retains_the_reached_gadgets :
    topReach.all (fun n => (envReady.find n).isSome) = true := rfl

/-! ## §4. ★★★★★★ INSTANTIATION PRESERVES LOWERABILITY ON THE FROZEN PROGRAM -/

/-- **★★★★★★ THE FROZEN TOP-LEVEL PROGRAM IS `lowerReadyUC` AT EVERY FUEL.**

⚠ REUSE: the induction is `lowerReadyUC_instantiate`, already in the repo.  What is new is that its
library hypothesis is now DISCHARGED against a real environment (§3) rather than assumed — the previous
statement of that lemma carried it as an unmeasured premise. -/
theorem gShor_stays_lowerReadyUC (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) :
    lowerReadyUC (Circ.instantiate envReady aenv fuel env gShor) = true :=
  lowerReadyUC_instantiate envReady aenv envReady_all_lowerReadyUC fuel env gShor rfl

/-- **★★★★★★ AND SO IS `gOnePrime`**, the per-prime body the 12 `.idx` sites live in. -/
theorem gOnePrime_stays_lowerReadyUC (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (i : GExpr) :
    lowerReadyUC (Circ.instantiate envReady aenv fuel env (gOnePrime i)) = true :=
  lowerReadyUC_instantiate envReady aenv envReady_all_lowerReadyUC fuel env (gOnePrime i) rfl

/-! ## §5. ★★★★★ THE RESIDUAL IS FUEL, AND IT IS DECIDABLE -/

/-- **★★★★★★ GIVEN ENOUGH FUEL, THE FROZEN PROGRAM LOWERS TO A REAL `BaseCom`.**

The whole chain, composed: `lowerReadyUC` at every fuel (§4), plus `hasCall = false`, gives
`lowerReady`, which `lowerReady_sound` turns into a lowering.

⚠ The `hasCall` hypothesis is the ONLY thing between the frozen program and a `BaseCom`.  It is a
DECIDABLE property of a concrete instantiation — not another theory gap — which is a materially
different position from where this thread started (`toBaseCom` refuses `.call`, full stop).

⚠ AND IT IS NOT DISCHARGED HERE.  Stated as an implication with its antecedent named, because
instantiating `gShor` at realistic parameters unrolls every loop and I have not evaluated it. -/
theorem gShor_lowers_when_fuel_suffices {dim : Nat} (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (off : Nat) (hfuel : (Circ.instantiate envReady aenv fuel env gShor).hasCall = false) :
    ∃ c : BaseCom dim,
      (Circ.instantiate envReady aenv fuel env gShor).toBaseCom aenv dim env off = some c := by
  refine Option.isSome_iff_exists.mp (lowerReady_sound dim aenv _ ?_ env off)
  exact lowerReady_of_lowerReadyUC _ (gShor_stays_lowerReadyUC aenv fuel env) hfuel

/-- **⚠★★★★★ AND THE ANTECEDENT IS LOAD-BEARING** — `lowerReadyUC` permits a `call` that `lowerReady`
rejects, so without `hfuel` the conclusion is unavailable, not merely unproved.

⚠ REUSE: this is `lowerReadyUC_is_weaker` (`CircBaseComBridge.lean:666`), quoted rather than restated,
so the gap is measured by the repo's own discriminating pair. -/
theorem the_fuel_hypothesis_is_load_bearing :
    lowerReadyUC (Circ.call "g" [] MapExpr.idM) = true ∧ lowerReady (Circ.call "g" [] MapExpr.idM) = false :=
  lowerReadyUC_is_weaker

/-- **⚠ THE HONEST POSITION.**

Before this round: the top-level program lowered to `none` and it was unclear what stood in the way.
After it: everything except the fuel bound is discharged, and the fuel bound is decidable at any
concrete instantiation.

⚠ NOT claimed: that the fuel bound holds at any particular parameters.  `hasCall` after instantiation
is checkable but I have not checked it at `gShor`, and `instantiate` unrolls every loop.

⚠⚠ A DRAFT OF THIS SECTION STATED `c.hasCall = false ∨ c.hasCall = true` — EXCLUDED MIDDLE, true of
every circuit, saying nothing.  Written while documenting a thread about vacuity.  It is replaced by
the witness below, which shows the antecedent is actually SATISFIABLE on a frozen gadget. -/
theorem the_fuel_hypothesis_is_satisfiable (aenv : ArrEnv) (env : VarEnv) :
    (Circ.instantiate envReady aenv 2 env
      (Circ.call "cxCascade" [.lit 2, .lit 1, .lit 0, .lit 1, .lit 8] MapExpr.idM)).hasCall = false := rfl

/-- **★ AND AT FUEL 0 IT FAILS** — so the fuel really is what discharges it, and the witness above is
not true for some unrelated reason. -/
theorem at_zero_fuel_the_call_remains (aenv : ArrEnv) (env : VarEnv) :
    (Circ.instantiate envReady aenv 0 env
      (Circ.call "cxCascade" [.lit 2, .lit 1, .lit 0, .lit 1, .lit 8] MapExpr.idM)).hasCall = true := rfl

/-- **★★★★★★ SO A FROZEN GADGET REALLY DOES LOWER, END TO END.**

`gShor_lowers_when_fuel_suffices`'s antecedent, discharged at a real gadget call — the composition
actually fires rather than remaining an implication. -/
theorem cxCascade_call_lowers {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ c : BaseCom dim,
      (Circ.instantiate envReady aenv 2 env
        (Circ.call "cxCascade" [.lit 2, .lit 1, .lit 0, .lit 1, .lit 8] MapExpr.idM)).toBaseCom
          aenv dim env off = some c := by
  refine Option.isSome_iff_exists.mp (lowerReady_sound dim aenv _ ?_ env off)
  exact lowerReady_of_lowerReadyUC _
    (lowerReadyUC_instantiate envReady aenv envReady_all_lowerReadyUC 2 env _ rfl)
    (the_fuel_hypothesis_is_satisfiable aenv env)

#verify_clean beta_call_transport
#verify_clean the_top_level_is_lowerReadyUC
#verify_clean envReady_all_lowerReadyUC
#verify_clean envReady_retains_the_reached_gadgets
#verify_clean gShor_stays_lowerReadyUC
#verify_clean gOnePrime_stays_lowerReadyUC
#verify_clean gShor_lowers_when_fuel_suffices
#verify_clean the_fuel_hypothesis_is_load_bearing
#verify_clean the_fuel_hypothesis_is_satisfiable
#verify_clean at_zero_fuel_the_call_remains
#verify_clean cxCascade_call_lowers

end FormalRV.Shor.ProgramAdapters.SignedTopLevel
