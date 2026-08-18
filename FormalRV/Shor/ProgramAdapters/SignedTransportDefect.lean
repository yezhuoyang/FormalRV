import FormalRV.Shor.ProgramAdapters.SignedTransportGlobal

/-!
# ⚠⚠★★★★★★ ERRATUM — MY OWN "93/93 TRANSPORT" HEADLINE WAS REFUTED, TWICE

An adversarial audit of `SignedTransportGlobal` and `SignedTransportInstances` found two independent
defects.  I re-measured both myself and CONFIRMED both.  This module records them as THEOREMS rather
than deleting the claim, and states what actually survives.

## ⚠ DEFECT 1 — the transports are `none = none` at every gadget I named

`Circ.toBaseCom` refuses `.call`, `.inv` and `.prim` (`GateLangLower.lean:148-151`) and `.seq`
propagates `none` (`:122-125`).  `Circ.substE` maps a `.call` to a `.call` (`GateLang.lean:384`), so a
callee whose body still CONTAINS a call lowers to `none` on BOTH sides of

    ((Circ.call name args).expand1 envD).toBaseCom … = d.body.toBaseCom …

⇒ the equation is `none = none`.  **All six gadgets I fired unconditionally have call-containing
bodies** (§1.3), so all six transport theorems — `transport_conditionalAddPNC_at_gLoop2Step`,
`transport_addConstMeasured_at_gLoop2Step`, `transport_gidneyAddMeasured_at_addConstMeasured`,
`transport_gidneyModAddSub_at_gLoop3Step`, `transport_gidneyModAddBack_at_gLoop3Step`,
`transport_gidneyAddNoCarry_at_gLoop1` — are true but CONTENTLESS.

Measured: only **51 of the 93** sites have a callee whose body lowers at all; 16 distinct callees.

⚠ `#verify_clean` does not detect this.  Axiom-cleanliness is not non-vacuity — the same lesson the
repo already records, arrived at again from a new direction.

## ⚠ DEFECT 2 — "0 of 93 fail" excluded the sites that FAIL

`g25Reach` is the 42 gadgets reachable FROM `gOnePrime`; `gOnePrime`, `gApproxModexp` and `gShor` are
plain `Circ` defs, not `GadgetDef`s, so they are in neither `g25Reach` nor `envD`.  `allCallSites`
never saw them.

Counting them adds **32 sites, of which 12 FAIL** — the top level passes `.idx` arguments
(`Pm1[i]`, `Pmod[i]`) to `gLoop2`/`gLoop3`/`gUnloop2`/`gUnloop3`, and `arrCheck` rejects an `.idx`
argument by construction (`arrCheck_rejects_idx`).

⇒ the true figure is **12 failures out of 125 sites**, not 0 out of 93.  The clean number came from a
denominator that excluded exactly the failing sites.  `gGradientPrep` and `gQftMeasure` are further
`envD` gadgets outside `g25Reach`, so 127 is still a LOWER bound.

## What survives

The side-condition machinery is sound and was independently confirmed: `avoidsB_of_check`,
`arr_of_check`, `callSites_complete`, `hasCall_agrees_with_exhaustive`, and the negative controls.  The
defect is in what the transport's CONCLUSION says, and in which sites were counted — not in the checks.

§3 gives the corrected statement: transport has content exactly at a callee whose body is call-free,
and that is a decidable property (`lowerable`).
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Descent.CallInv

set_option autoImplicit false

/-! ## §1. ⚠ DEFECT 1 — THE LOWERING REFUSES A CALL -/

/-- **⚠★★★★★★ `toBaseCom` REFUSES A CALL.**  This one line is the whole of defect 1. -/
theorem toBaseCom_call_is_none (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (name : String) (args : List GExpr) :
    (Circ.call name args MapExpr.idM).toBaseCom aenv dim env off = none := rfl

/-- …and `.inv` and `.prim` likewise, so "call-free" must exclude all three. -/
theorem toBaseCom_inv_prim_are_none (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (b : Circ) (name : String) (args : List GExpr) :
    (Circ.inv b).toBaseCom aenv dim env off = none
      ∧ (Circ.prim name args).toBaseCom aenv dim env off = none := ⟨rfl, rfl⟩

/-- Decidable: does this body lower to anything at all?  `false` ⇒ `toBaseCom` is `none`, so any
transport equation about it is `none = none`. -/
def lowerable : Circ → Bool
  | .call _ _ _ => false
  | .inv _ => false
  | .prim _ _ => false
  | .seq a b => lowerable a && lowerable b
  | .ite _ a b => lowerable a && lowerable b
  | .cif _ b => lowerable b
  | .ctrl _ b => lowerable b
  | .embed _ b => lowerable b
  | .forRange _ _ _ b => lowerable b
  | .forRangeH _ _ _ b => lowerable b
  | .forRangeDown _ _ b => lowerable b
  | _ => true

/-- **⚠★★★★★★ ALL SIX GADGETS I FIRED HAVE NON-LOWERING BODIES.**

Every "unconditional transport at a frozen call site" from the previous two rounds was an equation
between two `none`s.  Pinned here so the refutation cannot quietly disappear. -/
theorem the_six_i_fired_do_not_lower :
    lowerable (theDef "conditionalAddPNC").body = false
      ∧ lowerable (theDef "addConstMeasured").body = false
      ∧ lowerable (theDef "gidneyAddMeasured").body = false
      ∧ lowerable (theDef "gidneyModAddSub").body = false
      ∧ lowerable (theDef "gidneyModAddBack").body = false
      ∧ lowerable (theDef "gidneyAddNoCarry").body = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **⚠★★★★★ THE CONCRETE INSTANCE**, spelled out: `gidneyModAddSub`'s body IS a single call, so its
lowering is `none` outright — no induction needed to see the vacuity. -/
theorem gidneyModAddSub_body_lowers_to_none (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) :
    (theDef "gidneyModAddSub").body.toBaseCom aenv dim env off = none := rfl

-- ⚠ ONLY 51 OF THE 95 SITES have a callee that lowers at all.
-- ⚠ 93 → 94 and 42 → 43 WHEN THE `gidneyCompare` Z-BASIS RELEASE WAS REPAIRED: the gadget now
--   calls `gidneyForward` + `gidneyMeasReverse` instead of the single `gidneyCompareRaw`.
--   `lowerable` itself is UNCHANGED at 51 — the new site's callee does not lower either, so the
--   repair moved the denominator, not the transport.
#guard (allCallSites.filter (fun t => lowerable (theDef t.2.1).body)).length == 51
-- ⚠ …i.e. 44 of the 95 are sites where the transport says `none = none`.
-- ⚠ 43 → 44 (MEASURED) WHEN `gLoop3Step` SWAPPED `gidneyModAddBack` FOR `gidneyModAddBackRec`:
--   the call graph gained one site (94 → 95) and the new callee does not lower either, so
--   `lowerable` is UNCHANGED at 51 and the whole increment lands on this side.
#guard (allCallSites.filter (fun t => !lowerable (theDef t.2.1).body)).length == 44
-- ★ and `lowerable` discriminates — 16 distinct callees DO lower.
#guard ((allCallSites.map (·.2.1)).eraseDups.filter (fun n => lowerable (theDef n).body)).length == 16

/-! ## §2. ⚠ DEFECT 2 — THE DENOMINATOR EXCLUDED THE FAILING SITES -/

/-- The top-level programs' call sites.  ⚠ `gOnePrime`, `gApproxModexp` and `gShor` are plain `Circ`
defs, NOT `GadgetDef`s, so `g25Reach` — and therefore `allCallSites` — never saw them. -/
def topLevelSites : List (String × String × List GExpr) :=
  (callSites (gOnePrime (GExpr.var "i"))).map (fun p => ("gOnePrime", p.1, p.2))
    ++ (callSites gApproxModexp).map (fun p => ("gApproxModexp", p.1, p.2))
    ++ (callSites gShor).map (fun p => ("gShor", p.1, p.2))

-- ⚠ 32 SITES THE HEADLINE NEVER COUNTED.
#guard topLevelSites.length == 32

-- ★★★★★★ ARITY AT THE TOP LEVEL — THE CHECK THAT WAS MISSING ON THIS SIDE.
-- `SignedTransportGlobal`'s AUDIT 2 checks `params.length == args.length` for the GADGET sites, but
-- it runs on `allCallSites`, which excludes the top level (that is this file's whole point).
-- ⚠ WHY IT MATTERS: `Circ.call` binds parameters POSITIONALLY and does NOT check arity, so a call
-- left at a stale argument count does not error — it SILENTLY MIS-BINDS every later argument and
-- the program builds green while describing a different circuit.  Adding a parameter to a gadget
-- is therefore a change no type-checker catches at its call sites.
#guard (topLevelSites.filter (fun t => (theDef t.2.1).params.length != t.2.2.length)).isEmpty

-- ⚠ …and the check DISCRIMINATES: a deliberately short argument list is caught.
#guard ¬ ([("gOnePrime", "gLoop3", ([] : List GExpr))].filter
    (fun t => (theDef t.2.1).params.length != t.2.2.length)).isEmpty
-- ⚠⚠ AND 12 OF THEM FAIL — so "0 failures" was an artefact of the denominator.
#guard (topLevelSites.filter (fun t => !siteOk t)).length == 12
-- ⚠ the cause is `.idx` arguments, rejected by `arrCheck` exactly as its negative control shows.
#guard (topLevelSites.filter (fun t => !arrCheck ((theDef t.2.1).params.zip t.2.2))).length == 12
#guard ((topLevelSites.filter (fun t => !siteOk t)).map (·.2.1)).eraseDups
    == ["gLoop2", "gLoop3", "gUnloop3", "gUnloop2"]
-- ★ the top level is genuinely outside both the reach and the gadget environment
#guard !g25Reach.contains "gOnePrime" && !g25Reach.contains "gShor"

/-- **⚠★★★★★★ THE CORRECTED GLOBAL FIGURE.**

127 sites counted, 12 failing — not 0 of 95.  ⚠ 126 → 127 and 94 → 95 on 2026-08-13 (MEASURED):
`gLoop3Step` swapped `gidneyModAddBack` for `gidneyModAddBackRec`, adding a site.  ★ THE FAILING
COUNT DID NOT MOVE — it is still exactly 12 — so the new site is `siteOk` and the defect this
module records is unchanged in extent.  ⚠ And 127 is still a LOWER bound: `gGradientPrep` and
`gQftMeasure` are `envD` gadgets outside `g25Reach`, so their bodies' sites remain uncounted. -/
theorem the_corrected_count :
    (allCallSites ++ topLevelSites).length = 127
      ∧ ((allCallSites ++ topLevelSites).filter (fun t => !siteOk t)).length = 12 :=
  ⟨rfl, rfl⟩

/-! ## §3. ★★★★★ WHAT ACTUALLY SURVIVES -/

/-- **★★★★★★ THE NON-VACUOUS TRANSPORT.**

Stated so the conclusion is an equation between REAL lowerings: given that the callee's body lowers to
`some c`, the frozen call site lowers to that same `c`.  A `none = none` instance cannot satisfy the
hypothesis, so this statement cannot be discharged vacuously the way the previous rounds' were.

⚠ THE HYPOTHESIS IS THE WORK.  It is exactly what the six gadgets I named cannot supply. -/
theorem transport_at_site_some {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (name : String) (args : List GExpr) (d : GadgetDef) (c : BaseCom dim)
    (hd : envD.find name = some d)
    (hav : avoidsBCheck (d.params.zip args) (loopBinders d.body) = true)
    (harr : arrCheck (d.params.zip args) = true)
    (hsome : d.body.toBaseCom aenv dim (sigmaEval (d.params.zip args) env ++ env) off = some c) :
    ((Circ.call name args MapExpr.idM).expand1 envD).toBaseCom aenv dim env off = some c := by
  rw [transport_at_site aenv env off name args d hd hav harr]
  exact hsome

/-- **★ AND THE HYPOTHESIS IS SATISFIABLE IN PRINCIPLE** — 16 callees have call-free bodies, so
`transport_at_site_some` is not a statement about an empty class.

⚠ Satisfiable is NOT satisfied: producing the `some c` at a concrete environment is the next step, and
`toBaseCom` being `noncomputable` means it cannot be discharged by `#eval`/`#guard`. -/
theorem cxCascade_body_is_call_free : lowerable (theDef "cxCascade").body = true := rfl

/-- **⚠★★★★★ AND THE DEEPER CONSEQUENCE, RECORDED.**

`loopBinders` is not hereditary through `.call` — a callee's own binders are invisible to it.  That is
harmless while the `call` arm is `none = none`, but the moment transport is made contentful by
EXPANDING first, `loopBinders d.body` becomes the wrong (too small) binder set and the capture check
must run against the binders of the FULLY EXPANDED body.

So defect 1 is not merely "the theorems say less than claimed" — repairing it changes which `AvoidsB`
obligation is the right one.  Recorded before the repair, not discovered during it. -/
theorem loopBinders_sees_nothing_through_a_call (name : String) (args : List GExpr) :
    loopBinders (Circ.call name args MapExpr.idM) = [] := rfl

/-- **⚠ AND THAT IS NOT A HARMLESS EMPTY LIST** — the callee it names really does bind. -/
theorem the_callee_it_ignores_really_binds :
    loopBinders (Circ.call "gidneyAddNoCarry" [] MapExpr.idM) = []
      ∧ loopBinders (theDef "gidneyAddNoCarry").body = ["k"] := ⟨rfl, rfl⟩

#verify_clean toBaseCom_call_is_none
#verify_clean toBaseCom_inv_prim_are_none
#verify_clean the_six_i_fired_do_not_lower
#verify_clean gidneyModAddSub_body_lowers_to_none
#verify_clean the_corrected_count
#verify_clean transport_at_site_some
#verify_clean cxCascade_body_is_call_free
#verify_clean loopBinders_sees_nothing_through_a_call
#verify_clean the_callee_it_ignores_really_binds

end FormalRV.Shor.ProgramAdapters.SignedBasis
