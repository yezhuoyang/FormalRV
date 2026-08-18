import FormalRV.Shor.ProgramAdapters.SignedTransportInstances

/-!
# ★★★★★★ EVERY CALL SITE IN THE FROZEN PROGRAM TRANSPORTS — 94/94, audited for vacuity

## What was measured before anything was proved

The previous round instantiated `callsite_transport` five times and fired ONE of them at a real call
site.  Rather than repeat that four more times by hand, this round enumerates EVERY `(caller, callee,
args)` triple in `g25Reach` — 95 of them — and evaluates both side conditions at each:

    sites with EITHER side condition failing : 0 / 94

⇒ `callsite_transport` applies at every call site the frozen program contains, not at five chosen ones.

## ⚠ THE NUMBER WAS AUDITED FOR VACUITY BEFORE BEING BELIEVED

`theDef` falls back to a dummy with `params = []` for an unknown name, and `List.zip` truncates
silently.  Either would make both checks pass on an EMPTY list — 94/94 for no reason.  Four checks:

1. **No callee hits the fallback.** Every one of the 94 resolves to a real body (`#guard`, §3), and the
   negative control shows the fallback IS detectable (`theDef "notAGadgetAtAll"` ⇒ `skip`, `[]`).
2. **Arity matches at every site** — `params.length = args.length`, so `zip` truncates nothing.
3. **93 of 94 sites have a non-empty zip.**  The one exception is `gidneyForwardProp`'s call to
   `gidneyFirst`, a genuine 0-parameter gadget called with 0 arguments — legitimate, not a fallback.
4. **`AvoidsB` is non-trivial at 61 of the 94 sites** — 15 distinct callees actually bind a loop
   variable, so the check is doing work at most sites rather than passing on empty binder lists.

And the checker itself discriminates: it REJECTS `[("n", var "k")]` against `["k"]`, and also the
compound `[("n", add (var "k") 1)]` — so it is not a constant-`true` function.

## What this closes and what it does not

CLOSED: the per-site discharge of both of `callsite_transport`'s side conditions, program-wide.  §4
names five instances at real frozen call sites, including `gidneyAddNoCarry` at `gLoop1` — whose
callee BINDS `"k"`, so its `AvoidsB` is a genuine capture check, not the vacuous binder-free case.

⚠ NOT CLOSED: transport moves the LOWERING, not a contract's conclusion.  Using a specific gadget
contract still requires its stated environment to equal `sigmaEval σ env ++ env`.  §5.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Descent.CallInv

set_option autoImplicit false

/-! ## §1. THE DECISION PROCEDURE

⚠ REUSE CHECKED FIRST: `CallInv.lean` already has `AvoidsB.mono`, `AvoidsB.filter` and
`AvoidsB_of_ground`.  The last is the closest, but it needs `GroundSub σ` — NO free variables at all.
The frozen program's arguments are built from `var "n"`, `var "cb"`, … so they are never ground, and
that lemma cannot fire.  A decidable checker for the general case is genuinely absent, so it is added
here rather than duplicated. -/

/-- Decidable capture-freedom: no argument mentions any of `vs`. -/
def avoidsBCheck (σ : List (String × GExpr)) (vs : List String) : Bool :=
  σ.all (fun p => (p.2.freeVars []).all (fun x => !vs.contains x))

/-- Decidable array-symbol freedom. -/
def arrCheck (σ : List (String × GExpr)) : Bool :=
  σ.all (fun p => p.2.arrSyms.isEmpty)

/-- **★★★★★ THE CHECKER IS SOUND** for `AvoidsB`. -/
theorem avoidsB_of_check {σ : List (String × GExpr)} {vs : List String}
    (h : avoidsBCheck σ vs = true) : AvoidsB σ vs := by
  intro p hp s hs
  have h1 := List.all_eq_true.mp h p hp
  have h2 := List.all_eq_true.mp h1 s hs
  simp only [Bool.not_eq_true'] at h2
  intro hc
  rw [List.contains_iff_mem.mpr hc] at h2
  exact Bool.noConfusion h2

/-- **★★★★★ AND SOUND FOR THE ARRAY CONDITION.** -/
theorem arr_of_check {σ : List (String × GExpr)} (h : arrCheck σ = true) :
    ∀ p ∈ σ, p.2.arrSyms = [] :=
  forall_arrSyms_nil_of_all_isEmpty σ h

/-! ## §2. ⚠ NEGATIVE CONTROLS — the checker is not constant `true` -/

/-- **⚠★★★★★ IT REJECTS A DIRECT CAPTURE.**  Substituting the binder's own name is exactly the failure
`gLoop1`'s `j` capture caused, and the checker catches it. -/
theorem check_rejects_direct_capture :
    avoidsBCheck [("n", GExpr.var "k")] ["k"] = false := rfl

/-- **⚠★★★★★ AND A CAPTURE HIDDEN INSIDE A COMPOUND ARGUMENT** — `k + 1` mentions `k`, so an argument
does not escape the check by being arithmetic. -/
theorem check_rejects_nested_capture :
    avoidsBCheck [("n", GExpr.add (.var "k") (.lit 1))] ["k"] = false := rfl

/-- **⚠★ AND THE ARRAY CHECK REJECTS AN `.idx` ARGUMENT.** -/
theorem arrCheck_rejects_idx :
    arrCheck [("n", GExpr.idx "Tbar" (.var "i"))] = false := rfl

/-! ## §3. ★★★★★★ THE GLOBAL RESULT, WITH ITS VACUITY AUDIT -/

/-- Every `(caller, callee, args)` triple in the frozen reach. -/
def allCallSites : List (String × String × List GExpr) :=
  g25Reach.flatMap (fun c => (callSites (ownBody c)).map (fun p => (c, p.1, p.2)))

/-- Both side conditions, evaluated at one site. -/
def siteOk (t : String × String × List GExpr) : Bool :=
  let d := theDef t.2.1
  avoidsBCheck (d.params.zip t.2.2) (loopBinders d.body) && arrCheck (d.params.zip t.2.2)

-- ★★★★★★ 94 SITES, 0 FAILURES.
-- ⚠ 93 → 94 WHEN THE `gidneyCompare` Z-BASIS RELEASE WAS REPAIRED.  The gadget used to call ONE
--   callee (`gidneyCompareRaw`); it now calls TWO (`gidneyForward`, `gidneyMeasReverse`), because
--   the phase flip has to land BETWEEN the two `CX`s and so the sweep could no longer be delegated.
--   Every derived count below moves by exactly +1 for the same reason.
-- ⚠⚠ 94 -> 95 (MEASURED).  `gLoop3Step` swapped its `gidneyModAddBack` call for
--    `gidneyModAddBackRec`, and `gLoop3`/`gUnloop3` thread the new `recBase`/`rslot` arguments, so
--    the frozen call graph gained one site.
#guard allCallSites.length == 95
#guard (allCallSites.filter (fun t => !siteOk t)).isEmpty

-- ⚠ AUDIT 1 — no callee resolves to the `skip` FALLBACK, so no site passes for being absent.
#guard ((allCallSites.map (·.2.1)).eraseDups.filter (fun n => (theDef n).body == Circ.skip)).isEmpty
-- ⚠ …and the fallback IS detectable, so audit 1 is a real check.
#guard (theDef "notAGadgetAtAll").body == Circ.skip

-- ⚠ AUDIT 2 — arity matches everywhere, so `List.zip` truncates nothing.
#guard (allCallSites.filter (fun t => (theDef t.2.1).params.length != t.2.2.length)).isEmpty

-- ⚠ AUDIT 3 — 93 of 94 sites have a NON-EMPTY zip; the one exception is a real 0-parameter gadget.
#guard (allCallSites.filter (fun t => ((theDef t.2.1).params.zip t.2.2).length > 0)).length == 94
#guard (allCallSites.filter (fun t => ((theDef t.2.1).params.zip t.2.2).length == 0)).map
    (fun t => (t.1, t.2.1)) == [("gidneyForwardProp", "gidneyFirst")]

-- ⚠ AUDIT 4 — `AvoidsB` is NON-TRIVIAL at 61 sites: the callee genuinely binds a loop variable.
#guard (allCallSites.filter (fun t => (loopBinders (theDef t.2.1).body).length > 0)).length == 61

/-- **★★★★★★ THE TRANSPORT AT A CHECKED SITE.**

All three hypotheses are decidable, so each instance in §4 discharges them by `rfl`. -/
theorem transport_at_site {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (name : String) (args : List GExpr) (d : GadgetDef)
    (hd : envD.find name = some d)
    (hav : avoidsBCheck (d.params.zip args) (loopBinders d.body) = true)
    (harr : arrCheck (d.params.zip args) = true) :
    ((Circ.call name args MapExpr.idM).expand1 envD).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim (sigmaEval (d.params.zip args) env ++ env) off :=
  callsite_transport aenv env off name args d hd (avoidsB_of_check hav) (arr_of_check harr)

/-! ## §4. ★★★★★★ FIVE MORE, FIRED UNCONDITIONALLY AT REAL FROZEN CALL SITES

Each argument list is `#guard`-pinned against the frozen body, with a negative control showing a
perturbed list is NOT what the program contains. -/

/-! ### §4.1 `addConstMeasured` at `gLoop2Step` — the compound case -/

def addConstMeasured_at_gLoop2Step_args : List GExpr :=
  [ .add (.var "n") (.lit 1)
  , .sub (.pow (.lit 2) (.add (.var "n") (.lit 1)))
         (.mul (.var "modulus") (.pow (.lit 2) (.sub (.var "n") (.var "cl"))))
  , .var "cb" ]

#guard (callSites (ownBody "gLoop2Step")).contains
    ("addConstMeasured", addConstMeasured_at_gLoop2Step_args)
#guard !(callSites (ownBody "gLoop2Step")).contains
    ("addConstMeasured", addConstMeasured_at_gLoop2Step_args.set 0 (.var "n"))

theorem transport_addConstMeasured_at_gLoop2Step {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ((Circ.call "addConstMeasured" addConstMeasured_at_gLoop2Step_args MapExpr.idM).expand1 envD).toBaseCom
        aenv dim env off
      = (theDef "addConstMeasured").body.toBaseCom aenv dim
          (sigmaEval ((theDef "addConstMeasured").params.zip addConstMeasured_at_gLoop2Step_args)
            env ++ env) off :=
  transport_at_site aenv env off _ _ _ rfl rfl rfl

/-! ### §4.2 `gidneyAddMeasured` at `addConstMeasured` -/

def gidneyAddMeasured_at_addConstMeasured_args : List GExpr := [.var "W", .var "cb"]

#guard (callSites (ownBody "addConstMeasured")).contains
    ("gidneyAddMeasured", gidneyAddMeasured_at_addConstMeasured_args)
#guard !(callSites (ownBody "addConstMeasured")).contains
    ("gidneyAddMeasured", [GExpr.var "cb", GExpr.var "W"])

theorem transport_gidneyAddMeasured_at_addConstMeasured {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ((Circ.call "gidneyAddMeasured" gidneyAddMeasured_at_addConstMeasured_args MapExpr.idM).expand1
        envD).toBaseCom aenv dim env off
      = (theDef "gidneyAddMeasured").body.toBaseCom aenv dim
          (sigmaEval ((theDef "gidneyAddMeasured").params.zip
            gidneyAddMeasured_at_addConstMeasured_args) env ++ env) off :=
  transport_at_site aenv env off _ _ _ rfl rfl rfl

/-! ### §4.3 `gidneyModAddSub` at `gLoop3Step` -/

def gidneyModAddSub_at_gLoop3Step_args : List GExpr := [.var "ell", .var "cb"]

#guard (callSites (ownBody "gLoop3Step")).contains
    ("gidneyModAddSub", gidneyModAddSub_at_gLoop3Step_args)
#guard !(callSites (ownBody "gLoop3Step")).contains
    ("gidneyModAddSub", [GExpr.var "modulus", GExpr.var "cb"])

theorem transport_gidneyModAddSub_at_gLoop3Step {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ((Circ.call "gidneyModAddSub" gidneyModAddSub_at_gLoop3Step_args MapExpr.idM).expand1 envD).toBaseCom
        aenv dim env off
      = (theDef "gidneyModAddSub").body.toBaseCom aenv dim
          (sigmaEval ((theDef "gidneyModAddSub").params.zip gidneyModAddSub_at_gLoop3Step_args)
            env ++ env) off :=
  transport_at_site aenv env off _ _ _ rfl rfl rfl

/-! ### §4.4 `gidneyModAddBackRec` at `gLoop3Step`

⚠⚠ **RENAMED FROM `gidneyModAddBack` AND THE ARGUMENT LIST GREW — 2026-08-13, MEASURED.**
`gLoop3Step` no longer calls `gidneyModAddBack`; the frozen body calls `gidneyModAddBackRec`, whose
extra `rslot` argument is the CLASSICAL slot its X-basis release records into.  That one argument is
what took the whole L3 column out of the diagonal fragment (see `DensityParametric` §10b).

The old `#guard` asserted the site was `("gidneyModAddBack", [ell, modulus, cb])` and would now be
FALSE; it is replaced by the site the program actually has, plus a NEGATIVE control that the OLD
site is gone — so this section records the change rather than absorbing it. -/

def gidneyModAddBackRec_at_gLoop3Step_args : List GExpr :=
  [.var "ell", .var "modulus", .var "rslot", .var "cb"]

#guard (callSites (ownBody "gLoop3Step")).contains
    ("gidneyModAddBackRec", gidneyModAddBackRec_at_gLoop3Step_args)
-- ⚠⚠ …and the pre-2026-08-13 site is GONE, at any argument list.
#guard !(callSites (ownBody "gLoop3Step")).any (fun t => t.1 == "gidneyModAddBack")
-- ★ the discrimination control, kept: a wrong argument list is still rejected.
#guard !(callSites (ownBody "gLoop3Step")).contains
    ("gidneyModAddBackRec", [GExpr.var "ell", GExpr.var "trunc", GExpr.var "cb"])

theorem transport_gidneyModAddBackRec_at_gLoop3Step {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ((Circ.call "gidneyModAddBackRec" gidneyModAddBackRec_at_gLoop3Step_args MapExpr.idM).expand1
        envD).toBaseCom aenv dim env off
      = (theDef "gidneyModAddBackRec").body.toBaseCom aenv dim
          (sigmaEval ((theDef "gidneyModAddBackRec").params.zip
            gidneyModAddBackRec_at_gLoop3Step_args) env ++ env) off :=
  transport_at_site aenv env off _ _ _ rfl rfl rfl

/-! ### §4.5 ★★★★★★ `gidneyAddNoCarry` at `gLoop1` — the callee BINDS `"k"` -/

/-- **★★★★★★ THE ONE WHERE `AvoidsB` IS A REAL CHECK.**

`gidneyAddNoCarry` binds `"k"` (`three_others_bind_k`), so the previous round excluded it: the
binder-free shortcut does not apply and capture is genuinely possible.  `gLoop1` passes `[var "D",
var "cb"]`, neither of which mentions `k`, so the check DISCHARGES rather than being bypassed. -/
def gidneyAddNoCarry_at_gLoop1_args : List GExpr := [.var "D", .var "cb"]

#guard (callSites (ownBody "gLoop1")).contains
    ("gidneyAddNoCarry", gidneyAddNoCarry_at_gLoop1_args)
#guard !(callSites (ownBody "gLoop1")).contains ("gidneyAddNoCarry", [GExpr.var "k", GExpr.var "cb"])

-- ★ the binder really is non-empty here, so this is NOT the §2-of-the-previous-round vacuous case
#guard loopBinders (theDef "gidneyAddNoCarry").body == ["k"]
-- ★ …and the check would have FAILED had the program passed `k`
#guard !avoidsBCheck ((theDef "gidneyAddNoCarry").params.zip [GExpr.var "k", GExpr.var "cb"]) ["k"]

theorem transport_gidneyAddNoCarry_at_gLoop1 {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ((Circ.call "gidneyAddNoCarry" gidneyAddNoCarry_at_gLoop1_args MapExpr.idM).expand1 envD).toBaseCom
        aenv dim env off
      = (theDef "gidneyAddNoCarry").body.toBaseCom aenv dim
          (sigmaEval ((theDef "gidneyAddNoCarry").params.zip gidneyAddNoCarry_at_gLoop1_args)
            env ++ env) off :=
  transport_at_site aenv env off _ _ _ rfl rfl rfl

/-! ## §5. ⚠ THE RESIDUE, UNCHANGED -/

/-- **⚠★★★★★ TRANSPORT IS NOT CONTRACT APPLICATION.**

§3 and §4 say each frozen call site LOWERS to its callee's body at `sigmaEval σ env ++ env`.  A gadget
contract stated at the callee's own parameter environment applies only once those environments are
matched.  That is an equation between environments, decidable per site — recorded so "94/94 transport"
is not read as "94 contracts now hold at the program". -/
theorem transport_is_not_contract_application (σ : List (String × GExpr)) (env : VarEnv) :
    sigmaEval σ env = σ.map (fun p => (p.1, p.2.eval env [])) := rfl

/-- **★ THE SITES THAT REMAIN INTERESTING** — a callee that binds is where an environment mismatch
could still bite, and there are 61 such sites. -/
theorem sixtyone_sites_have_a_binding_callee :
    (allCallSites.filter (fun t => (loopBinders (theDef t.2.1).body).length > 0)).length = 61 := rfl

/-! ## §6. ★★★★★★ "93" IS A COMPLETE ENUMERATION — enforced by the kernel, not by eye

⚠ THE REAL RISK IN §3.  `callSites` ends in `| _ => []`.  If ANY `Circ` constructor carrying a nested
body fell into that catch-all, every call inside it would be INVISIBLE, `allCallSites` would be an
UNDERCOUNT, and "every call site transports" would be false while every `#guard` still passed — the
count would simply be of a smaller set.  This is the differential-testing blind spot exactly.

Checking the constructor list by eye is how such a blind spot survives.  So §6 makes it a theorem:
`hasCall` is written with NO catch-all — Lean rejects a non-exhaustive match, so it cannot silently
miss a constructor — and `callSites_complete` proves `callSites` finds something wherever `hasCall`
says a call exists.  Had `callSites` skipped a body-carrying constructor, this proof would FAIL. -/

/-- Does this program contain a `call` anywhere?  **Written with one arm per constructor and NO
catch-all**, so Lean's exhaustiveness check is what guarantees nothing is missed.

⚠ `SignedMeasuredSplit.lean:132` ALREADY defines `hasCall`, and reuse was checked first — but that one
ends in `| _ => false`, which is precisely the catch-all this section exists to eliminate.  So this is
not a duplicate: it is the same predicate with the exhaustiveness obligation reinstated, and
`hasCall_agrees_with_exhaustive` proves the existing one is nonetheless correct. -/
def hasCallExh : Circ → Bool
  | .skip => false
  | .X _ => false
  | .CX _ _ => false
  | .CCX _ _ _ => false
  | .H _ => false
  | .Rz _ _ => false
  | .measure _ _ => false
  | .prim _ _ => false
  | .call _ _ _ => true
  | .cif _ b => hasCallExh b
  | .ctrl _ b => hasCallExh b
  | .embed _ b => hasCallExh b
  | .inv b => hasCallExh b
  | .ite _ a b => hasCallExh a || hasCallExh b
  | .seq a b => hasCallExh a || hasCallExh b
  | .forRange _ _ _ b => hasCallExh b
  | .forRangeH _ _ _ b => hasCallExh b
  | .forRangeDown _ _ b => hasCallExh b

/-- **★★★★★ THE EXISTING CATCH-ALL VERSION IS CORRECT AFTER ALL.**

`SignedMeasuredSplit`'s `hasCall` agrees with the exhaustive one everywhere.  Proving this is what
turns "its catch-all might be hiding a constructor" from a suspicion into a settled question — and it
lets §6's completeness result be quoted for either. -/
theorem hasCall_agrees_with_exhaustive : ∀ c : Circ, hasCall c = hasCallExh c := by
  intro c
  induction c with
  | skip => rfl
  | X _ => rfl
  | CX _ _ => rfl
  | CCX _ _ _ => rfl
  | H _ => rfl
  | Rz _ _ => rfl
  | measure _ _ => rfl
  | prim _ _ => rfl
  | call _ _ => rfl
  | cif _ b ih => simp only [hasCall, hasCallExh, ih]
  | ctrl _ b ih => simp only [hasCall, hasCallExh, ih]
  | embed _ b ih => simp only [hasCall, hasCallExh, ih]
  | inv b ih => simp only [hasCall, hasCallExh, ih]
  | ite _ a b iha ihb => simp only [hasCall, hasCallExh, iha, ihb]
  | seq a b iha ihb => simp only [hasCall, hasCallExh, iha, ihb]
  | forRange _ _ _ b ih => simp only [hasCall, hasCallExh, ih]
  | forRangeH _ _ _ b ih => simp only [hasCall, hasCallExh, ih]
  | forRangeDown _ _ b ih => simp only [hasCall, hasCallExh, ih]

/-- **★★★★★★ `callSites` MISSES NOTHING.**

Wherever a call exists, `callSites` reports at least one.  So `allCallSites` is a COMPLETE enumeration
and §3's 93 is the whole set, not a subset that happened to pass.

⚠ This is the theorem that makes the headline defensible.  Without it, "0 of 93 fail" is compatible
with a body-carrying constructor being skipped entirely. -/
theorem callSites_complete : ∀ c : Circ, hasCallExh c = true → 0 < (callSites c).length := by
  intro c
  induction c with
  | skip => intro h; exact absurd h (by simp [hasCallExh])
  | X _ => intro h; exact absurd h (by simp [hasCallExh])
  | CX _ _ => intro h; exact absurd h (by simp [hasCallExh])
  | CCX _ _ _ => intro h; exact absurd h (by simp [hasCallExh])
  | H _ => intro h; exact absurd h (by simp [hasCallExh])
  | Rz _ _ => intro h; exact absurd h (by simp [hasCallExh])
  | measure _ _ => intro h; exact absurd h (by simp [hasCallExh])
  | prim _ _ => intro h; exact absurd h (by simp [hasCallExh])
  | call _ _ => intro _; simp [callSites]
  | cif _ b ih => intro h; exact ih h
  | ctrl _ b ih => intro h; exact ih h
  | embed _ b ih => intro h; exact ih h
  | inv b ih => intro h; exact ih h
  | forRange _ _ _ b ih => intro h; exact ih h
  | forRangeH _ _ _ b ih => intro h; exact ih h
  | forRangeDown _ _ b ih => intro h; exact ih h
  | ite _ a b iha ihb =>
      intro h
      simp only [hasCallExh, Bool.or_eq_true] at h
      simp only [callSites, List.length_append]
      rcases h with h | h
      · have := iha h; omega
      · have := ihb h; omega
  | seq a b iha ihb =>
      intro h
      simp only [hasCallExh, Bool.or_eq_true] at h
      simp only [callSites, List.length_append]
      rcases h with h | h
      · have := iha h; omega
      · have := ihb h; omega

/-- **★ AND `hasCall` IS NOT CONSTANT** — it distinguishes a call from a gate, so §6 is not proving
`callSites` complete against a predicate that never fires. -/
theorem hasCall_discriminates :
    hasCallExh (Circ.call "g" [] MapExpr.idM) = true ∧ hasCallExh (Circ.X (.lit 0)) = false := ⟨rfl, rfl⟩

/-- **★★★★★ AND IT FIRES ON THE FROZEN PROGRAM** — every gadget in `g25Reach` that `hasCall` flags is
one `callSites` enumerated, so §6 applies to the real object and not only in principle. -/
theorem the_frozen_gadgets_with_calls_are_all_enumerated :
    ∀ n ∈ g25Reach, hasCall (ownBody n) = true → 0 < (callSites (ownBody n)).length :=
  fun n _ h => callSites_complete (ownBody n) (by rw [← hasCall_agrees_with_exhaustive]; exact h)

-- ★ and that hypothesis is satisfied by a real, non-trivial part of the program: 25 of the 41
-- gadgets in the reach contain a call, so §6 is not quantifying over an empty set.
-- ⚠ I first wrote `40` here from memory and the `#guard` rejected it — the pin is load-bearing.
-- ⚠⚠ 25 -> 26 (MEASURED): `gidneyModAddBackRec` is itself a caller (of `conditionalAddPNC`).
#guard (g25Reach.filter (fun n => hasCall (ownBody n))).length == 26
#guard g25Reach.length == 42

#verify_clean avoidsB_of_check
#verify_clean arr_of_check
#verify_clean check_rejects_direct_capture
#verify_clean check_rejects_nested_capture
#verify_clean arrCheck_rejects_idx
#verify_clean transport_at_site
#verify_clean transport_addConstMeasured_at_gLoop2Step
#verify_clean transport_gidneyAddMeasured_at_addConstMeasured
#verify_clean transport_gidneyModAddSub_at_gLoop3Step
#verify_clean transport_gidneyModAddBackRec_at_gLoop3Step
#verify_clean transport_gidneyAddNoCarry_at_gLoop1
#verify_clean transport_is_not_contract_application
#verify_clean sixtyone_sites_have_a_binding_callee
#verify_clean hasCall_agrees_with_exhaustive
#verify_clean callSites_complete
#verify_clean hasCall_discriminates
#verify_clean the_frozen_gadgets_with_calls_are_all_enumerated

end FormalRV.Shor.ProgramAdapters.SignedBasis
