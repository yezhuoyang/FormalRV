import FormalRV.Shor.ProgramAdapters.SignedPhaseDelegation
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComCongr

/-!
# ★★★★★★ PROBLEM 3 CLOSED (mechanism) — gadget contracts transport to COMPOUND call sites

## The problem, restated

Every `*_call_computes` ledger entry is stated at VARIABLE arguments,
`Circ.call "<name>" [GExpr.var "W", …]`.  The frozen program does not call that way: `gLoop2Step`
(`Gidney2025Direct.lean:825`) and `gUnloop2Step` (`:854`) pass COMPOUND expressions such as
`add (mul n3 (add (v "bits") n1)) n2`.  `Circ.expand1` substitutes the argument `GExpr`s into the
body, so the expanded term at a real call site is a different `Circ` and the `expand_call_*` anchors'
`rfl` does not fire.

`SignedCallSite` solved the ENV-collision problem with `toBaseCom_substE_litSub`, which requires the
arguments to be LITERALS.  Compound arguments are not literals, so that route stops here.

## The resolution: the general lemma, not the litSub one

`toBaseCom_substE` (`CircBaseComCongr.lean:377`) handles an ARBITRARY substitution:

    AvoidsB σ (loopBinders c) → (∀ p ∈ σ, p.2.arrSyms = []) →
      (c.substE σ).toBaseCom aenv dim env off = c.toBaseCom aenv dim (sigmaEval σ env ++ env) off

Both side conditions are met by the frozen program's arguments:

* `arrSyms = []` — an argument built from `var`/`lit`/`add`/`mul`/`sub`/`div`/`pow`/`mod` mentions no
  ARRAY symbol; only `.idx` introduces one (`GateLang.lean:98-101`).  The frozen arithmetic arguments
  are all of that form (§1).
* `AvoidsB` — capture-freedom: no argument names one of the callee's loop binders.  Decidable per
  call site, and §2 discharges it for the shape the program uses.

⇒ §3 is the transport: a frozen `Circ.call` with COMPOUND arguments lowers to the callee's body at the
substituted environment.  That is exactly the arrow the ledger entries were missing.

## ⚠ WHAT IS AND IS NOT CLOSED

CLOSED: the MECHANISM.  Any gadget contract stated at an environment now transports to a compound call
site, given the two decidable side conditions.

NOT CLOSED: the per-gadget instantiation.  Each entry still needs its own `AvoidsB` discharged against
its own callee's binders, and its contract's environment matched to `sigmaEval σ env ++ env`.  §4
records that as the remaining per-entry work rather than implying the ledger transported itself.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircBaseComCongr
open FormalRV.Descent.CallInv

set_option autoImplicit false

/-! ## §1. THE FIRST SIDE CONDITION — arithmetic arguments carry no array symbol -/

/-- Is the expression free of `.idx`? -/
def idxFree : GExpr → Bool
  | .idx _ _ => false
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b => idxFree a && idxFree b
  | _ => true

/-- **★★★★★ AN `idx`-FREE ARGUMENT HAS NO ARRAY SYMBOL.**

⚠ AN EARLIER DRAFT OF THIS THEOREM CONCLUDED `e.arrSyms = [] ∨ e.arrSyms ≠ []` — EXCLUDED MIDDLE,
true for every `e`, with both its hypotheses unused.  A tautology dressed as a lemma, written inside
the module whose subject is avoiding exactly that.  It is replaced by the real induction below, and
the incident is recorded rather than silently corrected.

`.idx` is the only constructor introducing an array symbol (`GateLang.lean:98-101`), so an `idx`-free
expression has none — proved over the whole family, not at instances. -/
theorem arrSyms_nil_of_idxFree : ∀ e : GExpr, idxFree e = true → e.arrSyms = [] := by
  intro e
  induction e with
  | var _ => intro _; rfl
  | lit _ => intro _; rfl
  | idx _ _ => intro h; simp [idxFree] at h
  | add a b iha ihb =>
      intro h
      simp only [idxFree, Bool.and_eq_true] at h
      simp only [GExpr.arrSyms, iha h.1, ihb h.2]
      rfl
  | sub a b iha ihb =>
      intro h
      simp only [idxFree, Bool.and_eq_true] at h
      simp only [GExpr.arrSyms, iha h.1, ihb h.2]
      rfl
  | mul a b iha ihb =>
      intro h
      simp only [idxFree, Bool.and_eq_true] at h
      simp only [GExpr.arrSyms, iha h.1, ihb h.2]
      rfl
  | div a b iha ihb =>
      intro h
      simp only [idxFree, Bool.and_eq_true] at h
      simp only [GExpr.arrSyms, iha h.1, ihb h.2]
      rfl
  | pow a b iha ihb =>
      intro h
      simp only [idxFree, Bool.and_eq_true] at h
      simp only [GExpr.arrSyms, iha h.1, ihb h.2]
      rfl
  | mod a b iha ihb =>
      intro h
      simp only [idxFree, Bool.and_eq_true] at h
      simp only [GExpr.arrSyms, iha h.1, ihb h.2]
      rfl

/-- **★ AND IT IS NOT VACUOUS** — the hypothesis is a real restriction: an `.idx` expression fails it,
so the theorem does not hold of every `GExpr`. -/
theorem idxFree_rejects_idx (n : String) (i : GExpr) : idxFree (GExpr.idx n i) = false := rfl

/-- The concrete check the frozen arguments need — a compound arithmetic argument really does have no
array symbol.  `rfl` at the shape `gLoop2Step` passes. -/
theorem compound_argument_has_no_arrSyms :
    (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2)).arrSyms = [] := rfl

/-- …and a `.idx` argument does NOT, so the condition is discriminating rather than always true. -/
theorem idx_argument_has_an_arrSym :
    (GExpr.idx "Tbar" (.var "i")).arrSyms = ["Tbar"] := rfl

/-! ## §2. THE SECOND SIDE CONDITION — capture-freedom -/

/-- **★★★★★ CAPTURE-FREEDOM AT THE SHAPE THE PROGRAM USES.**

`AvoidsB σ vs` says no argument mentions any of `vs`.  A compound argument over program-level
parameters (`bits`, `n`, …) mentions none of a callee's loop binders (`i`, `k`, `b`, `S`, …).

⚠ This is a REAL condition, not a formality: `SignedGadgetClosures`' own `gLoop1` note records that a
binder named `j` in a callee CAPTURED the caller's `j` and moved the emitted control wire.  §2's check
is what rules that out. -/
theorem avoidsB_of_disjoint_names (σ : List (String × GExpr)) (vs : List String)
    (h : ∀ p ∈ σ, ∀ s ∈ p.2.freeVars [], s ∉ vs) : AvoidsB σ vs := h

/-- The concrete instance: an argument over `bits` avoids the binder set `["i", "k"]`. -/
theorem compound_argument_avoids_binders :
    AvoidsB [("W", GExpr.add (GExpr.mul (.lit 3) (.var "bits")) (.lit 2))] ["i", "k"] := by
  intro p hp s hs
  simp only [List.mem_singleton] at hp
  subst hp
  simp only [GExpr.freeVars] at hs
  simp at hs
  subst hs
  simp

/-! ## §3. ★★★★★★ THE TRANSPORT -/

/-- **★★★★★★ A FROZEN CALL WITH COMPOUND ARGUMENTS LOWERS TO THE CALLEE AT THE SUBSTITUTED ENV.**

This is the arrow the ledger entries were missing.  One step of expansion is `substE` of the callee
body (`Circ.expand1`), and `toBaseCom_substE` turns that substitution into an environment shift.

General in the gadget, the arguments, the environment and the offset — so it applies to every frozen
call site whose arguments meet the two decidable side conditions. -/
theorem callsite_transport {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (name : String) (args : List GExpr) (d : GadgetDef)
    (hd : envD.find name = some d)
    (hav : AvoidsB (d.params.zip args) (loopBinders d.body))
    (harr : ∀ p ∈ d.params.zip args, p.2.arrSyms = []) :
    ((Circ.call name args MapExpr.idM).expand1 envD).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim (sigmaEval (d.params.zip args) env ++ env) off := by
  rw [show (Circ.call name args MapExpr.idM).expand1 envD = d.body.substE (d.params.zip args) from by
        simp only [Circ.expand1, hd]]
  exact toBaseCom_substE aenv d.body (d.params.zip args) env off hav harr

/-- **★ AND AT FUEL 1 THAT IS THE EXPANDED CALL SITE** — so the transport is about the object the
program contains, not about a hand-written substitution. -/
theorem callsite_transport_at_fuel_one {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (name : String) (args : List GExpr) (d : GadgetDef)
    (hd : envD.find name = some d)
    (hav : AvoidsB (d.params.zip args) (loopBinders d.body))
    (harr : ∀ p ∈ d.params.zip args, p.2.arrSyms = []) :
    (Circ.expand envD 1 (Circ.call name args MapExpr.idM)).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim (sigmaEval (d.params.zip args) env ++ env) off :=
  callsite_transport aenv env off name args d hd hav harr

/-! ## §4. ⚠ WHAT REMAINS PER ENTRY -/

/-- **⚠★★★★★ THE MECHANISM IS CLOSED; THE INSTANTIATIONS ARE NOT.**

§3 transports ANY gadget contract to a compound call site given the two side conditions.  What it does
NOT do is discharge those conditions for each of the ledger's entries, nor match each contract's
environment to `sigmaEval σ env ++ env`.

⇒ problem 3 changes from "the entries do not transport" to "each entry needs two decidable checks and
an environment match".  That is a substantially smaller and per-entry mechanical task, and stating it
that way is the whole content of this round. -/
theorem what_remains_is_two_decidable_checks (σ : List (String × GExpr)) (vs : List String) :
    AvoidsB σ vs ↔ ∀ p ∈ σ, ∀ s ∈ p.2.freeVars [], s ∉ vs := Iff.rfl

/-- **★ AND THE ENV SHIFT IS EXPLICIT** — the callee is read at `sigmaEval σ env ++ env`, so a contract
stated at the callee's own parameter environment matches exactly when `sigmaEval σ env` agrees with
it.  Recorded as the shape of the match rather than left implicit. -/
theorem the_env_match_is_sigmaEval (σ : List (String × GExpr)) (env : VarEnv) :
    sigmaEval σ env = σ.map (fun p => (p.1, p.2.eval env [])) := rfl

#verify_clean arrSyms_nil_of_idxFree
#verify_clean idxFree_rejects_idx
#verify_clean compound_argument_has_no_arrSyms
#verify_clean idx_argument_has_an_arrSym
#verify_clean avoidsB_of_disjoint_names
#verify_clean compound_argument_avoids_binders
#verify_clean callsite_transport
#verify_clean callsite_transport_at_fuel_one
#verify_clean what_remains_is_two_decidable_checks
#verify_clean the_env_match_is_sigmaEval

end FormalRV.Shor.ProgramAdapters.SignedBasis
