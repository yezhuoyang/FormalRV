import FormalRV.Descent.Passes.Admit.AdmitContract

/-!
# Admission by contracts, with shifted placements

`AdmitContract` admits identity-placed calls only (`CallK` asks `m = idM`).  The chain's
`AdmitCall` also admits a call placed by a shift `@ shift(o)` (`shiftOf m = some o`): the callee's
body runs at the caller's offset plus `o`.  This module extends the contract method to both
placements.  A contract's precondition already takes the placement offset, so a shifted call site
meets its callee's contract at `off + o`.

Nothing else changes: `LibKP` asks every body to be admitted under its gadget's precondition, each
call discharged by the callee's contract below the gadget's rank, and `admit_of_contractsP` turns a
body admitted against the contracts into `AdmitL` with `AdmitCall`, at every call depth above the
ranks.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM

variable (gs : GadgetEnv) (admS : Circ → VarEnv → Nat → Prop) (D : Nat) (ae : ArrEnv)
  (K : String → Contract)

/-- ★ **A call site meets its callee's contract below rank `r`**, identity-placed or shifted. -/
def CallKP (r : Nat) (g : String) (as : List GExpr) (m : MapExpr) (env : VarEnv) (off : Nat) :
    Prop :=
  ∃ d, gs.find g = some d ∧ isRev g = false ∧ d.params.length = as.length ∧
    (K g).rank (calleeEnv ae d as env) < r ∧
    ((m = MapExpr.idM ∧ (K g).pre (calleeEnv ae d as env) off) ∨
      (∃ o, shiftOf m = some o ∧ (K g).pre (calleeEnv ae d as env) (off + o.eval env ae)))

/-- ★★ **The library meets its contracts**, with both placements. -/
def LibKP : Prop :=
  ∀ g d, gs.find g = some d → ∀ R, dict d.body = some R → ∀ env off, (K g).pre env off →
    AdmitL (CallKP gs ae K ((K g).rank env)) admS D ae env off R

variable {gs admS D ae K}

theorem CallKP.mono {r r' : Nat} (hr : r ≤ r') {g : String} {as : List GExpr} {m : MapExpr}
    {env : VarEnv} {off : Nat} (h : CallKP gs ae K r g as m env off) :
    CallKP gs ae K r' g as m env off := by
  obtain ⟨d, hd, hrev, har, hrank, hcase⟩ := h
  exact ⟨d, hd, hrev, har, by omega, hcase⟩

/-- An identity-placed contract call is a placed one. -/
theorem CallKP.of_callK {r : Nat} {g : String} {as : List GExpr} {m : MapExpr} {env : VarEnv}
    {off : Nat} (h : CallK gs ae K r g as m env off) : CallKP gs ae K r g as m env off := by
  obtain ⟨d, hd, hrev, har, hm, hpre, hrank⟩ := h
  exact ⟨d, hd, hrev, har, hrank, Or.inl ⟨hm, hpre⟩⟩

/-- ★★★ **Contracts admit calls, either placement**: a call site meeting its callee's contract
below rank `n` is admitted to call depth `n`. -/
theorem callKP_admit (hlib : LibKP gs admS D ae K) :
    ∀ n g as m env off, CallKP gs ae K n g as m env off → AdmitCall gs admS D ae n g as m env off
  | 0, _, _, _, _, _, ⟨_, _, _, _, hrank, _⟩ => absurd hrank (Nat.not_lt_zero _)
  | n + 1, g, as, m, env, off, ⟨d, hd, hrev, har, hrank, hcase⟩ => by
      have hle : (K g).rank (calleeEnv ae d as env) ≤ n := by omega
      have ih : ∀ g' as' m' env' off',
          CallKP gs ae K ((K g).rank (calleeEnv ae d as env)) g' as' m' env' off' →
          AdmitCall gs admS D ae n g' as' m' env' off' :=
        fun g' as' m' env' off' hc ↦ callKP_admit hlib n g' as' m' env' off' (hc.mono hle)
      refine ⟨d, hd, hrev, har, ?_⟩
      rcases hcase with ⟨hm, hpre⟩ | ⟨o, ho, hpre⟩
      · exact Or.inl ⟨hm, fun R hR ↦
          AdmitL.mono ih (calleeEnv ae d as env) off R (hlib g d hd R hR _ off hpre)⟩
      · exact Or.inr ⟨o, ho, fun R hR ↦
          AdmitL.mono ih (calleeEnv ae d as env) _ R (hlib g d hd R hR _ _ hpre)⟩

/-- ★★★★ **A body admitted against the contracts is admitted**, to every call depth `n` above the
ranks of its call sites, with both placements. -/
theorem admit_of_contractsP (hlib : LibKP gs admS D ae K) (n : Nat) (env : VarEnv) (off : Nat)
    (R : List (Item Run)) (h : AdmitL (CallKP gs ae K n) admS D ae env off R) :
    AdmitL (AdmitCall gs admS D ae n) admS D ae env off R :=
  AdmitL.mono (fun g as m env off hc ↦ callKP_admit hlib n g as m env off hc) env off R h

/-- `LibKP` from a per-gadget statement over the library's members. -/
theorem libKP_of_mem (h : ∀ d ∈ gs, ∀ R, dict d.body = some R → ∀ env off,
      (K d.name).pre env off → AdmitL (CallKP gs ae K ((K d.name).rank env)) admS D ae env off R) :
    LibKP gs admS D ae K := by
  intro g d hd R hR env off hpre
  have hmem : d ∈ gs := List.mem_of_find?_eq_some hd
  have hname : d.name = g := by
    have := List.find?_some hd
    simpa using this
  subst hname
  exact h d hmem R hR env off hpre

#verify_clean callKP_admit
#verify_clean admit_of_contractsP
#verify_clean libKP_of_mem

end FormalRV.Descent.Passes
