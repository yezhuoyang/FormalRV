/-
  FormalRV.Shor.ProgramAdapters.CircBaseComCongr
  ══════════════════════════════════════════════
  TRANSLATION tier.  ★★★★★ **THE DENSITY RAIL RESPECTS ENVIRONMENT EQUALITY — the rung the whole
  call-elimination stack stands on.**

  ## Why this is the blocker's foundation

  `Circ.toBaseCom`'s `.call` arm is `none` (`GateLangLower.lean:148`), so no composite frozen gadget —
  `accYSwapG`, `ctrlAddConst`, `cosetPrepFromZero`, `ge2021Unlookup`'s five call factors, the modexp
  fold — has a density-rail statement available even in principle.  The fix is a substitution lemma
  letting a `Circ.call` be replaced by its instantiated body inside a density proof.

  The `wires` rail already has that development (`CircSubst.wires_substE`, `:178`).  Its proof rests on
  `CircSubst.wires_congr` (`:71`): **a loop body is substituted under a FILTERED substitution, and the
  resulting environment is only LOOKUP-equal to the target, never syntactically equal.**  Concretely
  the `forRange` arm has to reconcile

      sigmaEval (σ.filter (· ≠ v)) ((v,k) :: env) ++ ((v,k) :: env)      -- what substitution produces
      (v,k) :: (sigmaEval σ env ++ env)                                   -- what the target needs

  which agree on every lookup and on nothing else.  Without a congruence lemma the induction cannot
  even be stated, let alone closed.

  ⚠ **The density rail had no such congruence.**  A grep for `toBaseCom`+`congr` returns nothing.
  This module supplies it, for `toBaseCom` and for `toGate?`.

  ⚠ 2026-08-13: `toBaseCom`'s quantum-`ctrl` arm USED TO route through `toGate?`, which is why the
  two were proved together here.  It no longer does — see §1b.  The two rails are now independent;
  the `toGate?` results (§1, §3, §3b) stand on their own for the reversible rail.

  ## The abstraction

  `EnvEq` (`Descent/CallInv.lean:459`) is the repo's existing "these environments agree on every
  lookup" predicate, with `EnvEq.cons` (`:464`) for pushing a common binder — exactly what a loop arm
  needs.  §1/§2 extend it to the two lowering functions.  Nothing new is invented; the point is that
  `EnvEq` now reaches the density rail.

  ⇒ Reusable well beyond call-elimination: ANY proof that needs to re-present an environment (reorder,
  drop a shadowed binding, replace `sigmaEval` bookkeeping) can now do so on `toBaseCom`.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircSubst
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircLitSub
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircBaseComCongr

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CallInv (EnvEq eval_congr pred_congr)
open FormalRV.Shor.ProgramAdapters.CircLitSub
  (litSub litSub_filter eval_subst_lit eval_subst_pred_lit envEq_bind_lit zip_map_litSub)

set_option autoImplicit false

/-! ## §1. `toGate?` RESPECTS `EnvEq`

⚠ This section was originally load-bearing for §2, because `toBaseCom`'s quantum-`ctrl` arm lowered
its body through `toGate?`.  Since the 2026-08-13 rewiring (§1b) it no longer does, so §1 is now a
statement about the REVERSIBLE rail alone — it is still what `CircSubst`'s `wires`/`toGate?` clients
need, and §3/§3b still use `toGate?_congr` at their loop arms. -/

/-- **★★★★ THE REVERSIBLE LOWERING RESPECTS ENVIRONMENT EQUALITY.**

Every arm either evaluates a `GExpr` (handled by `eval_congr`), recurses, or is constant. -/
theorem toGate?_congr : ∀ (c : Circ) {e₁ e₂ : VarEnv}, EnvEq e₁ e₂ → ∀ (aenv : ArrEnv),
    c.toGate? e₁ aenv = c.toGate? e₂ aenv := by
  intro c
  induction c with
  | skip => intro _ _ _ _; rfl
  | X q => intro _ _ h aenv; simp only [Circ.toGate?, eval_congr h aenv q]
  | CX a b => intro _ _ h aenv; simp only [Circ.toGate?, eval_congr h aenv a, eval_congr h aenv b]
  | CCX a b c =>
      intro _ _ h aenv
      simp only [Circ.toGate?, eval_congr h aenv a, eval_congr h aenv b, eval_congr h aenv c]
  | H _ => intro _ _ _ _; rfl
  | Rz _ _ => intro _ _ _ _; rfl
  | measure _ _ => intro _ _ _ _; rfl
  | cif _ _ _ => intro _ _ _ _; rfl
  | cifPar _ _ _ _ _ _ => intro _ _ _ _; rfl
  | call _ _ => intro _ _ _ _; rfl
  | prim _ _ => intro _ _ _ _; rfl
  | ctrl q b ih =>
      intro _ _ h aenv
      simp only [Circ.toGate?, ih h aenv, eval_congr h aenv q]
  | embed o b ih =>
      intro _ _ h aenv
      simp only [Circ.toGate?, ih h aenv, eval_congr h aenv o]
  | ite p a b iha ihb =>
      intro _ _ h aenv
      simp only [Circ.toGate?, pred_congr h aenv p, iha h aenv, ihb h aenv]
  | seq a b iha ihb =>
      intro _ _ h aenv
      simp only [Circ.toGate?, iha h aenv, ihb h aenv]
  | forRange v lo hi b ih =>
      intro e₁ e₂ h aenv
      have hb : ∀ k, b.toGate? ((v, lo.eval e₂ aenv + k) :: e₁) aenv
                   = b.toGate? ((v, lo.eval e₂ aenv + k) :: e₂) aenv :=
        fun k => ih (FormalRV.Descent.CallInv.EnvEq.cons h v _) aenv
      simp only [Circ.toGate?, eval_congr h aenv hi, eval_congr h aenv lo, hb]
  | forRangeH v lo hi b ih =>
      intro e₁ e₂ h aenv
      have hb : ∀ k, b.toGate? ((v, lo.eval e₂ aenv + k) :: e₁) aenv
                   = b.toGate? ((v, lo.eval e₂ aenv + k) :: e₂) aenv :=
        fun k => ih (FormalRV.Descent.CallInv.EnvEq.cons h v _) aenv
      simp only [Circ.toGate?, eval_congr h aenv hi, eval_congr h aenv lo, hb]
  | forRangeDown v hi b ih =>
      intro e₁ e₂ h aenv
      have hb : ∀ k, b.toGate? ((v, k) :: e₁) aenv = b.toGate? ((v, k) :: e₂) aenv :=
        fun k => ih (FormalRV.Descent.CallInv.EnvEq.cons h v k) aenv
      simp only [Circ.toGate?, eval_congr h aenv hi, hb]

/-! ## §1b. ⚠ THE REWIRED `.ctrl` ARM — ITS ONE-LAYER UNFOLDING

⚠ **2026-08-13 `Circ.toBaseCom`'s general `.ctrl` arm NO LONGER ROUTES THROUGH `Circ.toGate?`.**
It now lowers the BODY recursively and compiles the control with `Com.control?`
(`GateLangLower.lean:136-139`, `Core/ControlCompile.lean:274`).  The old route was `toGate?` +
`Gate.ctrlBy`, and `toGate?` is `none` on `.Rz`, so EVERY controlled phase lowered to `none` and any
weld over a `CZ` was a theorem about the identity.  ⇒ The rewiring is a vacuity repair and must not
be undone.

⇒ Consequence for THIS file: every `.ctrl` arm below is closed by the BODY'S OWN INDUCTION
HYPOTHESIS, not by a `toGate?` bridge.  That is strictly stronger — the IH is available at all
eighteen constructors, whereas `toGate?` was `none` at `H`/`Rz`/`measure`/`cif`/`call`/`prim`/`inv`,
so the old arms were discharging seven of their cases by `none = none`.

The one obstacle is that `toBaseCom` matches `.ctrl q (.Rz t k)` SPECIALLY, BEFORE the general arm
(the controlled-phase ABC decomposition, `GateLangLower.lean:105-114`), so the general equation
carries the side condition "the body is not an `.Rz`".  `toBaseCom_ctrl_general` states that once;
each `.ctrl` arm below discharges it by `noConfusion` at its own constructor, and the `.Rz` body
keeps its own separate arm.  ⚠ The `.ctrl` cases are NOT folded into a catch-all `simp` set: that is
precisely what let the old arms go stale without anyone noticing. -/

/-- **THE GENERAL `.ctrl` ARM, PEELED ONE LAYER** — for any body that is not an `.Rz`.

⚠ Needed rather than `simp only [Circ.toBaseCom]` because `simp` unfolds the BODY's lowering too,
after which the body's induction hypothesis no longer matches anything in the goal. -/
private theorem toBaseCom_ctrl_general {dim : Nat} (aenv : ArrEnv) (q : GExpr) (b : Circ)
    (env : VarEnv) (off : Nat) (hb : ∀ t k, b ≠ Circ.Rz t k) :
    (Circ.ctrl q b).toBaseCom aenv dim env off
      = match b.toBaseCom aenv dim env off with
        | some bc => FormalRV.Framework.Com.control? (off + q.eval env aenv) bc
        | none    => none := by
  cases b <;> first | rfl | exact absurd rfl (hb _ _)

/-- `Circ.substE` is head-constructor preserving, so a `.ctrl` may be peeled ONE LAYER — which is
what lets the body's IH, stated at `Circ.substE σ b`, match before `simp` reduces it further. -/
private theorem substE_ctrl (σ : List (String × GExpr)) (q : GExpr) (b : Circ) :
    Circ.substE σ (Circ.ctrl q b) = Circ.ctrl (q.subst σ) (Circ.substE σ b) := rfl

/-! ## §2. ★★★★★ `toBaseCom` RESPECTS `EnvEq` -/

/-- **★★★★★ THE DENSITY LOWERING RESPECTS ENVIRONMENT EQUALITY.**

⇒ This is what lets a substitution proof reconcile the two environments a `forRange` arm produces —
`sigmaEval (σ.filter …) ((v,k) :: env) ++ ((v,k) :: env)` versus `(v,k) :: (sigmaEval σ env ++ env)` —
which are lookup-equal and nothing more.  `CircSubst.wires_congr` plays exactly this role for the
`wires` rail; the density rail had no counterpart. -/
theorem toBaseCom_congr {dim : Nat} (aenv : ArrEnv) :
    ∀ (c : Circ) {e₁ e₂ : VarEnv}, EnvEq e₁ e₂ → ∀ (off : Nat),
      c.toBaseCom aenv dim e₁ off = c.toBaseCom aenv dim e₂ off := by
  intro c
  induction c with
  | skip => intro _ _ _ _; rfl
  | X q => intro _ _ h off; simp only [Circ.toBaseCom, eval_congr h aenv q]
  | CX a b => intro _ _ h off; simp only [Circ.toBaseCom, eval_congr h aenv a, eval_congr h aenv b]
  | CCX a b c =>
      intro _ _ h off
      simp only [Circ.toBaseCom, eval_congr h aenv a, eval_congr h aenv b, eval_congr h aenv c]
  | H q => intro _ _ h off; simp only [Circ.toBaseCom, eval_congr h aenv q]
  | Rz q k => intro _ _ h off; simp only [Circ.toBaseCom, eval_congr h aenv q, eval_congr h aenv k]
  -- ★ since 09-29 the lowering reads the RECORD wire `c` too (record-indexed `measure`), so both
  --   index expressions transfer.
  | measure q c =>
      intro _ _ h off; simp only [Circ.toBaseCom, eval_congr h aenv q, eval_congr h aenv c]
  | call _ _ => intro _ _ _ _; rfl
  | prim _ _ => intro _ _ _ _; rfl
  | cif c b ih =>
      intro _ _ h off
      simp only [Circ.toBaseCom, eval_congr h aenv c, ih h off]
  | cifPar v n c q b ih =>
      intro e₁ e₂ h off
      have hb : ∀ k, b.toBaseCom aenv dim ((v, k) :: e₁) off = b.toBaseCom aenv dim ((v, k) :: e₂) off :=
        fun k => ih (FormalRV.Descent.CallInv.EnvEq.cons h v k) off
      have hc : ∀ k, c.eval ((v, k) :: e₁) aenv = c.eval ((v, k) :: e₂) aenv :=
        fun k => eval_congr (FormalRV.Descent.CallInv.EnvEq.cons h v k) aenv c
      have hq : ∀ k, q.eval ((v, k) :: e₁) aenv = q.eval ((v, k) :: e₂) aenv :=
        fun k => pred_congr (FormalRV.Descent.CallInv.EnvEq.cons h v k) aenv q
      simp only [Circ.toBaseCom, eval_congr h aenv n, hb, hc, hq]
  | ctrl q b ih =>
      intro e₁ e₂ h off
      -- ★ TAKEN BEFORE `cases b`, so it survives specialisation to each body constructor.  This
      -- is the whole content of the general arm: the control wire is `eval_congr`, the body is
      -- the IH.  (Pre-rewiring this arm went through `toGate?_congr`; see §1b.)
      have hb := ih h off
      cases b with
      | Rz t k =>
          simp only [Circ.toBaseCom, eval_congr h aenv q, eval_congr h aenv t, eval_congr h aenv k]
      | skip | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | call _ _ | prim _ _
      | ctrl _ _ | embed _ _ | ite _ _ _ | seq _ _
      | forRange _ _ _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ | cifPar _ _ _ _ _ =>
          rw [toBaseCom_ctrl_general aenv q _ e₁ off, toBaseCom_ctrl_general aenv q _ e₂ off,
            hb, eval_congr h aenv q]
          -- the two `≠ .Rz` side conditions `rw` left behind, at this alternative's constructor
          all_goals exact fun _ _ hc => Circ.noConfusion hc
  | embed o b ih =>
      intro _ _ h off
      simp only [Circ.toBaseCom, eval_congr h aenv o, ih h _]
  | ite p a b iha ihb =>
      intro _ _ h off
      simp only [Circ.toBaseCom, pred_congr h aenv p, iha h off, ihb h off]
  | seq a b iha ihb =>
      intro _ _ h off
      simp only [Circ.toBaseCom, iha h off, ihb h off]
  | forRange v lo hi b ih =>
      intro e₁ e₂ h off
      have hb : ∀ k, b.toBaseCom aenv dim ((v, lo.eval e₂ aenv + k) :: e₁) off
                   = b.toBaseCom aenv dim ((v, lo.eval e₂ aenv + k) :: e₂) off :=
        fun k => ih (FormalRV.Descent.CallInv.EnvEq.cons h v _) off
      simp only [Circ.toBaseCom, eval_congr h aenv hi, eval_congr h aenv lo, hb]
  | forRangeH v lo hi b ih =>
      intro e₁ e₂ h off
      have hb : ∀ k, b.toBaseCom aenv dim ((v, lo.eval e₂ aenv + k) :: e₁) off
                   = b.toBaseCom aenv dim ((v, lo.eval e₂ aenv + k) :: e₂) off :=
        fun k => ih (FormalRV.Descent.CallInv.EnvEq.cons h v _) off
      simp only [Circ.toBaseCom, eval_congr h aenv hi, eval_congr h aenv lo, hb]
  | forRangeDown v hi b ih =>
      intro e₁ e₂ h off
      have hb : ∀ k, b.toBaseCom aenv dim ((v, k) :: e₁) off
                   = b.toBaseCom aenv dim ((v, k) :: e₂) off :=
        fun k => ih (FormalRV.Descent.CallInv.EnvEq.cons h v k) off
      simp only [Circ.toBaseCom, eval_congr h aenv hi, hb]

/-! ## §3. ★★★★★ THE SUBSTITUTION LEMMAS — a `call` body may be inlined inside a density proof

`Circ.instantiate` evaluates a call's arguments to LITERALS (`GateLang.lean:1163-1176`), so the rule
needed is about `litSub`.  ⚠ That is also what makes it CAPTURE-SAFE with no freshness hypothesis: a
literal has no free variables, and `sigmaEvalA_litSub` holds at ANY `ArrEnv`.

⇒ Compare `CircSubst.wires_substE` (`:178`), which carries BOTH an `AvoidsB` and an `arrFree` side
condition because it allows an arbitrary `σ`.  Specialising to literals buys them away — which is
exactly why the frozen program's `instantiate` is the right driver. -/

/-- **★★★★ SUBSTITUTING LITERALS COMMUTES WITH THE REVERSIBLE LOWERING.**

⚠ This used to be a PREREQUISITE of the density lemma below, because `toBaseCom`'s quantum-`ctrl`
arm routed through `toGate?`.  Since the rewiring (§1b) it is not; it is kept because it is the
`litSub` substitution rule for the reversible rail in its own right, and `toGate?` is the rail every
numerically-checkable weld runs on (the density rail is noncomputable). -/
theorem toGate?_substE_litSub : ∀ (c : Circ) (β : List (String × Nat)) (env : VarEnv)
    (aenv : ArrEnv),
    (c.substE (litSub β)).toGate? env aenv = c.toGate? (β ++ env) aenv := by
  intro c
  induction c with
  | skip => intro _ _ _; rfl
  -- ⚠ These arms are `rfl` because BOTH SIDES ARE `none` (`GateLang.lean:994-995`) — `substE` is
  -- head-constructor-preserving, so the Option costs nothing at them.
  | H _ => intro _ _ _; rfl
  | Rz _ _ => intro _ _ _; rfl
  | measure _ _ => intro _ _ _; rfl
  | cif _ _ _ => intro _ _ _; rfl
  | cifPar _ _ _ _ _ _ => intro _ _ _; rfl
  | call _ _ => intro _ _ _; rfl
  | prim _ _ => intro _ _ _; rfl
  | X q => intro β env aenv; simp only [Circ.substE, Circ.toGate?, eval_subst_lit]
  | CX a b => intro β env aenv; simp only [Circ.substE, Circ.toGate?, eval_subst_lit]
  | CCX a b c => intro β env aenv; simp only [Circ.substE, Circ.toGate?, eval_subst_lit]
  | ctrl q b ih => intro β env aenv; simp only [Circ.substE, Circ.toGate?, ih, eval_subst_lit]
  | embed o b ih => intro β env aenv; simp only [Circ.substE, Circ.toGate?, ih, eval_subst_lit]
  | ite p a b iha ihb =>
      intro β env aenv
      simp only [Circ.substE, Circ.toGate?, eval_subst_pred_lit, iha, ihb]
  | seq a b iha ihb => intro β env aenv; simp only [Circ.substE, Circ.toGate?, iha, ihb]
  | forRange v lo hi b ih =>
      intro β env aenv
      have hb : ∀ k, (b.substE (litSub (β.filter (fun p => p.1 != v)))).toGate?
                       ((v, lo.eval (β ++ env) aenv + k) :: env) aenv
                   = b.toGate? ((v, lo.eval (β ++ env) aenv + k) :: (β ++ env)) aenv :=
        fun k => (ih (β.filter (fun p => p.1 != v)) _ aenv).trans
          (toGate?_congr b (envEq_bind_lit v _ env β) aenv)
      simp only [Circ.substE, Circ.toGate?, eval_subst_lit, litSub_filter, hb]
  | forRangeH v lo hi b ih =>
      intro β env aenv
      have hb : ∀ k, (b.substE (litSub (β.filter (fun p => p.1 != v)))).toGate?
                       ((v, lo.eval (β ++ env) aenv + k) :: env) aenv
                   = b.toGate? ((v, lo.eval (β ++ env) aenv + k) :: (β ++ env)) aenv :=
        fun k => (ih (β.filter (fun p => p.1 != v)) _ aenv).trans
          (toGate?_congr b (envEq_bind_lit v _ env β) aenv)
      simp only [Circ.substE, Circ.toGate?, eval_subst_lit, litSub_filter, hb]
  | forRangeDown v hi b ih =>
      intro β env aenv
      have hb : ∀ k, (b.substE (litSub (β.filter (fun p => p.1 != v)))).toGate? ((v, k) :: env) aenv
                   = b.toGate? ((v, k) :: (β ++ env)) aenv :=
        fun k => (ih (β.filter (fun p => p.1 != v)) _ aenv).trans
          (toGate?_congr b (envEq_bind_lit v k env β) aenv)
      simp only [Circ.substE, Circ.toGate?, eval_subst_lit, litSub_filter, hb]

/-! ## §3b. ★★★★★ THE GENERAL SUBSTITUTION RULE — ARBITRARY ARGUMENTS, NOT JUST LITERALS

§3 closes substitution for LITERAL arguments, which is what `Circ.instantiate` produces.  But
`Circ.expand` — the route every frozen G25 gadget is actually inlined by — substitutes the caller's
EXPRESSIONS.  `gLoop3Step` reaches `powerProduct` as `[mul n2 (v "w3"), v "addrBase", v "ppBase"]`
and `cxCascade` as `[w3, 3, valAt dlogBase (j*w3), 1, addrBase + w3]`; no literal-pinned lemma
matches any of them.

★ §3b is the same induction at an arbitrary `σ`, with the two side conditions `CircSubst.wires_substE`
already identified as exactly the right ones — and §4 of that file proves neither is decoration:

* `AvoidsB σ (Circ.loopBinders c)` — no substituted argument mentions a loop binder of the body, so
  substitution cannot capture.  `stable_of_avoids` is what cashes it out.
* array-freeness of the arguments — the `sigmaEval` / `aenv` mismatch.

⇒ Because `LEAF E₁ E₂ E₃ = (LEAF bare).substE σ` holds by `rfl` for every frozen leaf, this transports
EVERY leaf theorem proved at a gadget's own parameter names to EVERY call site, in one step.  It is
the general form of which §7's `ppBodyV_toGate_eq` is one rung. -/

section GeneralSubstE

open FormalRV.Descent.CallInv
open FormalRV.Shor.ProgramAdapters.CircSubst (eval_subst_sigma eval_subst_sigma_pred)

/-- **★★★★★ SUBSTITUTING ARBITRARY ARGUMENTS COMMUTES WITH `toGate?`.**

    (c.substE σ).toGate? env aenv = c.toGate? (sigmaEval σ env ++ env) aenv

★ The `wires`-rail analogue is `CircSubst.wires_substE`; this is the translation-rail one.

⚠ It was ALSO the rung the density rail needed, back when `toBaseCom`'s `.ctrl` arm routed through
`toGate?`.  Since the rewiring (§1b) `toBaseCom_substE` no longer calls it — it recurses on its own
induction hypothesis instead. -/
theorem toGate?_substE : ∀ (c : Circ) (σ : List (String × GExpr)) (env : VarEnv) (aenv : ArrEnv),
    AvoidsB σ (Circ.loopBinders c) → (∀ p ∈ σ, p.2.arrSyms = []) →
    (c.substE σ).toGate? env aenv = c.toGate? (sigmaEval σ env ++ env) aenv := by
  intro c
  induction c with
  | skip => intro _ _ _ _ _; rfl
  -- ⚠ `none = none`: `substE` is head-constructor preserving, so the Option costs nothing here.
  | H _ => intro _ _ _ _ _; rfl
  | Rz _ _ => intro _ _ _ _ _; rfl
  | measure _ _ => intro _ _ _ _ _; rfl
  | cif _ _ _ => intro _ _ _ _ _; rfl
  | cifPar _ _ _ _ _ _ => intro _ _ _ _ _; rfl
  | call _ _ => intro _ _ _ _ _; rfl
  | prim _ _ => intro _ _ _ _ _; rfl
  | X q =>
      intro σ env aenv _ ha
      simp only [Circ.substE, Circ.toGate?, eval_subst_sigma σ env aenv ha]
  | CX a b =>
      intro σ env aenv _ ha
      simp only [Circ.substE, Circ.toGate?, eval_subst_sigma σ env aenv ha]
  | CCX a b c =>
      intro σ env aenv _ ha
      simp only [Circ.substE, Circ.toGate?, eval_subst_sigma σ env aenv ha]
  | ctrl q b ih =>
      intro σ env aenv hA ha
      simp only [Circ.substE, Circ.toGate?, ih σ env aenv hA ha,
        eval_subst_sigma σ env aenv ha]
  | embed o b ih =>
      intro σ env aenv hA ha
      simp only [Circ.substE, Circ.toGate?, ih σ env aenv hA ha,
        eval_subst_sigma σ env aenv ha]
  | seq a b iha ihb =>
      intro σ env aenv hA ha
      have hAa : AvoidsB σ (Circ.loopBinders a) :=
        AvoidsB.mono hA (fun x hx => List.mem_append_left _ hx)
      have hAb : AvoidsB σ (Circ.loopBinders b) :=
        AvoidsB.mono hA (fun x hx => List.mem_append_right _ hx)
      simp only [Circ.substE, Circ.toGate?, iha σ env aenv hAa ha, ihb σ env aenv hAb ha]
  | ite p a b iha ihb =>
      intro σ env aenv hA ha
      have hAa : AvoidsB σ (Circ.loopBinders a) :=
        AvoidsB.mono hA (fun x hx => List.mem_append_left _ hx)
      have hAb : AvoidsB σ (Circ.loopBinders b) :=
        AvoidsB.mono hA (fun x hx => List.mem_append_right _ hx)
      simp only [Circ.substE, Circ.toGate?, eval_subst_sigma_pred σ env aenv ha,
        iha σ env aenv hAa ha, ihb σ env aenv hAb ha]
  | forRange v lo hi b ih =>
      intro σ env aenv hA ha
      have hv : ∀ p ∈ σ, v ∉ p.2.freeVars [] :=
        fun p hp hmem => hA p hp v hmem (List.mem_cons_self ..)
      have hAb : AvoidsB (σ.filter (fun p => p.1 != v)) (Circ.loopBinders b) :=
        AvoidsB.mono (AvoidsB.filter hA _) (fun x hx => List.mem_cons_of_mem v hx)
      have haf : ∀ p ∈ σ.filter (fun p => p.1 != v), p.2.arrSyms = [] :=
        fun p hp => ha p (List.mem_of_mem_filter hp)
      have hb : ∀ k, (b.substE (σ.filter (fun p => p.1 != v))).toGate?
                       ((v, lo.eval (sigmaEval σ env ++ env) aenv + k) :: env) aenv
                   = b.toGate? ((v, lo.eval (sigmaEval σ env ++ env) aenv + k)
                       :: (sigmaEval σ env ++ env)) aenv := by
        intro k
        rw [ih (σ.filter (fun p => p.1 != v)) _ aenv hAb haf,
          stable_of_avoids hv env _,
          toGate?_congr b (envEq_bind v (lo.eval (sigmaEval σ env ++ env) aenv + k) env σ) aenv]
      simp only [Circ.substE, Circ.toGate?, eval_subst_sigma σ env aenv ha, hb]
  | forRangeH v lo hi b ih =>
      intro σ env aenv hA ha
      have hv : ∀ p ∈ σ, v ∉ p.2.freeVars [] :=
        fun p hp hmem => hA p hp v hmem (List.mem_cons_self ..)
      have hAb : AvoidsB (σ.filter (fun p => p.1 != v)) (Circ.loopBinders b) :=
        AvoidsB.mono (AvoidsB.filter hA _) (fun x hx => List.mem_cons_of_mem v hx)
      have haf : ∀ p ∈ σ.filter (fun p => p.1 != v), p.2.arrSyms = [] :=
        fun p hp => ha p (List.mem_of_mem_filter hp)
      have hb : ∀ k, (b.substE (σ.filter (fun p => p.1 != v))).toGate?
                       ((v, lo.eval (sigmaEval σ env ++ env) aenv + k) :: env) aenv
                   = b.toGate? ((v, lo.eval (sigmaEval σ env ++ env) aenv + k)
                       :: (sigmaEval σ env ++ env)) aenv := by
        intro k
        rw [ih (σ.filter (fun p => p.1 != v)) _ aenv hAb haf,
          stable_of_avoids hv env _,
          toGate?_congr b (envEq_bind v (lo.eval (sigmaEval σ env ++ env) aenv + k) env σ) aenv]
      simp only [Circ.substE, Circ.toGate?, eval_subst_sigma σ env aenv ha, hb]
  | forRangeDown v hi b ih =>
      intro σ env aenv hA ha
      have hv : ∀ p ∈ σ, v ∉ p.2.freeVars [] :=
        fun p hp hmem => hA p hp v hmem (List.mem_cons_self ..)
      have hAb : AvoidsB (σ.filter (fun p => p.1 != v)) (Circ.loopBinders b) :=
        AvoidsB.mono (AvoidsB.filter hA _) (fun x hx => List.mem_cons_of_mem v hx)
      have haf : ∀ p ∈ σ.filter (fun p => p.1 != v), p.2.arrSyms = [] :=
        fun p hp => ha p (List.mem_of_mem_filter hp)
      have hb : ∀ k, (b.substE (σ.filter (fun p => p.1 != v))).toGate? ((v, k) :: env) aenv
                   = b.toGate? ((v, k) :: (sigmaEval σ env ++ env)) aenv := by
        intro k
        rw [ih (σ.filter (fun p => p.1 != v)) _ aenv hAb haf,
          stable_of_avoids hv env _,
          toGate?_congr b (envEq_bind v k env σ) aenv]
      simp only [Circ.substE, Circ.toGate?, eval_subst_sigma σ env aenv ha, hb]

/-- **★★★★★ SUBSTITUTING ARBITRARY ARGUMENTS COMMUTES WITH THE DENSITY LOWERING.**

    (c.substE σ).toBaseCom aenv dim env off = c.toBaseCom aenv dim (sigmaEval σ env ++ env) off

⇒ The twin of `toGate?_substE`, and the one MEASURED leaves need: a release loop or a measured adder
has no `toGate?`, so its channel cannot be reached through the reversible route.  With this, every
frozen leaf — straight-line or measured — transports from its own parameter names to any call site.

⚠ Unlike `toBaseCom_substE_litSub` this carries the two side conditions, because a general argument
CAN capture a loop binder and CAN read an array.  `CircSubst` §4 proves neither is decoration.

★ The `.ctrl` arm needs `cases b` because `toBaseCom` matches `.ctrl q (.Rz t k)` specially, ahead of
the general arm (§1b).  Taking the BODY'S OWN induction hypothesis BEFORE the `cases` lets one
equation serve all seventeen remaining bodies — including the three loop ones, which under the old
`toGate?` route needed hoisted bridges. -/
theorem toBaseCom_substE {dim : Nat} (aenv : ArrEnv) :
    ∀ (c : Circ) (σ : List (String × GExpr)) (env : VarEnv) (off : Nat),
      AvoidsB σ (Circ.loopBinders c) → (∀ p ∈ σ, p.2.arrSyms = []) →
      (c.substE σ).toBaseCom aenv dim env off
        = c.toBaseCom aenv dim (sigmaEval σ env ++ env) off := by
  intro c
  induction c with
  | skip => intro _ _ _ _ _; rfl
  | call _ _ => intro _ _ _ _ _; rfl
  | prim _ _ => intro _ _ _ _ _; rfl
  | X q =>
      intro σ env off _ ha
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_sigma σ env aenv ha]
  | CX a b =>
      intro σ env off _ ha
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_sigma σ env aenv ha]
  | CCX a b c =>
      intro σ env off _ ha
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_sigma σ env aenv ha]
  | H q =>
      intro σ env off _ ha
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_sigma σ env aenv ha]
  | Rz q k =>
      intro σ env off _ ha
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_sigma σ env aenv ha]
  | measure q c =>
      intro σ env off _ ha
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_sigma σ env aenv ha]
  | cif c b ih =>
      intro σ env off hA ha
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_sigma σ env aenv ha,
        ih σ env off hA ha]
  | cifPar v n c q b ih =>
      intro σ env off hA ha
      have hv : ∀ p ∈ σ, v ∉ p.2.freeVars [] :=
        fun p hp hmem => hA p hp v hmem (List.mem_cons_self ..)
      have hAb : AvoidsB (σ.filter (fun p => p.1 != v)) (Circ.loopBinders b) :=
        AvoidsB.mono (AvoidsB.filter hA _) (fun x hx => List.mem_cons_of_mem v hx)
      have haf : ∀ p ∈ σ.filter (fun p => p.1 != v), p.2.arrSyms = [] :=
        fun p hp => ha p (List.mem_of_mem_filter hp)
      have hb : ∀ k, (b.substE (σ.filter (fun p => p.1 != v))).toBaseCom aenv dim
                       ((v, k) :: env) off
                   = b.toBaseCom aenv dim ((v, k) :: (sigmaEval σ env ++ env)) off := by
        intro k
        rw [ih (σ.filter (fun p => p.1 != v)) _ off hAb haf, stable_of_avoids hv env _,
          toBaseCom_congr aenv b (envEq_bind v k env σ) off]
      have hc : ∀ k, (c.subst (σ.filter (fun p => p.1 != v))).eval ((v, k) :: env) aenv
                   = c.eval ((v, k) :: (sigmaEval σ env ++ env)) aenv := by
        intro k
        rw [eval_subst_sigma _ _ aenv haf c, stable_of_avoids hv env _,
          eval_congr (envEq_bind v k env σ) aenv c]
      have hq : ∀ k, (q.subst (σ.filter (fun p => p.1 != v))).eval ((v, k) :: env) aenv
                   = q.eval ((v, k) :: (sigmaEval σ env ++ env)) aenv := by
        intro k
        rw [eval_subst_sigma_pred _ _ aenv haf q, stable_of_avoids hv env _,
          pred_congr (envEq_bind v k env σ) aenv q]
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_sigma σ env aenv ha, Circ.parBody_substE,
        hb, hc, hq]
  | ctrl q b ih =>
      intro σ env off hA ha
      -- ★ THE BODY'S OWN IH, taken before `cases b` so it survives specialisation.  Pre-rewiring
      -- this arm used `toGate?_substE b σ env aenv hA ha`; the rewired arm lowers the body with
      -- `toBaseCom`, so the `toBaseCom` IH is what it needs — and unlike `toGate?` it is not
      -- `none` at `H`/`Rz`/`measure`/`cif`.  (`loopBinders (.ctrl q b)` is `loopBinders b`, so
      -- `hA` types at the body unchanged.)
      have hb := ih σ env off hA ha
      clear hA
      cases b with
      | Rz t k =>
          simp only [Circ.substE, Circ.toBaseCom, eval_subst_sigma σ env aenv ha]
      | skip | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | call _ _ | prim _ _
      | ctrl _ _ | embed _ _ | ite _ _ _ | seq _ _
      | forRange _ _ _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ | cifPar _ _ _ _ _ =>
          rw [substE_ctrl, toBaseCom_ctrl_general aenv (q.subst σ) _ env off,
            toBaseCom_ctrl_general aenv q _ (sigmaEval σ env ++ env) off, hb,
            eval_subst_sigma σ env aenv ha q]
          all_goals exact fun _ _ hc => Circ.noConfusion hc
  | embed o b ih =>
      intro σ env off hA ha
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_sigma σ env aenv ha,
        ih σ env _ hA ha]
  | ite p a b iha ihb =>
      intro σ env off hA ha
      have hAa : AvoidsB σ (Circ.loopBinders a) :=
        AvoidsB.mono hA (fun x hx => List.mem_append_left _ hx)
      have hAb : AvoidsB σ (Circ.loopBinders b) :=
        AvoidsB.mono hA (fun x hx => List.mem_append_right _ hx)
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_sigma_pred σ env aenv ha,
        iha σ env off hAa ha, ihb σ env off hAb ha]
  | seq a b iha ihb =>
      intro σ env off hA ha
      have hAa : AvoidsB σ (Circ.loopBinders a) :=
        AvoidsB.mono hA (fun x hx => List.mem_append_left _ hx)
      have hAb : AvoidsB σ (Circ.loopBinders b) :=
        AvoidsB.mono hA (fun x hx => List.mem_append_right _ hx)
      simp only [Circ.substE, Circ.toBaseCom, iha σ env off hAa ha, ihb σ env off hAb ha]
  | forRange v lo hi b ih =>
      intro σ env off hA ha
      have hv : ∀ p ∈ σ, v ∉ p.2.freeVars [] :=
        fun p hp hmem => hA p hp v hmem (List.mem_cons_self ..)
      have hAb : AvoidsB (σ.filter (fun p => p.1 != v)) (Circ.loopBinders b) :=
        AvoidsB.mono (AvoidsB.filter hA _) (fun x hx => List.mem_cons_of_mem v hx)
      have haf : ∀ p ∈ σ.filter (fun p => p.1 != v), p.2.arrSyms = [] :=
        fun p hp => ha p (List.mem_of_mem_filter hp)
      have hb : ∀ k, (b.substE (σ.filter (fun p => p.1 != v))).toBaseCom aenv dim
                       ((v, lo.eval (sigmaEval σ env ++ env) aenv + k) :: env) off
                   = b.toBaseCom aenv dim ((v, lo.eval (sigmaEval σ env ++ env) aenv + k)
                       :: (sigmaEval σ env ++ env)) off := by
        intro k
        rw [ih (σ.filter (fun p => p.1 != v)) _ off hAb haf,
          stable_of_avoids hv env _,
          toBaseCom_congr aenv b
            (envEq_bind v (lo.eval (sigmaEval σ env ++ env) aenv + k) env σ) off]
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_sigma σ env aenv ha, hb]
  | forRangeH v lo hi b ih =>
      intro σ env off hA ha
      have hv : ∀ p ∈ σ, v ∉ p.2.freeVars [] :=
        fun p hp hmem => hA p hp v hmem (List.mem_cons_self ..)
      have hAb : AvoidsB (σ.filter (fun p => p.1 != v)) (Circ.loopBinders b) :=
        AvoidsB.mono (AvoidsB.filter hA _) (fun x hx => List.mem_cons_of_mem v hx)
      have haf : ∀ p ∈ σ.filter (fun p => p.1 != v), p.2.arrSyms = [] :=
        fun p hp => ha p (List.mem_of_mem_filter hp)
      have hb : ∀ k, (b.substE (σ.filter (fun p => p.1 != v))).toBaseCom aenv dim
                       ((v, lo.eval (sigmaEval σ env ++ env) aenv + k) :: env) off
                   = b.toBaseCom aenv dim ((v, lo.eval (sigmaEval σ env ++ env) aenv + k)
                       :: (sigmaEval σ env ++ env)) off := by
        intro k
        rw [ih (σ.filter (fun p => p.1 != v)) _ off hAb haf,
          stable_of_avoids hv env _,
          toBaseCom_congr aenv b
            (envEq_bind v (lo.eval (sigmaEval σ env ++ env) aenv + k) env σ) off]
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_sigma σ env aenv ha, hb]
  | forRangeDown v hi b ih =>
      intro σ env off hA ha
      have hv : ∀ p ∈ σ, v ∉ p.2.freeVars [] :=
        fun p hp hmem => hA p hp v hmem (List.mem_cons_self ..)
      have hAb : AvoidsB (σ.filter (fun p => p.1 != v)) (Circ.loopBinders b) :=
        AvoidsB.mono (AvoidsB.filter hA _) (fun x hx => List.mem_cons_of_mem v hx)
      have haf : ∀ p ∈ σ.filter (fun p => p.1 != v), p.2.arrSyms = [] :=
        fun p hp => ha p (List.mem_of_mem_filter hp)
      have hb : ∀ k, (b.substE (σ.filter (fun p => p.1 != v))).toBaseCom aenv dim
                       ((v, k) :: env) off
                   = b.toBaseCom aenv dim ((v, k) :: (sigmaEval σ env ++ env)) off := by
        intro k
        rw [ih (σ.filter (fun p => p.1 != v)) _ off hAb haf,
          stable_of_avoids hv env _,
          toBaseCom_congr aenv b (envEq_bind v k env σ) off]
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_sigma σ env aenv ha, hb]

end GeneralSubstE

/-! ### ⚠ THE THREE HOISTED LOOP BRIDGES WERE DELETED (2026-08-13)

`hgForRange` / `hgForRangeH` / `hgForRangeDown` restated `toGate?_substE_litSub` at a loop body, and
existed only because `toBaseCom`'s general `.ctrl` arm used to lower its body through `Circ.toGate?`.
That arm now lowers the body with `toBaseCom` itself (§1b), so the loop sub-cases are discharged by
the SAME induction hypothesis as the other fifteen, and the bridges had no remaining call site —
Lean's own linter flagged them dead ("This simp argument is unused") before they were removed. -/

/-- **★★★★★ SUBSTITUTING LITERALS COMMUTES WITH THE DENSITY LOWERING — THE BLOCKER, CLOSED.**

    (c.substE (litSub β)).toBaseCom aenv dim env off = c.toBaseCom aenv dim (β ++ env) off

⇒ A `Circ.call` whose body has been instantiated may now be replaced by that body inside a DENSITY
proof.  That is what every composite frozen gadget — `accYSwapG`, `ctrlAddConst`, `cosetPrepFromZero`,
`ge2021Unlookup` five call factors, the modexp fold — has been waiting for, and it is why
`toBaseCom` returning `none` on `.call` (`GateLangLower.lean:148`) stops being fatal.

**No side conditions.**  Contrast `CircSubst.wires_substE` (`:178`), which carries both `AvoidsB` and
`arrFree` because it allows an arbitrary substitution: a LITERAL has no free variables and reads no
array, so neither is needed.  §4 checks the capture question numerically rather than assuming it.

⚠ The `.ctrl` arm is the whole difficulty: `toBaseCom` matches `.ctrl q (.Rz t k)` specially
(`GateLangLower.lean:105-114`), ahead of the general arm, so it needs `cases b`.  Since the 2026-08-13
rewiring the general arm lowers the body with `toBaseCom` (`:136-139`), so all seventeen non-`.Rz`
bodies — the three loops included — are closed by the body's own induction hypothesis. -/
theorem toBaseCom_substE_litSub {dim : Nat} (aenv : ArrEnv) :
    ∀ (c : Circ) (β : List (String × Nat)) (env : VarEnv) (off : Nat),
      (c.substE (litSub β)).toBaseCom aenv dim env off
        = c.toBaseCom aenv dim (β ++ env) off := by
  intro c
  induction c with
  | skip => intro _ _ _; rfl
  | call _ _ => intro _ _ _; rfl
  | prim _ _ => intro _ _ _; rfl
  | X q => intro β env off; simp only [Circ.substE, Circ.toBaseCom, eval_subst_lit]
  | CX a b => intro β env off; simp only [Circ.substE, Circ.toBaseCom, eval_subst_lit]
  | CCX a b c => intro β env off; simp only [Circ.substE, Circ.toBaseCom, eval_subst_lit]
  | H q => intro β env off; simp only [Circ.substE, Circ.toBaseCom, eval_subst_lit]
  | Rz q k => intro β env off; simp only [Circ.substE, Circ.toBaseCom, eval_subst_lit]
  | measure q c => intro β env off; simp only [Circ.substE, Circ.toBaseCom, eval_subst_lit]
  | cif c b ih => intro β env off; simp only [Circ.substE, Circ.toBaseCom, eval_subst_lit, ih]
  | cifPar v n c q b ih =>
      intro β env off
      have hb : ∀ k, (b.substE (litSub (β.filter (fun p => p.1 != v)))).toBaseCom aenv dim
                       ((v, k) :: env) off
                   = b.toBaseCom aenv dim ((v, k) :: (β ++ env)) off :=
        fun k => (ih (β.filter (fun p => p.1 != v)) _ off).trans
          (toBaseCom_congr aenv b (envEq_bind_lit v k env β) off)
      have hc : ∀ k, (c.subst (litSub (β.filter (fun p => p.1 != v)))).eval ((v, k) :: env) aenv
                   = c.eval ((v, k) :: (β ++ env)) aenv :=
        fun k => (eval_subst_lit _ _ aenv c).trans (eval_congr (envEq_bind_lit v k env β) aenv c)
      have hq : ∀ k, (q.subst (litSub (β.filter (fun p => p.1 != v)))).eval ((v, k) :: env) aenv
                   = q.eval ((v, k) :: (β ++ env)) aenv :=
        fun k => (eval_subst_pred_lit _ _ aenv q).trans (pred_congr (envEq_bind_lit v k env β) aenv q)
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_lit, litSub_filter, Circ.parBody_substE,
        hb, hc, hq]
  | ctrl q b ih =>
      intro β env off
      -- ★ As in §3b: the rewired arm lowers the body with `toBaseCom`, so the body's own IH is
      -- exactly the missing rung — including at the three LOOP bodies, which under the old
      -- `toGate?` route needed the hoisted bridges this edit deleted.
      have hb := ih β env off
      cases b with
      | Rz t k => simp only [Circ.substE, Circ.toBaseCom, eval_subst_lit]
      | skip | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | call _ _ | prim _ _
      | ctrl _ _ | embed _ _ | ite _ _ _ | seq _ _
      | forRange _ _ _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ | cifPar _ _ _ _ _ =>
          rw [substE_ctrl, toBaseCom_ctrl_general aenv (q.subst (litSub β)) _ env off,
            toBaseCom_ctrl_general aenv q _ (β ++ env) off, hb, eval_subst_lit β env aenv q]
          all_goals exact fun _ _ hc => Circ.noConfusion hc
  | embed o b ih => intro β env off; simp only [Circ.substE, Circ.toBaseCom, eval_subst_lit, ih]
  | ite p a b iha ihb =>
      intro β env off
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_pred_lit, iha, ihb]
  | seq a b iha ihb => intro β env off; simp only [Circ.substE, Circ.toBaseCom, iha, ihb]
  | forRange v lo hi b ih =>
      intro β env off
      have hb : ∀ k, (b.substE (litSub (β.filter (fun p => p.1 != v)))).toBaseCom aenv dim
                       ((v, lo.eval (β ++ env) aenv + k) :: env) off
                   = b.toBaseCom aenv dim ((v, lo.eval (β ++ env) aenv + k) :: (β ++ env)) off :=
        fun k => (ih (β.filter (fun p => p.1 != v)) _ off).trans
          (toBaseCom_congr aenv b (envEq_bind_lit v _ env β) off)
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_lit, litSub_filter, hb]
  | forRangeH v lo hi b ih =>
      intro β env off
      have hb : ∀ k, (b.substE (litSub (β.filter (fun p => p.1 != v)))).toBaseCom aenv dim
                       ((v, lo.eval (β ++ env) aenv + k) :: env) off
                   = b.toBaseCom aenv dim ((v, lo.eval (β ++ env) aenv + k) :: (β ++ env)) off :=
        fun k => (ih (β.filter (fun p => p.1 != v)) _ off).trans
          (toBaseCom_congr aenv b (envEq_bind_lit v _ env β) off)
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_lit, litSub_filter, hb]
  | forRangeDown v hi b ih =>
      intro β env off
      have hb : ∀ k, (b.substE (litSub (β.filter (fun p => p.1 != v)))).toBaseCom aenv dim
                       ((v, k) :: env) off
                   = b.toBaseCom aenv dim ((v, k) :: (β ++ env)) off :=
        fun k => (ih (β.filter (fun p => p.1 != v)) _ off).trans
          (toBaseCom_congr aenv b (envEq_bind_lit v k env β) off)
      simp only [Circ.substE, Circ.toBaseCom, eval_subst_lit, litSub_filter, hb]

/-! ## §4. ★★★★★ THE PAYOFF — the β-RULE ON THE DENSITY RAIL

A `Circ.call`, instantiated one step, lowers to its callee body with the parameters bound.  This is
the theorem the whole stack was for: `toBaseCom` returning `none` on `.call`
(`GateLangLower.lean:148`) no longer stops a density-rail proof, because the call can be stepped away
first.

⇒ Exact mirror of `Gidney2025/Program/Inline.beta_call_instantiate_denote`, which is the same three
rewrites on the `denote` rail. -/

/-- **★★★★★ THE β-RULE FOR `toBaseCom` — ONE CALL STEP IS THE CALLEE BODY WITH PARAMETERS BOUND.**

    (instantiate genv aenv 1 env (call n args)).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim (d.params.zip (args.map (·.eval env aenv)) ++ env) off

⇒ **This is the structural blocker, closed.**  Every composite frozen gadget — `accYSwapG`,
`ctrlAddConst`, `cosetPrepFromZero`, `ge2021Unlookup` five call factors, the modexp fold — now has a
density-rail route: step the call, then reason about the body.

No side conditions.  `Circ.instantiate` evaluates the arguments to LITERALS before substituting
(`GateLang.lean:1163-1176`), which is exactly what makes it capture-safe, and §5 checks that
numerically rather than assuming it.

⚠ RESTATED 2026-10-03: one hypothesis added, `hnr : ∀ d ∈ genv, isRev d.name = false` (no gadget
NAME carries the reversal marker), as a trailing auto-parameter discharged by `decide` on a concrete
library.  `Circ.instantiate` now looks up `dropRev n` and reverses the body when `isRev n`, so for a
gadget literally NAMED `!rev!g` the old statement is false; `CircSyntax.instantiate_call` carries the
matching `isRev n = false`, which is derived here from `hd` and `hnr`.  `!` is not a surface
identifier character, so every parsed library satisfies `hnr`.  Stated at the ENVIRONMENT, not at
`n`, so a caller quantifying over `n` (e.g. `CallFactorsLower.frozen_call_lowers`) still needs no
per-name argument. -/
theorem beta_call_instantiate_toBaseCom {dim : Nat} {genv : GadgetEnv} {n : String}
    {args : List GExpr} {d : GadgetDef} (hd : genv.find n = some d)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hnr : ∀ d ∈ genv, isRev d.name = false := by set_option maxRecDepth 100000 in decide) :
    (Circ.instantiate genv aenv 1 env (Circ.call n args MapExpr.idM)).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim
          ((d.params.zip (args.map (fun e => e.eval env aenv))) ++ env) off := by
  have hn : isRev n = false := by
    obtain ⟨hmem, hname⟩ := FormalRV.Descent.CallInv.find_spec hd
    rw [← hname]; exact hnr d hmem
  rw [FormalRV.Contract.CircIR.instantiate_call genv aenv 0 env n args d hd hn,
    FormalRV.Contract.CircIR.instantiate_zero, zip_map_litSub env aenv,
    toBaseCom_substE_litSub]

/-- ⚠★★★ **THE RULE FIRES ON A REAL FROZEN GADGET.**

`unaryQROMSegCoh` — the corrected QROM reader, a gadget with measurement, a `cif` and an `H` — resolves
in `gidneyGadgets`, so the β-rule above has an antecedent at the gadget that most needed it.
⇒ Not an implication with no witness. -/
theorem beta_rule_has_a_frozen_witness :
    (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "unaryQROMSegCoh").isSome = true := by
  decide

/-! ## §5. ⚠ NUMERICAL CONTROLS AND NON-DEGENERACY -/

/-- ⚠★★★ **NUMERICAL CONTROL: the blocking `.ctrl`-of-loop case HOLDS**, at concrete numerals. -/
theorem ctrl_loop_substE_probe :
    ((Circ.ctrl (.var "c")
        (Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.add (.var "b") (.var "i"))))).substE
        (litSub [("c", 3), ("n", 2), ("b", 10)])).toGate? [] []
      = (Circ.ctrl (.var "c")
          (Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.add (.var "b") (.var "i"))))).toGate?
          ([("c", 3), ("n", 2), ("b", 10)] ++ []) [] := by decide

/-- ⚠★★★★ **NUMERICAL CONTROL: SHADOWING IS HANDLED.**

`β` binds `"i"` to `77` and the loop REBINDS `"i"`.  Both sides give `CX 3 0 ; CX 3 1` — the `77`
never appears, because `Circ.substE` filters the bound variable at a loop
(`GateLang.lean:389-394`).  ⇒ The substitution lemma needs no capture-avoidance side condition, which
is the whole reason the literal specialisation is worth having. -/
theorem ctrl_loop_shadowing_probe :
    ((Circ.ctrl (.var "c")
        (Circ.forRange "i" (.lit 0) (.lit 2) (Circ.X (.var "i")))).substE
        (litSub [("c", 3), ("i", 77)])).toGate? [] []
      = (Circ.ctrl (.var "c")
          (Circ.forRange "i" (.lit 0) (.lit 2) (Circ.X (.var "i")))).toGate?
          ([("c", 3), ("i", 77)] ++ []) [] := by decide


/-- ⚠★★ **`EnvEq` is genuinely weaker than equality**, so §2 says something a `rfl` could not.

`[("x", 1), ("x", 9)]` and `[("x", 1)]` are different lists that agree on every lookup — first-match
wins — so a congruence over `EnvEq` covers re-presentations no syntactic rewrite reaches. -/
theorem envEq_is_weaker_than_eq :
    EnvEq [("x", 1), ("x", 9)] [("x", 1)] ∧ ([("x", 1), ("x", 9)] : VarEnv) ≠ [("x", 1)] := by
  refine ⟨fun s => ?_, by decide⟩
  show ((((([("x", 1), ("x", 9)] : VarEnv)).find? (fun p => p.1 == s)).map (·.2)).getD 0)
     = ((((([("x", 1)] : VarEnv)).find? (fun p => p.1 == s)).map (·.2)).getD 0)
  by_cases h : ("x" : String) == s <;> simp [List.find?, h]

/-- ⚠★★ **…and the congruence FIRES on that pair**: a real gadget lowers identically under both. -/
theorem toBaseCom_congr_fires (dim : Nat) (aenv : ArrEnv) :
    (Circ.X (.var "x")).toBaseCom aenv dim [("x", 1), ("x", 9)] 0
      = (Circ.X (.var "x")).toBaseCom aenv dim [("x", 1)] 0 :=
  toBaseCom_congr aenv _ (envEq_is_weaker_than_eq).1 0

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComCongr.toGate?_congr
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComCongr.toBaseCom_congr
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComCongr.toGate?_substE_litSub
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComCongr.toBaseCom_substE_litSub
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComCongr.beta_call_instantiate_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComCongr.beta_rule_has_a_frozen_witness
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComCongr.ctrl_loop_substE_probe
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComCongr.ctrl_loop_shadowing_probe
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComCongr.envEq_is_weaker_than_eq
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComCongr.toBaseCom_congr_fires

end FormalRV.Shor.ProgramAdapters.CircBaseComCongr
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComCongr.toGate?_substE
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComCongr.toBaseCom_substE
