/-
  FormalRV.QParam.Ex5_CallCapture — **EXERCISE 5: CALLS, SUBSTITUTION AND CAPTURE.**

  Everything here is LAYER 1. Every statement is an equation (or disequation) between `Circ`s.
  No state, no ket, no matrix, no `applyNat`, no `uc_eval`. The elaboration semantics is the one
  from `FormalRV.QParam.Elab` (`elabAt = Circ.instantiate`); this module does not define a second.

  ## What the exercise asked, and what was found

  (a) THE CALL RULE — §2. Proved, and pushed one step further than "the rule": `call_rule_nested`
      shows each call LEVEL costs one FUEL level, and `call_rule_expand1` identifies the rule's
      right-hand side with the shipped one-level inliner `Circ.expand1` — but only after the
      arguments have been literalised. That "but only after" is (b).

  (b) CAPTURE — §3-§5. **CONFIRMED, and localised.** `Circ.instantiate` (hence `elabAt`) is
      capture-SAFE, because it literalises the arguments in the CALLER's environment before
      substituting. `Circ.expand1` / `Circ.expand` substitute the RAW argument expressions and are
      capture-UNSAFE. §3 exhibits the minimal witness — a one-parameter gadget whose body loops
      over `i`, called with the argument `i` — and proves the two disagree (`cap_diverges`), at
      ABSTRACT fuel. The side condition that repairs the raw rule is `Avoids σ (binders body)`:
      no argument may mention a loop binder of the callee. §4 proves the general substitution
      theorem under it, §5 concludes `call_rule_raw`.

      ⚠ A SECOND, INDEPENDENT SIDE CONDITION IS REQUIRED and was not anticipated by the exercise:
      `callsResolve` — every `call` inside the callee body must name a gadget that EXISTS. If it
      does not, `elabAt` returns the un-inlined `call` WITH ITS ARGUMENTS UNTOUCHED
      (`Elab.elab_call_unknown`), so the raw and literalised substitutions remain distinguishable
      forever and no amount of capture-freedom equates them. `unknown_call_defeats_capture_freedom`
      proves the raw rule FALSE at a capture-free substitution, on that ground alone.

  (c) ARITY — §6. **CONFIRMED, and worse than "reads 0".** `List.zip` truncates, so a wrong-arity
      call silently leaves the surplus formals UNSUBSTITUTED; elaboration then resolves them in the
      CALLER's environment, because `GExpr.eval` of an unbound `var` is `((…).map …).getD 0`.
      So the missing argument is not defaulted to `0` — it is DYNAMICALLY SCOPED:
      `arity_short_reads_zero` (caller has no `b` ⇒ wire 0) and `arity_short_reads_caller`
      (caller has `b = 99` ⇒ wire 99) are the same call in two environments.
      `arity_short_captured_by_caller_loop` is the sharp form: put that call inside the caller's
      own `for b in 0..3`, and the gadget targets a DIFFERENT WIRE ON EVERY TRIP.

  ## Provenance — what already existed, and why this is not a re-derivation

  `FormalRV/Descent/CallInv.lean` (§2b-§2h) already has `loopBinders`, `AvoidsB`, and a β-rule
  under capture-freedom. It is NOT imported here (this directory may not depend on the Descent
  column), and more importantly it proves a DIFFERENT theorem: its obligation is
  `Circ.applyNat env (c.substE σ) = Circ.applyNat (sigmaEval σ env ++ env) c` — a LAYER-2
  statement about a state action. In that semantics `H`, `Rz`, `measure`, `cif`, `prim`, `call`
  and `inv` all denote the IDENTITY, and its rules for those seven constructors are literally
  `rfl` (CallInv.lean:744-750). So the existing capture result carries no information about
  capture under a `cif`, inside a `prim`'s indices, or — the case that matters — inside a nested
  `call`'s ARGUMENTS. The Layer-1 statement below has content at all eighteen constructors, and
  every Layer-2 corollary follows from it by congruence, in any of the sixteen interpretations.
  Its capture witness (`substE_capture`) is also discharged by `decide`, which this lane forbids;
  `cap_diverges` is proved by `injection` at abstract fuel instead.
-/
import FormalRV.QParam.Elab

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.Ex5

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam

/-! ## §1. Literalised substitutions — the one thing `instantiate` does that `expand` does not -/

/-- Evaluate every VALUE of a substitution at `env` and replace it by that literal. This single
    operation is the entire difference between `Circ.instantiate` (capture-safe) and
    `Circ.expand1` (capture-unsafe). -/
def litσ (aenv : ArrEnv) (env : VarEnv) (σ : List (String × GExpr)) : List (String × GExpr) :=
  σ.map (fun p => (p.1, GExpr.lit (p.2.eval env aenv)))

/-- The same, on a call's argument list — exactly the list `Circ.instantiate` builds. -/
def litArgs (aenv : ArrEnv) (env : VarEnv) (args : List GExpr) : List GExpr :=
  args.map (fun e => GExpr.lit (e.eval env aenv))

theorem litσ_zip (aenv : ArrEnv) (env : VarEnv) :
    ∀ (params : List String) (args : List GExpr),
      litσ aenv env (params.zip args) = params.zip (litArgs aenv env args) := by
  intro params
  induction params with
  | nil => intro args; rfl
  | cons p ps ih =>
      intro args
      cases args with
      | nil => rfl
      | cons a as =>
          have h := ih as
          simp only [litσ, litArgs] at h ⊢
          simp only [List.zip_cons_cons, List.map_cons, h]

/-! ## §2. (a) THE CALL RULE -/

variable (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)

/-- **THE CALL RULE.** Elaborating `call n args` is elaborating the callee's body with the formals
    substituted by the LITERALISED actuals, at one less fuel, in the SAME environment.

    This is `Elab.elab_call` restated with `litArgs` named; the point of naming it is that the
    right-hand side is *not* `expand1`'s substitution (§3). -/
theorem call_rule {n : String} {d : GadgetDef} (h : genv.find n = some d) (args : List GExpr) :
    elabAt genv aenv (f + 1) env (.call n args MapExpr.idM)
      = elabAt genv aenv f env (d.body.substE (d.params.zip (litArgs aenv env args))) :=
  elab_call_idM genv aenv f env h args (m := MapExpr.idM) rfl

/-- `Circ.expand1` on a resolvable call is exactly the RAW substitution. -/
theorem expand1_call {n : String} {d : GadgetDef} (h : genv.find n = some d) (args : List GExpr) :
    Circ.expand1 genv (.call n args MapExpr.idM) = d.body.substE (d.params.zip args) := by
  show (match genv.find n with
        | some d => d.body.substE (d.params.zip args)
        | none => Circ.call n args MapExpr.idM) = _
  rw [h]

/-- **THE CALL RULE, IN TERMS OF THE SHIPPED INLINER.** The rule's right-hand side is `expand1`
    applied to the call whose ARGUMENTS HAVE ALREADY BEEN LITERALISED. Compare with §5's
    `call_rule_raw`, which drops the literalisation and needs a side condition to stay true. -/
theorem call_rule_expand1 {n : String} {d : GadgetDef} (h : genv.find n = some d)
    (args : List GExpr) :
    elabAt genv aenv (f + 1) env (.call n args MapExpr.idM)
      = elabAt genv aenv f env (Circ.expand1 genv (.call n (litArgs aenv env args) MapExpr.idM)) := by
  rw [call_rule genv aenv f env h args, expand1_call genv h (litArgs aenv env args)]

/-- **THE CALL IS BY VALUE — and this IS capture-safety, in general.** Two calls with the same
    argument VALUES in the caller elaborate to the same circuit, whatever the argument SYNTAX. No
    argument expression ever crosses the callee boundary, so no name in it can be captured by
    anything the callee binds. That is the whole reason §4's `binders` need not descend into a
    nested `call`, and the reason `Circ.expand1` — which does NOT do this — is capture-unsafe. -/
theorem call_rule_by_value {n : String} {d : GadgetDef} (h : genv.find n = some d)
    (args args' : List GExpr) (hv : litArgs aenv env args = litArgs aenv env args') :
    elabAt genv aenv (f + 1) env (.call n args MapExpr.idM)
      = elabAt genv aenv (f + 1) env (.call n args' MapExpr.idM) := by
  rw [call_rule genv aenv f env h args, call_rule genv aenv f env h args', hv]

/-- **ONE CALL LEVEL COSTS ONE FUEL LEVEL.** Stated at an ABSTRACT caller, an ABSTRACT callee and
    ABSTRACT argument lists: if `n`'s body is itself a call to `m`, then two fuel levels are
    consumed before any gate is reached, and `m`'s arguments are the caller's arguments substituted
    and then literalised again. This is why `Elab.depth` — which scores `call` as `1` — cannot
    bound the fuel a program with calls needs: the missing depth lives in `genv`. -/
theorem call_rule_nested {n m : String} {d e : GadgetDef}
    (hd : genv.find n = some d) (he : genv.find m = some e)
    (args brgs : List GExpr) (hbody : d.body = .call m brgs MapExpr.idM) :
    elabAt genv aenv (f + 2) env (.call n args MapExpr.idM)
      = elabAt genv aenv f env
          (e.body.substE (e.params.zip (litArgs aenv env
            (brgs.map (fun x => x.subst (d.params.zip (litArgs aenv env args))))))) := by
  rw [call_rule genv aenv (f + 1) env hd args, hbody]
  show elabAt genv aenv (f + 1) env
        (Circ.call m (brgs.map (fun x => x.subst (d.params.zip (litArgs aenv env args)))) MapExpr.idM) = _
  rw [call_rule genv aenv f env he]

/-! ## §3. (b) CAPTURE — THE MINIMAL WITNESS

`instantiate` literalises; `expand1` does not. The difference is invisible until an argument
mentions a name the callee BINDS. Here is the smallest gadget that can tell them apart. -/

/-- A one-parameter gadget whose body loops over `i` and uses its parameter inside the loop. -/
def capDef : GadgetDef :=
  { name := "g", params := ["q"], body := .forRange "i" (.lit 0) (.lit 2) (.X (.var "q")) }

def capGenv : GadgetEnv := [capDef]

theorem capGenv_find : capGenv.find "g" = some capDef := rfl

/-- **ELABORATION IS CAPTURE-SAFE — PARAMETRICALLY.** At an ARBITRARY argument expression `a` and
    an ARBITRARY caller environment: every trip of the callee's loop acts on the wire `a` denotes
    IN THE CALLER, whatever the loop binder is doing. -/
theorem cap_elab (aenv : ArrEnv) (f : Nat) (env : VarEnv) (a : GExpr) :
    elabAt capGenv aenv (f + 3) env (.call "g" [a] MapExpr.idM)
      = unrollAsc (fun _ => Circ.X (.lit (a.eval env aenv))) 2 := by
  rw [call_rule capGenv aenv (f + 2) env capGenv_find [a]]
  show elabAt capGenv aenv (f + 2) env
        (.forRange "i" (.lit 0) (.lit 2) (Circ.X (.lit (a.eval env aenv)))) = _
  rw [elab_forRange capGenv aenv (f + 1) env "i" (.lit 0) (.lit 2)]
  have hcell : (fun k : Nat =>
        elabAt capGenv aenv (f + 1) (("i", (GExpr.lit 0).eval env aenv + k) :: env)
          (Circ.X (.lit (a.eval env aenv))))
      = (fun _ : Nat => Circ.X (.lit (a.eval env aenv))) := by
    funext k
    simp only [elab_X, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  rw [hcell]
  rfl

/-- **RAW SUBSTITUTION CAPTURES — PARAMETRICALLY.** The same call, inlined by the shipped
    `expand1` and only then elaborated: the wire is now `a` evaluated WITH THE CALLEE'S LOOP BINDER
    IN SCOPE. If `a` mentions `i`, the caller's `i` has been silently replaced by the callee's. -/
theorem cap_expand1 (aenv : ArrEnv) (f : Nat) (env : VarEnv) (a : GExpr) :
    elabAt capGenv aenv (f + 2) env (Circ.expand1 capGenv (.call "g" [a] MapExpr.idM))
      = unrollAsc (fun k => Circ.X (.lit (a.eval (("i", k) :: env) aenv))) 2 := by
  rw [expand1_call capGenv capGenv_find [a]]
  show elabAt capGenv aenv (f + 2) env (.forRange "i" (.lit 0) (.lit 2) (Circ.X a)) = _
  rw [elab_forRange capGenv aenv (f + 1) env "i" (.lit 0) (.lit 2)]
  have hcell : (fun k : Nat =>
        elabAt capGenv aenv (f + 1) (("i", (GExpr.lit 0).eval env aenv + k) :: env) (Circ.X a))
      = (fun k : Nat => Circ.X (.lit (a.eval (("i", k) :: env) aenv))) := by
    funext k
    simp only [elab_X, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.zero_add]
  rw [hcell]
  rfl

/-- **THE SOUND DIRECTION, PARAMETRIC.** The two agree exactly when the argument is STABLE under
    the callee's binder — which is the side condition §4 generalises. Nothing is instantiated. -/
theorem cap_agree_of_stable (aenv : ArrEnv) (f : Nat) (env : VarEnv) (a : GExpr)
    (hstab : ∀ k : Nat, a.eval (("i", k) :: env) aenv = a.eval env aenv) :
    elabAt capGenv aenv (f + 2) env (Circ.expand1 capGenv (.call "g" [a] MapExpr.idM))
      = elabAt capGenv aenv (f + 3) env (.call "g" [a] MapExpr.idM) := by
  rw [cap_expand1 aenv f env a, cap_elab aenv f env a]
  have : (fun k : Nat => Circ.X (.lit (a.eval (("i", k) :: env) aenv)))
       = (fun _ : Nat => Circ.X (.lit (a.eval env aenv))) := by
    funext k; rw [hstab k]
  rw [this]

/-- A two-trip ascending unrolling, spelled out. One constructor step, so `rfl`. -/
theorem unrollAsc_two (g : Nat → Circ) : unrollAsc g 2 = ((Circ.skip ⨾ g 0) ⨾ g 1) := rfl

/-- **THE CAPTURE, PROVED.** ⚠ NEGATIVE CONTROL. At the one argument that violates stability —
    the callee's own binder name — inlining with `Circ.expand1` and elaborating gives a DIFFERENT
    CIRCUIT from elaborating directly: `X 0 ⨾ X 1` (the callee's loop index, captured) against
    `X 5 ⨾ X 5` (the caller's `i`, which is what the source says).

    THE TWO FUELS ARE INDEPENDENT AND BOTH ABSTRACT, so the disagreement is not a fuel artifact:
    the two routes differ at EVERY pair of sufficient fuels. The only closed data are the two-gate
    gadget and the one-entry caller environment, which is what a refutation is allowed to be. -/
theorem cap_diverges (f f' : Nat) :
    elabAt capGenv [] (f + 2) [("i", 5)] (Circ.expand1 capGenv (.call "g" [.var "i"] MapExpr.idM))
      ≠ elabAt capGenv [] (f' + 3) [("i", 5)] (.call "g" [.var "i"] MapExpr.idM) := by
  rw [cap_expand1 [] f [("i", 5)] (.var "i"), cap_elab [] f' [("i", 5)] (.var "i"),
    unrollAsc_two, unrollAsc_two]
  intro h
  injection h with _ h2
  injection h2 with h3
  injection h3 with h4
  exact absurd (show (1 : Nat) = 5 from h4) (by omega)

/-! ## §4. (b) THE SIDE CONDITION, AND THE GENERAL SUBSTITUTION THEOREM -/

/-- Every loop binder a circuit introduces. Deliberately does NOT descend into a `call`: a callee's
    binders are a different scope, and elaboration evaluates a nested call's ARGUMENTS before
    entering it, so they cannot capture. (This is the same predicate as
    `FormalRV.Descent.CallInv.loopBinders`, restated because this directory may not import the
    Descent column; see the header for why the theorem proved about it there is a different one.) -/
def binders : Circ → List String
  | .cif _ b | .ctrl _ b | .embed _ b => binders b
  | .ite _ a b | .seq a b => binders a ++ binders b
  | .forRange v _ _ b | .forRangeH v _ _ b => v :: binders b
  | .forRangeDown v _ b => v :: binders b
  | _ => []

/-- **THE CAPTURE SIDE CONDITION**: no substituted argument mentions any of `vs`. -/
def Avoids (σ : List (String × GExpr)) (vs : List String) : Prop :=
  ∀ p ∈ σ, ∀ s ∈ p.2.freeVars [], s ∉ vs

theorem Avoids.mono {σ : List (String × GExpr)} {vs ws : List String}
    (h : Avoids σ vs) (hsub : ∀ x ∈ ws, x ∈ vs) : Avoids σ ws :=
  fun p hp s hs hmem => h p hp s hs (hsub s hmem)

theorem Avoids.filter {σ : List (String × GExpr)} {vs : List String}
    (h : Avoids σ vs) (P : String × GExpr → Bool) : Avoids (σ.filter P) vs :=
  fun p hp => h p (List.mem_filter.mp hp).1

/-- **THE SECOND SIDE CONDITION — the one the exercise did not anticipate.** Every `call` in `c`
    names a gadget that EXISTS. Without it the theorem below is FALSE (see
    `unknown_call_defeats_capture_freedom`), because `elabAt` returns an unknown call with its
    arguments UNELABORATED, preserving the raw/literal distinction for ever.

    This is precisely the `none` arm of the shipped `Circ.callsWellFormed`, which no rule consumes;
    `callsResolve_of_callsWellFormed` connects the two. -/
def callsResolve (genv : GadgetEnv) : Circ → Bool
  | .call n _ _ => (genv.find n).isSome
  | .cif _ b | .ctrl _ b | .embed _ b => callsResolve genv b
  | .ite _ a b | .seq a b => callsResolve genv a && callsResolve genv b
  | .forRange _ _ _ b | .forRangeH _ _ _ b => callsResolve genv b
  | .forRangeDown _ _ b => callsResolve genv b
  | _ => true

theorem succ_of_depth_le' {c : Circ} {n : Nat} (h : depth c ≤ n) : ∃ m, n = m + 1 :=
  ⟨n - 1, by have := depth_pos c; omega⟩

/-! ### §4a. `litσ` is a key-preserving map -/

theorem find?_litσ (aenv : ArrEnv) (env : VarEnv) (s : String) :
    ∀ (σ : List (String × GExpr)),
      (litσ aenv env σ).find? (fun p => p.1 == s)
        = (σ.find? (fun p => p.1 == s)).map (fun p => (p.1, GExpr.lit (p.2.eval env aenv))) := by
  intro σ
  induction σ with
  | nil => rfl
  | cons p t ih =>
      simp only [litσ, List.map_cons, List.find?_cons]
      cases hp : (p.1 == s) with
      | true => simp
      | false => simpa only [Bool.false_eq_true, if_false] using ih

theorem litσ_filter (aenv : ArrEnv) (env : VarEnv) (v : String) :
    ∀ (σ : List (String × GExpr)),
      (litσ aenv env σ).filter (fun p => p.1 != v) = litσ aenv env (σ.filter (fun p => p.1 != v)) := by
  intro σ
  induction σ with
  | nil => rfl
  | cons p t ih =>
      simp only [litσ, List.map_cons, List.filter_cons]
      cases hp : (p.1 != v) with
      | true => simp only [if_true]; simp only [litσ, List.map_cons] at ih ⊢; rw [ih]
      | false => simp only [Bool.false_eq_true, if_false]; simp only [litσ] at ih ⊢; rw [ih]

/-! ### §4b. The two evaluation lemmas -/

/-- **LITERALISING A SUBSTITUTION DOES NOT CHANGE WHAT IT EVALUATES TO — at the SAME environment.**
    Unconditional: the capture condition is needed only when the environment CHANGES, which is what
    a loop binder does. -/
theorem eval_subst_litσ (aenv : ArrEnv) (env : VarEnv) (σ : List (String × GExpr)) :
    ∀ (e : GExpr), (e.subst σ).eval env aenv = (e.subst (litσ aenv env σ)).eval env aenv := by
  intro e
  induction e with
  | var s =>
      show (match σ.find? (fun p : String × GExpr => p.1 == s) with
              | some p => p.2 | none => GExpr.var s).eval env aenv
         = (match (litσ aenv env σ).find? (fun p : String × GExpr => p.1 == s) with
              | some p => p.2 | none => GExpr.var s).eval env aenv
      rw [find?_litσ aenv env s σ]
      cases σ.find? (fun p : String × GExpr => p.1 == s) with
      | none => rfl
      | some p => rfl
  | lit n => rfl
  | add a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha, ihb]
  | sub a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha, ihb]
  | mul a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha, ihb]
  | div a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha, ihb]
  | pow a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha, ihb]
  | mod a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha, ihb]
  | idx n i ih => simp only [FormalRV.Symbolic.NExpr.subst, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ih]
  | tableMax n i ih => simp only [FormalRV.Symbolic.NExpr.subst, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ih]
  | ifLt x y u w ihx ihy ihu ihw =>
      simp only [FormalRV.Symbolic.NExpr.subst, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ihx, ihy, ihu, ihw]
  | recBand lo hi st ihlo ihhi ihst =>
      simp only [FormalRV.Symbolic.NExpr.subst, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ihlo, ihhi, ihst]

theorem eval_subst_litσ_pred (aenv : ArrEnv) (env : VarEnv) (σ : List (String × GExpr)) :
    ∀ (p : GPred), (p.subst σ).eval env aenv = (p.subst (litσ aenv env σ)).eval env aenv := by
  intro p
  cases p with
  | testBit c n =>
      simp only [GPred.subst, GPred.eval, eval_subst_litσ aenv env σ c, eval_subst_litσ aenv env σ n]
  | isZero e => simp only [GPred.subst, GPred.eval, eval_subst_litσ aenv env σ e]
  | nonzero e => simp only [GPred.subst, GPred.eval, eval_subst_litσ aenv env σ e]

/-- A variable that does not occur FREE cannot be read: binding it changes nothing. -/
theorem eval_cons_notFree (aenv : ArrEnv) (s : String) (k : Nat) (env : VarEnv) :
    ∀ (e : GExpr), s ∉ e.freeVars [] → e.eval ((s, k) :: env) aenv = e.eval env aenv := by
  have split : ∀ (u w : List String) (x : String), x ∉ u ++ w → x ∉ u ∧ x ∉ w := by
    intro u w x h
    exact ⟨fun hu => h (List.mem_append_left _ hu), fun hw => h (List.mem_append_right _ hw)⟩
  intro e
  induction e with
  | var t =>
      intro h
      have hne : ¬ (s = t) := by
        intro hc; subst hc; exact h (by simp [FormalRV.Symbolic.NExpr.freeVars])
      have hb : (s == t) = false := by
        simpa using hne
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hb]
  | lit n => intro _; rfl
  | add a b iha ihb =>
      intro h; obtain ⟨ha, hb⟩ := split _ _ s h; simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha ha, ihb hb]
  | sub a b iha ihb =>
      intro h; obtain ⟨ha, hb⟩ := split _ _ s h; simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha ha, ihb hb]
  | mul a b iha ihb =>
      intro h; obtain ⟨ha, hb⟩ := split _ _ s h; simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha ha, ihb hb]
  | div a b iha ihb =>
      intro h; obtain ⟨ha, hb⟩ := split _ _ s h; simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha ha, ihb hb]
  | pow a b iha ihb =>
      intro h; obtain ⟨ha, hb⟩ := split _ _ s h; simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha ha, ihb hb]
  | mod a b iha ihb =>
      intro h; obtain ⟨ha, hb⟩ := split _ _ s h; simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha ha, ihb hb]
  | idx n i ih => intro h; simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ih h]
  -- ★ three peels of the binary `split`: `ifLt`'s `freeVars` is a right-nested append.
  | tableMax n i ih => intro h; simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ih h]
  -- ★ three peels of the binary `split`: `ifLt`'s `freeVars` is a right-nested append.
  | ifLt x y u w ihx ihy ihu ihw =>
      intro h
      obtain ⟨hx, h1⟩ := split _ _ s h
      obtain ⟨hy, h2⟩ := split _ _ s h1
      obtain ⟨hu, hw⟩ := split _ _ s h2
      simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ihx hx, ihy hy, ihu hu, ihw hw]
  -- ★ TWO peels for a record band, off the LEFT (`++` is left-associative).
  | recBand lo hi st ihlo ihhi ihst =>
      intro h
      obtain ⟨h1, hst⟩ := split _ _ s h
      obtain ⟨hlo, hhi⟩ := split _ _ s h1
      simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ihlo hlo, ihhi hhi, ihst hst]

/-- **CAPTURE-FREEDOM IS EXACTLY WHAT MAKES THE LITERALISATION BINDER-INDEPENDENT.** -/
theorem litσ_cons_of_avoids (aenv : ArrEnv) (env : VarEnv) (v : String) (k : Nat)
    {σ : List (String × GExpr)} (h : ∀ p ∈ σ, v ∉ p.2.freeVars []) :
    litσ aenv ((v, k) :: env) σ = litσ aenv env σ := by
  simp only [litσ]
  refine List.map_congr_left ?_
  intro p hp
  rw [eval_cons_notFree aenv v k env p.2 (h p hp)]

/-- The argument-list form of `eval_subst_litσ`: `prim` and `call` both literalise a whole list. -/
theorem litArgs_map_subst (aenv : ArrEnv) (env : VarEnv) (σ : List (String × GExpr)) :
    ∀ (l : List GExpr),
      (l.map (fun e => e.subst σ)).map (fun e => GExpr.lit (e.eval env aenv))
        = (l.map (fun e => e.subst (litσ aenv env σ))).map
            (fun e => GExpr.lit (e.eval env aenv)) := by
  intro l
  induction l with
  | nil => rfl
  | cons x t ih => simp only [List.map_cons, eval_subst_litσ aenv env σ x, ih]

/-! ### §4c. THE GENERAL SUBSTITUTION THEOREM

Under capture-freedom and call resolution, elaboration cannot tell a RAW substitution from its
LITERALISATION. That is the whole content of "`expand`-style inlining is sound". -/

theorem elab_substE_lit (genv : GadgetEnv) (aenv : ArrEnv) :
    ∀ (c : Circ) (σ : List (String × GExpr)),
      Avoids σ (binders c) → callsResolve genv c = true →
      ∀ (f : Nat), depth c ≤ f → ∀ (env : VarEnv),
        elabAt genv aenv f env (c.substE σ)
          = elabAt genv aenv f env (c.substE (litσ aenv env σ)) := by
  intro c
  induction c with
  | skip => intro σ _ _ f hf env; obtain ⟨m, rfl⟩ := succ_of_depth_le' hf; rfl
  | X q =>
      intro σ _ _ f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [Circ.substE, elab_X, eval_subst_litσ aenv env σ q]
  | H q =>
      intro σ _ _ f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [Circ.substE, elab_H, eval_subst_litσ aenv env σ q]
  | CX a b =>
      intro σ _ _ f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [Circ.substE, elab_CX, eval_subst_litσ aenv env σ a, eval_subst_litσ aenv env σ b]
  | Rz a b =>
      intro σ _ _ f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [Circ.substE, elab_Rz, eval_subst_litσ aenv env σ a, eval_subst_litσ aenv env σ b]
  | measure a b =>
      intro σ _ _ f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [Circ.substE, elab_measure, eval_subst_litσ aenv env σ a,
        eval_subst_litσ aenv env σ b]
  | CCX a b c =>
      intro σ _ _ f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [Circ.substE, elab_CCX, eval_subst_litσ aenv env σ a, eval_subst_litσ aenv env σ b,
        eval_subst_litσ aenv env σ c]
  | prim nm args =>
      intro σ _ _ f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [Circ.substE, elab_prim, litArgs_map_subst aenv env σ args]
  | call nm args =>
      intro σ _ hres f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      have hs : (genv.find nm).isSome = true := hres
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
      simp only [Circ.substE]
      rw [call_rule genv aenv m env hd, call_rule genv aenv m env hd]
      simp only [litArgs, litArgs_map_subst aenv env σ args]
  | cif c b ih =>
      intro σ hav hres f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [depth, Nat.add_le_add_iff_right] at hf
      simp only [Circ.substE, elab_cif, eval_subst_litσ aenv env σ c]
      rw [ih σ hav hres m hf env]
  | ctrl c b ih =>
      intro σ hav hres f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [depth, Nat.add_le_add_iff_right] at hf
      simp only [Circ.substE, elab_ctrl, eval_subst_litσ aenv env σ c]
      rw [ih σ hav hres m hf env]
  | embed o b ih =>
      intro σ hav hres f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [depth, Nat.add_le_add_iff_right] at hf
      simp only [Circ.substE, elab_embed, eval_subst_litσ aenv env σ o]
      rw [ih σ hav hres m hf env]
  | ite p a b iha ihb =>
      intro σ hav hres f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [depth] at hf
      simp only [callsResolve, Bool.and_eq_true] at hres
      simp only [Circ.substE, elab_ite, eval_subst_litσ_pred aenv env σ p]
      rw [iha σ (hav.mono (fun x hx => List.mem_append_left _ hx)) hres.1 m (by omega) env,
        ihb σ (hav.mono (fun x hx => List.mem_append_right _ hx)) hres.2 m (by omega) env]
  | seq a b iha ihb =>
      intro σ hav hres f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [depth] at hf
      simp only [callsResolve, Bool.and_eq_true] at hres
      simp only [Circ.substE, elab_seq]
      rw [iha σ (hav.mono (fun x hx => List.mem_append_left _ hx)) hres.1 m (by omega) env,
        ihb σ (hav.mono (fun x hx => List.mem_append_right _ hx)) hres.2 m (by omega) env]
  | forRange v lo hi b ih =>
      intro σ hav hres f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [depth, Nat.add_le_add_iff_right] at hf
      have hstab : ∀ p ∈ σ.filter (fun p => p.1 != v), v ∉ p.2.freeVars [] := by
        intro p hp hv
        exact hav p (List.mem_filter.mp hp).1 v hv (by simp only [binders]; simp)
      have hbb : Avoids (σ.filter (fun p => p.1 != v)) (binders b) := by
        intro p hp s hs hmem
        exact hav p (List.mem_filter.mp hp).1 s hs
          (by simp only [binders]; exact List.mem_cons_of_mem v hmem)
      simp only [Circ.substE, elab_forRange, eval_subst_litσ aenv env σ lo,
        eval_subst_litσ aenv env σ hi, litσ_filter aenv env v σ]
      congr 1
      funext k
      rw [ih (σ.filter (fun p => p.1 != v)) hbb hres m hf _,
        litσ_cons_of_avoids aenv env v _ hstab]
  | forRangeH v lo hi b ih =>
      intro σ hav hres f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [depth, Nat.add_le_add_iff_right] at hf
      have hstab : ∀ p ∈ σ.filter (fun p => p.1 != v), v ∉ p.2.freeVars [] := by
        intro p hp hv
        exact hav p (List.mem_filter.mp hp).1 v hv (by simp only [binders]; simp)
      have hbb : Avoids (σ.filter (fun p => p.1 != v)) (binders b) := by
        intro p hp s hs hmem
        exact hav p (List.mem_filter.mp hp).1 s hs
          (by simp only [binders]; exact List.mem_cons_of_mem v hmem)
      simp only [Circ.substE, elab_forRangeH, eval_subst_litσ aenv env σ lo,
        eval_subst_litσ aenv env σ hi, litσ_filter aenv env v σ]
      congr 1
      funext k
      rw [ih (σ.filter (fun p => p.1 != v)) hbb hres m hf _,
        litσ_cons_of_avoids aenv env v _ hstab]
  | forRangeDown v hi b ih =>
      intro σ hav hres f hf env
      obtain ⟨m, rfl⟩ := succ_of_depth_le' hf
      simp only [depth, Nat.add_le_add_iff_right] at hf
      have hstab : ∀ p ∈ σ.filter (fun p => p.1 != v), v ∉ p.2.freeVars [] := by
        intro p hp hv
        exact hav p (List.mem_filter.mp hp).1 v hv (by simp only [binders]; simp)
      have hbb : Avoids (σ.filter (fun p => p.1 != v)) (binders b) := by
        intro p hp s hs hmem
        exact hav p (List.mem_filter.mp hp).1 s hs
          (by simp only [binders]; exact List.mem_cons_of_mem v hmem)
      simp only [Circ.substE, elab_forRangeDown, eval_subst_litσ aenv env σ hi,
        litσ_filter aenv env v σ]
      congr 1
      funext k
      rw [ih (σ.filter (fun p => p.1 != v)) hbb hres m hf _,
        litσ_cons_of_avoids aenv env v _ hstab]

/-! ## §5. (b) THE SOUND RAW CALL RULE -/

/-- **THE RAW (`expand`-STYLE) CALL RULE, UNDER ITS SIDE CONDITIONS.** Inlining a call by RAW
    substitution — what `Circ.expand1` does — agrees with elaboration provided

      1. `Avoids (d.params.zip args) (binders d.body)` — no argument mentions a loop binder of the
         callee (this is what §3's witness violates), and
      2. `callsResolve genv d.body` — every call the callee makes resolves, and
      3. `depth d.body ≤ f` — the fuel reaches past the body's leaves.

    All three are necessary: (1) fails in `cap_diverges`, (2) fails in
    `unknown_call_defeats_capture_freedom`, and (3) fails because `elabAt … 0` is the identity
    (`Elab.elab_fuel_zero`), which distinguishes the two substituted bodies syntactically. -/
theorem call_rule_raw {n : String} {d : GadgetDef} (h : genv.find n = some d) (args : List GExpr)
    (hav : Avoids (d.params.zip args) (binders d.body))
    (hres : callsResolve genv d.body = true) (hf : depth d.body ≤ f) :
    elabAt genv aenv (f + 1) env (.call n args MapExpr.idM)
      = elabAt genv aenv f env (Circ.expand1 genv (.call n args MapExpr.idM)) := by
  rw [call_rule genv aenv f env h args, expand1_call genv h args,
    ← litσ_zip aenv env d.params args]
  exact (elab_substE_lit genv aenv d.body (d.params.zip args) hav hres f hf env).symm

/-- **POSITIVE CONTROL — `call_rule_raw` is not vacuous.** At a LITERAL argument the capture
    condition holds trivially, so raw inlining of §3's gadget is sound. Compare `cap_diverges`:
    the same gadget, the same rule, one argument apart. -/
theorem cap_raw_ok (aenv : ArrEnv) (f : Nat) (env : VarEnv) (mval : Nat) :
    elabAt capGenv aenv (f + 3) env (.call "g" [.lit mval] MapExpr.idM)
      = elabAt capGenv aenv (f + 2) env (Circ.expand1 capGenv (.call "g" [.lit mval] MapExpr.idM)) := by
  have hd : depth capDef.body = 2 := rfl
  refine call_rule_raw capGenv aenv (f + 2) env capGenv_find [.lit mval] ?_ rfl (by omega)
  intro p hp s hs
  have hp' : p = ("q", GExpr.lit mval) := by
    have hmem : p ∈ [("q", GExpr.lit mval)] := hp
    simpa using hmem
  subst hp'
  simp [FormalRV.Symbolic.NExpr.freeVars] at hs

/-- ⚠ **THE SIDE CONDITION THE EXERCISE DID NOT ANTICIPATE, PROVED NECESSARY.** Capture-freedom
    alone does NOT make raw inlining sound. Here the argument is a bare variable that the callee
    never binds — `Avoids` holds, `binders` is empty — but the callee's body calls a gadget that
    does not exist, so `elabAt` hands the un-inlined `call` back WITH ITS RAW ARGUMENTS
    (`Elab.elab_call_unknown`) and the raw and literalised substitutions stay distinguishable.

    Consequence for the language: the call rule needs `callsResolve` (equivalently, the `none` arm
    of the shipped `Circ.callsWellFormed`) as a precondition, and nothing in `Circ.instantiate`
    requires it. -/
def missGenv : GadgetEnv :=
  [{ name := "h", params := ["q"], body := .call "nosuch" [.var "q"] MapExpr.idM }]

theorem missGenv_find : missGenv.find "h" = some
    { name := "h", params := ["q"], body := .call "nosuch" [.var "q"] MapExpr.idM } := rfl

theorem unknown_call_defeats_capture_freedom (f : Nat) :
    elabAt missGenv [] (f + 1) [("z", 7)] (.call "h" [.var "z"] MapExpr.idM)
      ≠ elabAt missGenv [] f [("z", 7)] (Circ.expand1 missGenv (.call "h" [.var "z"] MapExpr.idM)) := by
  have hnone : missGenv.find "nosuch" = none := rfl
  have hL : elabAt missGenv [] (f + 1) [("z", 7)] (.call "h" [.var "z"] MapExpr.idM)
      = elabAt missGenv [] f [("z", 7)]
          (.call "nosuch" [.lit ((GExpr.var "z").eval [("z", 7)] [])] MapExpr.idM) := by
    rw [call_rule missGenv [] f [("z", 7)] missGenv_find [.var "z"]]
    rfl
  have hR : elabAt missGenv [] f [("z", 7)] (Circ.expand1 missGenv (.call "h" [.var "z"] MapExpr.idM))
      = elabAt missGenv [] f [("z", 7)] (.call "nosuch" [.var "z"] MapExpr.idM) := by
    rw [expand1_call missGenv missGenv_find [.var "z"]]
    rfl
  rw [hL, hR]
  cases f with
  | zero =>
      simp only [elab_fuel_zero]
      intro h
      injection h with _ hargs
      injection hargs with h1 _
      exact GExpr.noConfusion h1
  | succ m =>
      rw [elab_call_unknown missGenv [] m [("z", 7)] hnone,
        elab_call_unknown missGenv [] m [("z", 7)] hnone]
      intro h
      injection h with _ hargs
      injection hargs with h1 _
      exact GExpr.noConfusion h1

/-! ## §6. (c) ARITY — `zip` TRUNCATES, AND NOTHING NOTICES -/

/-- A TWO-parameter gadget. -/
def arityDef : GadgetDef :=
  { name := "g2", params := ["a", "b"], body := .CX (.var "a") (.var "b") }

def arityGenv : GadgetEnv := [arityDef]

theorem arityGenv_find : arityGenv.find "g2" = some arityDef := rfl

/-- **THE TWO-LINE DEMONSTRATION.** A ONE-argument call to a TWO-parameter gadget does not error.
    `d.params.zip args` truncates to `[("a", …)]`, so the formal `b` is never substituted, survives
    into the elaborated body as `.var "b"`, and is then resolved AGAINST THE CALLER'S ENVIRONMENT.
    Stated at an ABSTRACT argument, ABSTRACT caller environment and ABSTRACT fuel. -/
theorem arity_short (aenv : ArrEnv) (f : Nat) (env : VarEnv) (x : GExpr) :
    elabAt arityGenv aenv (f + 2) env (.call "g2" [x] MapExpr.idM)
      = Circ.CX (.lit (x.eval env aenv)) (.lit ((GExpr.var "b").eval env aenv)) := by
  rw [call_rule arityGenv aenv (f + 1) env arityGenv_find [x]]
  show elabAt arityGenv aenv (f + 1) env (Circ.CX (.lit (x.eval env aenv)) (.var "b")) = _
  rw [elab_CX arityGenv aenv f env (.lit (x.eval env aenv)) (.var "b")]
  rfl

/-- **THE MIS-BINDING, NAMED.** The one-argument call is *the same circuit* as the two-argument
    call whose second argument is the bare variable `b`. The language silently supplied an argument
    the programmer never wrote. -/
theorem arity_short_is_silent_default (aenv : ArrEnv) (f : Nat) (env : VarEnv) (x : GExpr) :
    elabAt arityGenv aenv (f + 2) env (.call "g2" [x] MapExpr.idM)
      = elabAt arityGenv aenv (f + 2) env (.call "g2" [x, .var "b"] MapExpr.idM) := by
  rw [arity_short aenv f env x, call_rule arityGenv aenv (f + 1) env arityGenv_find [x, .var "b"]]
  show _ = elabAt arityGenv aenv (f + 1) env
        (Circ.CX (.lit (x.eval env aenv)) (.lit ((GExpr.var "b").eval env aenv)))
  rw [elab_CX arityGenv aenv f env (.lit (x.eval env aenv)) (.lit ((GExpr.var "b").eval env aenv))]
  rfl

/-- ⚠ The missing argument is NOT defaulted to a constant. With no `b` in the caller it reads
    wire `0` … -/
theorem arity_short_reads_zero (aenv : ArrEnv) (f : Nat) (x : GExpr) :
    elabAt arityGenv aenv (f + 2) [] (.call "g2" [x] MapExpr.idM)
      = Circ.CX (.lit (x.eval [] aenv)) (.lit 0) :=
  arity_short aenv f [] x

/-- ⚠ … and with `b = 99` in the caller it reads wire `99`. Same call, same gadget, same arity
    error, different circuit: the unbound formal is DYNAMICALLY SCOPED. -/
theorem arity_short_reads_caller (aenv : ArrEnv) (f : Nat) (x : GExpr) :
    elabAt arityGenv aenv (f + 2) [("b", 99)] (.call "g2" [x] MapExpr.idM)
      = Circ.CX (.lit (x.eval [("b", 99)] aenv)) (.lit 99) :=
  arity_short aenv f [("b", 99)] x

/-- ⚠⚠ **THE SHARP FORM.** Put the wrong-arity call inside the CALLER'S OWN LOOP over a variable
    that happens to be named `b`, and the gadget targets A DIFFERENT WIRE ON EVERY TRIP — a
    three-gate ladder that the source text says is three copies of one gate. Parametric in the
    argument, the caller environment and the fuel. -/
theorem arity_short_captured_by_caller_loop (aenv : ArrEnv) (f : Nat) (env : VarEnv) (x : GExpr) :
    elabAt arityGenv aenv (f + 3) env (.forRange "b" (.lit 0) (.lit 3) (.call "g2" [x] MapExpr.idM))
      = unrollAsc (fun k => Circ.CX (.lit (x.eval (("b", k) :: env) aenv)) (.lit k)) 3 := by
  rw [elab_forRange arityGenv aenv (f + 2) env "b" (.lit 0) (.lit 3)]
  have hcell : (fun k : Nat =>
        elabAt arityGenv aenv (f + 2) (("b", (GExpr.lit 0).eval env aenv + k) :: env)
          (Circ.call "g2" [x] MapExpr.idM))
      = (fun k : Nat => Circ.CX (.lit (x.eval (("b", k) :: env) aenv)) (.lit k)) := by
    funext k
    rw [arity_short aenv f (("b", (GExpr.lit 0).eval env aenv + k) :: env) x]
    show Circ.CX (.lit (x.eval (("b", 0 + k) :: env) aenv))
          (.lit ((GExpr.var "b").eval (("b", 0 + k) :: env) aenv)) = _
    rw [Nat.zero_add]
    rfl
  rw [hcell]
  rfl

/-- ⚠⚠ **THE LIMIT CASE.** A ZERO-argument call to a two-parameter gadget is accepted too, and
    elaborates to a circuit in which BOTH formals are resolved against the caller. There is no
    arity at which the language complains. -/
theorem arity_zero_reads_caller (aenv : ArrEnv) (f : Nat) (env : VarEnv) :
    elabAt arityGenv aenv (f + 2) env (.call "g2" [] MapExpr.idM)
      = Circ.CX (.lit ((GExpr.var "a").eval env aenv)) (.lit ((GExpr.var "b").eval env aenv)) := by
  rw [call_rule arityGenv aenv (f + 1) env arityGenv_find []]
  show elabAt arityGenv aenv (f + 1) env (Circ.CX (.var "a") (.var "b")) = _
  rw [elab_CX arityGenv aenv f env (.var "a") (.var "b")]

/-- ⚠ The other direction of the same truncation: SURPLUS arguments are silently DROPPED. -/
theorem arity_long_drops (aenv : ArrEnv) (f : Nat) (env : VarEnv) (x y z : GExpr) :
    elabAt arityGenv aenv (f + 2) env (.call "g2" [x, y, z] MapExpr.idM)
      = elabAt arityGenv aenv (f + 2) env (.call "g2" [x, y] MapExpr.idM) := by
  rw [call_rule arityGenv aenv (f + 1) env arityGenv_find [x, y, z],
    call_rule arityGenv aenv (f + 1) env arityGenv_find [x, y]]
  rfl

/-! ### §6a. THE GENERAL STATEMENT, AND WHAT THE LANGUAGE SHOULD DO -/

/-- The keys a zipped substitution actually binds: a PREFIX of the formals. -/
theorem zip_keys : ∀ (params : List String) (args : List GExpr),
    (params.zip args).map (fun p => p.1) = params.take args.length := by
  intro params
  induction params with
  | nil => intro args; simp
  | cons p ps ih =>
      intro args
      cases args with
      | nil => rfl
      | cons a as => simp only [List.zip_cons_cons, List.map_cons, List.length_cons,
                        List.take_succ_cons, ih as]

theorem find?_eq_none_of_not_mem_keys (s : String) :
    ∀ (σ : List (String × GExpr)), s ∉ σ.map (fun p => p.1) →
      σ.find? (fun p => p.1 == s) = none := by
  intro σ
  induction σ with
  | nil => intro _; rfl
  | cons p t ih =>
      intro h
      simp only [List.map_cons, List.mem_cons, not_or] at h
      have hne : p.1 ≠ s := fun hc => h.1 hc.symm
      have hb : (p.1 == s) = false := by simpa using hne
      simp only [List.find?_cons, hb]
      exact ih h.2

/-- **THE UNBOUND FORMAL, IN GENERAL.** If a formal `p` is not among the keys the zip binds — which
    by `zip_keys` is exactly "it does not occur in the first `args.length` formals" — then every
    occurrence of `p` in the callee's body survives substitution unchanged and elaborates to
    THE CALLER'S value of `p`. This is the whole defect, at abstract `params`, `args`, `p`, `env`
    and fuel. -/
theorem unbound_formal_reads_caller (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    {params : List String} {args : List GExpr} (p : String)
    (hp : p ∉ params.take args.length) :
    elabAt genv aenv (f + 1) env ((Circ.X (.var p)).substE (params.zip args))
      = Circ.X (.lit ((GExpr.var p).eval env aenv)) := by
  have hkeys : p ∉ (params.zip args).map (fun q => q.1) := by
    rw [zip_keys params args]; exact hp
  have hnone : (params.zip args).find? (fun q => q.1 == p) = none :=
    find?_eq_none_of_not_mem_keys p _ hkeys
  have hsub : (GExpr.var p).subst (params.zip args) = .var p := by
    show (match (params.zip args).find? (fun q => q.1 == p) with
          | some q => q.2 | none => GExpr.var p) = _
    rw [hnone]
  show elabAt genv aenv (f + 1) env (Circ.X ((GExpr.var p).subst (params.zip args))) = _
  rw [hsub, elab_X genv aenv f env (.var p)]

/-- **POSITIVE CONTROL** — `unbound_formal_reads_caller`'s hypothesis is satisfiable, so the
    theorem is not vacuous: at a zero-argument call the zip binds nothing at all. -/
theorem unbound_formal_fires (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv) :
    elabAt genv aenv (f + 1) env ((Circ.X (.var "b")).substE (arityDef.params.zip []))
      = Circ.X (.lit ((GExpr.var "b").eval env aenv)) :=
  unbound_formal_reads_caller genv aenv f env "b" (by simp)

/-- **WHAT THE LANGUAGE SHOULD DO, PART 1: ARITY AS A PRECONDITION OF THE CALL RULE.**
    At matching arity the zip binds EVERY formal — no formal can fall through to the caller. This
    is the hypothesis `Circ.instantiate` does not have, and the conclusion is what makes a gadget
    a closed unit. -/
theorem every_formal_bound (aenv : ArrEnv) (env : VarEnv) {d : GadgetDef} {args : List GExpr}
    (harity : d.params.length = args.length) :
    (d.params.zip (litArgs aenv env args)).map (fun p => p.1) = d.params := by
  rw [zip_keys d.params (litArgs aenv env args)]
  have hlen : (litArgs aenv env args).length = args.length := by simp [litArgs]
  rw [hlen, ← harity, List.take_length]

/-- **WHAT THE LANGUAGE SHOULD DO, PART 2: THE CHECK ALREADY EXISTS.** The shipped
    `Circ.callsWellFormed` computes exactly the arity precondition — its docstring even records the
    GE2021 §3 bug it was written for — but it is a separate lint that `Circ.instantiate` never
    consults; two call sites (`GE2021Paper.lean:589`, `Gidney2025Direct.lean:1713`) wrap
    `instantiate` in it BY HAND. This is the missing implication, made available to the rule. -/
theorem arity_of_callsWellFormed {n : String} {d : GadgetDef} {args : List GExpr}
    (h : genv.find n = some d) (hw : Circ.callsWellFormed genv (.call n args MapExpr.idM) = true) :
    d.params.length = args.length := by
  have : (match genv.find n with
          | some d => d.params.length == args.length
          | none => false) = true := hw
  rw [h] at this
  simpa using this

/-- The shipped check also implies the RESOLUTION side condition §5 needs. -/
theorem callsResolve_of_callsWellFormed :
    ∀ (c : Circ), Circ.callsWellFormed genv c = true → callsResolve genv c = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ => intro _; rfl
  | call n args =>
      intro h
      have h' : (match genv.find n with
                 | some d => d.params.length == args.length
                 | none => false) = true := h
      show (genv.find n).isSome = true
      cases hn : genv.find n with
      | none => rw [hn] at h'; exact absurd h' (by simp)
      | some d => rfl
  | cif _ b ih | ctrl _ b ih | embed _ b ih => exact ih
  | forRange _ _ _ b ih | forRangeH _ _ _ b ih | forRangeDown _ _ b ih => exact ih
  | ite _ a b iha ihb | seq a b iha ihb =>
      intro h
      simp only [Circ.callsWellFormed, Bool.and_eq_true] at h
      simp only [callsResolve, Bool.and_eq_true]
      exact ⟨iha h.1, ihb h.2⟩

/-- **THE WELL-FORMED CALL RULE — the shape the rule should have had.** Both shipped checks
    consumed, plus the fuel bound: raw (`expand`-style) inlining is then sound, AND every formal of
    the callee is bound by the substitution, so no name can leak in from the caller. -/
theorem call_rule_wf {n : String} {d : GadgetDef} (h : genv.find n = some d) (args : List GExpr)
    (hw : Circ.callsWellFormed genv (.call n args MapExpr.idM) = true)
    (hbody : Circ.callsWellFormed genv d.body = true)
    (hav : Avoids (d.params.zip args) (binders d.body)) (hf : depth d.body ≤ f) :
    elabAt genv aenv (f + 1) env (.call n args MapExpr.idM)
        = elabAt genv aenv f env (Circ.expand1 genv (.call n args MapExpr.idM))
      ∧ (d.params.zip (litArgs aenv env args)).map (fun p => p.1) = d.params :=
  ⟨call_rule_raw genv aenv f env h args hav (callsResolve_of_callsWellFormed genv d.body hbody) hf,
   every_formal_bound aenv env (arity_of_callsWellFormed genv h hw)⟩

/-- **POSITIVE CONTROL — the well-formed rule's hypothesis bundle is INHABITED and the rule FIRES.**
    A correct two-argument call to the two-parameter gadget of §6 discharges all four hypotheses,
    at ABSTRACT arguments, environment and fuel. Without this the previous theorem could have been
    an unsatisfiable bundle. -/
theorem call_rule_wf_fires (aenv : ArrEnv) (f : Nat) (env : VarEnv) (x y : GExpr) :
    elabAt arityGenv aenv (f + 2) env (.call "g2" [x, y] MapExpr.idM)
        = elabAt arityGenv aenv (f + 1) env (Circ.expand1 arityGenv (.call "g2" [x, y] MapExpr.idM))
      ∧ (arityDef.params.zip (litArgs aenv env [x, y])).map (fun p => p.1) = arityDef.params := by
  have hb : binders arityDef.body = [] := rfl
  have hdep : depth arityDef.body = 1 := rfl
  exact call_rule_wf arityGenv aenv (f + 1) env arityGenv_find [x, y] rfl rfl
    (fun p _ s _ hmem => by rw [hb] at hmem; exact absurd hmem (by simp)) (by omega)

/-! ## §7. UNTRUSTED illustration

`#eval` only — no proof below depends on any of it. It exists so the three defects can be READ
rather than inferred from the theorem statements above. -/

section Illustration
open FormalRV.QParam.Ex5

-- (b) CAPTURE. `expand1` first, then elaborate: the caller's `i = 5` has been overwritten by the
-- callee's loop index. Prints `X(0) X(1)`.
#eval IO.println (elabAt capGenv [] 3 [("i", 5)] (Circ.expand1 capGenv (.call "g" [.var "i"] MapExpr.idM))).pretty
-- Elaborate directly: the argument is literalised in the caller first. Prints `X(5) X(5)`.
#eval IO.println (elabAt capGenv [] 4 [("i", 5)] (.call "g" [.var "i"] MapExpr.idM)).pretty

-- (c) ARITY. The SAME one-argument call to the two-parameter gadget, in two caller environments.
#eval IO.println (elabAt arityGenv [] 3 [("b", 99)] (.call "g2" [.lit 7] MapExpr.idM)).pretty  -- CX(7, 99)
#eval IO.println (elabAt arityGenv [] 3 [] (.call "g2" [.lit 7] MapExpr.idM)).pretty           -- CX(7, 0)
-- A ZERO-argument call to the same gadget is accepted as well.
#eval IO.println (elabAt arityGenv [] 3 [("a", 4), ("b", 9)] (.call "g2" [] MapExpr.idM)).pretty
-- The arity checker the language already ships SEES all three of these …
#eval Circ.callsWellFormed arityGenv (.call "g2" [.lit 7] MapExpr.idM)   -- false
#eval Circ.callsWellFormed arityGenv (.call "g2" [] MapExpr.idM)         -- false
-- … but `instantiate` never asks it, which is why the circuits above exist.

end Illustration

end FormalRV.QParam.Ex5

/-! ## §8. Verifier gate -/

#verify_clean FormalRV.QParam.Ex5.litσ_zip
#verify_clean FormalRV.QParam.Ex5.call_rule
#verify_clean FormalRV.QParam.Ex5.expand1_call
#verify_clean FormalRV.QParam.Ex5.call_rule_expand1
#verify_clean FormalRV.QParam.Ex5.call_rule_by_value
#verify_clean FormalRV.QParam.Ex5.call_rule_nested
#verify_clean FormalRV.QParam.Ex5.capGenv_find
#verify_clean FormalRV.QParam.Ex5.cap_elab
#verify_clean FormalRV.QParam.Ex5.cap_expand1
#verify_clean FormalRV.QParam.Ex5.cap_agree_of_stable
#verify_clean FormalRV.QParam.Ex5.cap_diverges
#verify_clean FormalRV.QParam.Ex5.Avoids.mono
#verify_clean FormalRV.QParam.Ex5.Avoids.filter
#verify_clean FormalRV.QParam.Ex5.succ_of_depth_le'
#verify_clean FormalRV.QParam.Ex5.find?_litσ
#verify_clean FormalRV.QParam.Ex5.litσ_filter
#verify_clean FormalRV.QParam.Ex5.eval_subst_litσ
#verify_clean FormalRV.QParam.Ex5.eval_subst_litσ_pred
#verify_clean FormalRV.QParam.Ex5.eval_cons_notFree
#verify_clean FormalRV.QParam.Ex5.litσ_cons_of_avoids
#verify_clean FormalRV.QParam.Ex5.elab_substE_lit
#verify_clean FormalRV.QParam.Ex5.call_rule_raw
#verify_clean FormalRV.QParam.Ex5.cap_raw_ok
#verify_clean FormalRV.QParam.Ex5.missGenv_find
#verify_clean FormalRV.QParam.Ex5.unknown_call_defeats_capture_freedom
#verify_clean FormalRV.QParam.Ex5.arityGenv_find
#verify_clean FormalRV.QParam.Ex5.arity_short
#verify_clean FormalRV.QParam.Ex5.arity_short_is_silent_default
#verify_clean FormalRV.QParam.Ex5.arity_short_reads_zero
#verify_clean FormalRV.QParam.Ex5.arity_short_reads_caller
#verify_clean FormalRV.QParam.Ex5.arity_short_captured_by_caller_loop
#verify_clean FormalRV.QParam.Ex5.arity_zero_reads_caller
#verify_clean FormalRV.QParam.Ex5.arity_long_drops
#verify_clean FormalRV.QParam.Ex5.unrollAsc_two
#verify_clean FormalRV.QParam.Ex5.litArgs_map_subst
#verify_clean FormalRV.QParam.Ex5.unbound_formal_fires
#verify_clean FormalRV.QParam.Ex5.call_rule_wf_fires
#verify_clean FormalRV.QParam.Ex5.zip_keys
#verify_clean FormalRV.QParam.Ex5.find?_eq_none_of_not_mem_keys
#verify_clean FormalRV.QParam.Ex5.unbound_formal_reads_caller
#verify_clean FormalRV.QParam.Ex5.every_formal_bound
#verify_clean FormalRV.QParam.Ex5.arity_of_callsWellFormed
#verify_clean FormalRV.QParam.Ex5.callsResolve_of_callsWellFormed
#verify_clean FormalRV.QParam.Ex5.call_rule_wf
