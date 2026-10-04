/-
  FormalRV.Shor.ProgramAdapters.CircSubst
  ═══════════════════════════════════════
  CERTIFICATE tier.  ★★★ **Substitution on the `wires` rail** — the transposition that lets a leaf
  FOOTPRINT certificate, proved once at a gadget's own parameter names, transfer to a call site that
  passes COMPOUND arguments.

  ## Why this module is a transposition and not new mathematics

  `Unlookup/Layout.lean` proves `ppBody_confinedIn` / `relBody_confinedIn` at the BARE parameter
  names `ppBody (.var "k") (.var "addrBase") (.var "ppBase")`.  `unlkAt` applies the same bodies at
  `kLE wE = .div wE (.lit 2)` and `hiAddrE wE addrBaseE`.  Those are different Lean terms and
  `confinedIn_seq` unifies syntactically, so Steps 6–8 could only discharge their footprint
  hypotheses at one configuration.

  The fix is NOT to re-state the footprint column at `GExpr` arguments.  `FormalRV/Descent/CallInv.lean`
  already contains the whole substitution theory — for the `applyNat` rail — and two measured facts
  say it applies here unchanged:

  1. **Applying a body to compound arguments IS substitution.**
     `ppBody E₁ E₂ E₃ = (ppBody (.var "k") (.var "addrBase") (.var "ppBase")).substE σ` holds by
     `rfl` (§3 pins it), so no bridge is needed for that step.
  2. **`AvoidsB` holds for the shipped substitution.**  `loopBinders (ppBody …) = ["i","S"]`, while
     the shipped arguments' free variables are `{w}`, `{addrBase}`, `{ppLow}` — disjoint.  Capture
     is impossible exactly then, which is `CallInv`'s §2h condition, not a new one.

  So all that was missing is the `wires` analogue of two theorems that already exist on `applyNat`:
  `wires_congr` mirrors `CallInv.applyNat_congr`, and `wires_substE` mirrors `CallInv.substAt`.
  Everything they need — `EnvEq`, `EnvEq.cons`, `eval_congr`, `envEq_bind`, `AvoidsB`,
  `stable_of_avoids`, `sigmaEval` — is imported, not restated.

  ## ⚠ The one mismatch, and why it costs a hypothesis rather than a refactor

  `CallInv.sigmaEval` evaluates its arguments at the EMPTY `ArrEnv` (`p.2.eval env []`), which is
  right for `Circ.applyNat` — that semantics has no array environment — and wrong in general for
  `Circ.wires`, which carries a real `aenv`.  Generalising `sigmaEval` in place would touch 45 sites
  in a 1559-line module.

  Instead the gap is closed by a HYPOTHESIS that the substituted arguments are array-free, plus
  `ArrEnvIrrelevance.gexpr_eval_congr` — *an array-free expression evaluates independently of the
  array environment*, which this refactor already proved for exactly this kind of reason.  The
  hypothesis is decidable, discharged by `rfl` at every real call site (a gadget argument is built
  from parameters and literals, never from a table read), and §4 exhibits a substitution where it
  FAILS so it is not decoration.

  Unifying `sigmaEval` to carry `aenv` remains the tidier long-term fix; it is recorded in
  `HANDOFF_GE2021_STEP2.md` §5b and is not needed by anything here.
-/
import FormalRV.Descent.CallInv
import FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircSubst

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR
open FormalRV.Descent.CallInv
  (EnvEq eval_congr sigmaEval envEq_bind AvoidsB stable_of_avoids)
open FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance (gexpr_eval_congr)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. ★ `wires` RESPECTS ENVIRONMENT EQUIVALENCE

The `wires` analogue of `CallInv.applyNat_congr`.  Same induction, one arm per constructor, and
simpler at every leaf: `wires` builds a list of evaluated indices, so each arm is `eval_congr`
applied pointwise, with no state and no `funext`. -/

/-- A predicate reads its environment through `GExpr.eval` only. -/
private theorem pred_eval_congr {e₁ e₂ : VarEnv} (h : EnvEq e₁ e₂) (aenv : ArrEnv) (q : GPred) :
    q.eval e₁ aenv = q.eval e₂ aenv := by
  cases q with
  | testBit c n => simp only [GPred.eval, eval_congr h aenv c, eval_congr h aenv n]
  | isZero e => simp only [GPred.eval, eval_congr h aenv e]
  | nonzero e => simp only [GPred.eval, eval_congr h aenv e]

/-- **★ Lookup-equal environments give the same footprint.** -/
theorem wires_congr : ∀ (c : Circ) {e₁ e₂ : VarEnv}, EnvEq e₁ e₂ → ∀ (aenv : ArrEnv),
    c.wires e₁ aenv = c.wires e₂ aenv := by
  intro c
  induction c with
  | skip | prim _ _ | call _ _ => intro _ _ _ _; rfl
  | X q => intro _ _ h aenv; simp only [Circ.wires, eval_congr h aenv q]
  | H q => intro _ _ h aenv; simp only [Circ.wires, eval_congr h aenv q]
  | Rz q k => intro _ _ h aenv; simp only [Circ.wires, eval_congr h aenv q]
  | CX a b => intro _ _ h aenv; simp only [Circ.wires, eval_congr h aenv a, eval_congr h aenv b]
  | CCX a b c =>
      intro _ _ h aenv
      simp only [Circ.wires, eval_congr h aenv a, eval_congr h aenv b, eval_congr h aenv c]
  | measure q c => intro _ _ h aenv; simp only [Circ.wires, eval_congr h aenv q, eval_congr h aenv c]
  | cif c b ih => intro _ _ h aenv; simp only [Circ.wires, eval_congr h aenv c, ih h aenv]
  | cifPar v n c q b ih =>
      intro e₁ e₂ h aenv
      have hb : ∀ k, b.wires ((v, k) :: e₁) aenv = b.wires ((v, k) :: e₂) aenv :=
        fun k => ih (EnvEq.cons h v k) aenv
      have hc : ∀ k, c.eval ((v, k) :: e₁) aenv = c.eval ((v, k) :: e₂) aenv :=
        fun k => eval_congr (EnvEq.cons h v k) aenv c
      have hq : ∀ k, q.eval ((v, k) :: e₁) aenv = q.eval ((v, k) :: e₂) aenv :=
        fun k => pred_eval_congr (EnvEq.cons h v k) aenv q
      simp only [Circ.wires, eval_congr h aenv n, hb, hc, hq]
  | ctrl q b ih => intro _ _ h aenv; simp only [Circ.wires, eval_congr h aenv q, ih h aenv]
  | embed o b ih => intro _ _ h aenv; simp only [Circ.wires, eval_congr h aenv o, ih h aenv]
  | seq a b iha ihb => intro _ _ h aenv; simp only [Circ.wires, iha h aenv, ihb h aenv]
  | ite p a b iha ihb =>
      intro e₁ e₂ h aenv
      show (if p.eval e₁ aenv then a.wires e₁ aenv else b.wires e₁ aenv) = _
      have hp : p.eval e₁ aenv = p.eval e₂ aenv := by
        cases p with
        | testBit c n => simp only [GPred.eval, eval_congr h aenv c, eval_congr h aenv n]
        | isZero e => simp only [GPred.eval, eval_congr h aenv e]
        | nonzero e => simp only [GPred.eval, eval_congr h aenv e]
      rw [hp, iha h aenv, ihb h aenv]
      rfl
  | forRange v lo hi b ih =>
      intro e₁ e₂ h aenv
      show (List.range (hi.eval e₁ aenv - lo.eval e₁ aenv)).foldl
          (fun acc k => acc ++ b.wires ((v, lo.eval e₁ aenv + k) :: e₁) aenv) []
        = (List.range (hi.eval e₂ aenv - lo.eval e₂ aenv)).foldl
          (fun acc k => acc ++ b.wires ((v, lo.eval e₂ aenv + k) :: e₂) aenv) []
      rw [eval_congr h aenv hi, eval_congr h aenv lo]
      have hfun : (fun (acc : List Nat) (k : Nat) =>
            acc ++ b.wires ((v, lo.eval e₂ aenv + k) :: e₁) aenv)
          = (fun (acc : List Nat) (k : Nat) =>
            acc ++ b.wires ((v, lo.eval e₂ aenv + k) :: e₂) aenv) := by
        funext acc k
        rw [ih (EnvEq.cons h v (lo.eval e₂ aenv + k)) aenv]
      rw [hfun]
  | forRangeH v lo hi b ih =>
      intro e₁ e₂ h aenv
      show (List.range (hi.eval e₁ aenv - lo.eval e₁ aenv)).foldl
          (fun acc k => acc ++ b.wires ((v, lo.eval e₁ aenv + k) :: e₁) aenv) []
        = (List.range (hi.eval e₂ aenv - lo.eval e₂ aenv)).foldl
          (fun acc k => acc ++ b.wires ((v, lo.eval e₂ aenv + k) :: e₂) aenv) []
      rw [eval_congr h aenv hi, eval_congr h aenv lo]
      have hfun : (fun (acc : List Nat) (k : Nat) =>
            acc ++ b.wires ((v, lo.eval e₂ aenv + k) :: e₁) aenv)
          = (fun (acc : List Nat) (k : Nat) =>
            acc ++ b.wires ((v, lo.eval e₂ aenv + k) :: e₂) aenv) := by
        funext acc k
        rw [ih (EnvEq.cons h v (lo.eval e₂ aenv + k)) aenv]
      rw [hfun]
  | forRangeDown v hi b ih =>
      intro e₁ e₂ h aenv
      show ((List.range (hi.eval e₁ aenv)).reverse).foldl
          (fun acc k => acc ++ b.wires ((v, k) :: e₁) aenv) []
        = ((List.range (hi.eval e₂ aenv)).reverse).foldl
          (fun acc k => acc ++ b.wires ((v, k) :: e₂) aenv) []
      rw [eval_congr h aenv hi]
      have hfun : (fun (acc : List Nat) (k : Nat) => acc ++ b.wires ((v, k) :: e₁) aenv)
          = (fun (acc : List Nat) (k : Nat) => acc ++ b.wires ((v, k) :: e₂) aenv) := by
        funext acc k
        rw [ih (EnvEq.cons h v k) aenv]
      rw [hfun]

/-! ## §2. ★★★ SUBSTITUTION ON THE `wires` RAIL

The `wires` analogue of `CallInv.substAt`.  Two hypotheses, and §3 shows neither is decoration:

* `AvoidsB σ (Circ.loopBinders c)` — no substituted argument mentions a loop binder of the body.  This is
  `CallInv`'s §2h condition verbatim, the one that COMPOSES (its `GroundSub` predecessor does not),
  and `stable_of_avoids` is what discharges the loop rules' obligation from it.
* array-freeness of the arguments — the `sigmaEval`/`aenv` mismatch described in the header. -/

/-- Under array-freeness, `eval_subst`'s environment IS `CallInv`'s `sigmaEval`. -/
theorem sigmaEval_eq_of_arrFree (σ : List (String × GExpr)) (env : VarEnv) (aenv : ArrEnv)
    (harr : ∀ p ∈ σ, p.2.arrSyms = []) :
    σ.map (fun p => (p.1, p.2.eval env aenv)) = sigmaEval σ env := by
  refine List.map_congr_left ?_
  intro p hp
  rw [gexpr_eval_congr p.2 (harr p hp) env aenv []]

/-- Substitute-then-evaluate, in `sigmaEval` form. -/
theorem eval_subst_sigma (σ : List (String × GExpr)) (env : VarEnv) (aenv : ArrEnv)
    (harr : ∀ p ∈ σ, p.2.arrSyms = []) (e : GExpr) :
    (e.subst σ).eval env aenv = e.eval (sigmaEval σ env ++ env) aenv := by
  rw [eval_subst σ env aenv e, sigmaEval_eq_of_arrFree σ env aenv harr]

/-- The predicate version, for the `ite` arm. -/
theorem eval_subst_sigma_pred (σ : List (String × GExpr)) (env : VarEnv) (aenv : ArrEnv)
    (harr : ∀ p ∈ σ, p.2.arrSyms = []) (q : GPred) :
    (q.subst σ).eval env aenv = q.eval (sigmaEval σ env ++ env) aenv := by
  rw [eval_subst_pred σ env aenv q, sigmaEval_eq_of_arrFree σ env aenv harr]

private theorem arrFree_filter {σ : List (String × GExpr)} (P : String × GExpr → Bool)
    (harr : ∀ p ∈ σ, p.2.arrSyms = []) : ∀ p ∈ σ.filter P, p.2.arrSyms = [] :=
  fun p hp => harr p (List.mem_of_mem_filter hp)

/-- **★★★ THE FOOTPRINT OF A SUBSTITUTED BODY IS THE BODY'S FOOTPRINT IN THE EXTENDED
ENVIRONMENT.**

This is what makes a leaf footprint certificate transfer to a call site: `ppBody E₁ E₂ E₃` is
`(ppBody bare).substE σ` by `rfl`, so its wires at `env` are the bare body's wires at
`sigmaEval σ env ++ env` — where `ppBody_confinedIn`'s hypotheses hold by `eval_var_here`. -/
theorem wires_substE : ∀ (c : Circ) (σ : List (String × GExpr)) (env : VarEnv) (aenv : ArrEnv),
    AvoidsB σ (Circ.loopBinders c) → (∀ p ∈ σ, p.2.arrSyms = []) →
    (c.substE σ).wires env aenv = c.wires (sigmaEval σ env ++ env) aenv := by
  intro c
  induction c with
  | skip | prim _ _ | call _ _ => intro _ _ _ _ _; rfl
  | X q => intro σ env aenv _ ha; simp only [Circ.substE, Circ.wires, eval_subst_sigma σ env aenv ha]
  | H q => intro σ env aenv _ ha; simp only [Circ.substE, Circ.wires, eval_subst_sigma σ env aenv ha]
  | Rz q k =>
      intro σ env aenv _ ha; simp only [Circ.substE, Circ.wires, eval_subst_sigma σ env aenv ha]
  | CX a b =>
      intro σ env aenv _ ha; simp only [Circ.substE, Circ.wires, eval_subst_sigma σ env aenv ha]
  | CCX a b c =>
      intro σ env aenv _ ha; simp only [Circ.substE, Circ.wires, eval_subst_sigma σ env aenv ha]
  | measure q c =>
      intro σ env aenv _ ha; simp only [Circ.substE, Circ.wires, eval_subst_sigma σ env aenv ha]
  | cif c b ih =>
      intro σ env aenv hA ha
      simp only [Circ.substE, Circ.wires, eval_subst_sigma σ env aenv ha, ih σ env aenv hA ha]
  | cifPar v n c q b ih =>
      intro σ env aenv hA ha
      have hv : ∀ p ∈ σ, v ∉ p.2.freeVars [] :=
        fun p hp hmem => hA p hp v hmem (List.mem_cons_self ..)
      have hAb : AvoidsB (σ.filter (fun p => p.1 != v)) (Circ.loopBinders b) :=
        AvoidsB.mono (AvoidsB.filter hA _) (fun x hx => List.mem_cons_of_mem v hx)
      have haf := arrFree_filter (fun p : String × GExpr => p.1 != v) ha
      have hb : ∀ k, (b.substE (σ.filter (fun p => p.1 != v))).wires ((v, k) :: env) aenv
          = b.wires ((v, k) :: (sigmaEval σ env ++ env)) aenv := by
        intro k
        rw [ih (σ.filter (fun p => p.1 != v)) _ aenv hAb haf, stable_of_avoids hv env _,
          wires_congr b (envEq_bind v k env σ) aenv]
      have hc : ∀ k, (c.subst (σ.filter (fun p => p.1 != v))).eval ((v, k) :: env) aenv
          = c.eval ((v, k) :: (sigmaEval σ env ++ env)) aenv := by
        intro k
        rw [eval_subst_sigma _ _ aenv haf c, stable_of_avoids hv env _,
          eval_congr (envEq_bind v k env σ) aenv c]
      have hq : ∀ k, (q.subst (σ.filter (fun p => p.1 != v))).eval ((v, k) :: env) aenv
          = q.eval ((v, k) :: (sigmaEval σ env ++ env)) aenv := by
        intro k
        rw [eval_subst_sigma_pred _ _ aenv haf q, stable_of_avoids hv env _,
          pred_eval_congr (envEq_bind v k env σ) aenv q]
      simp only [Circ.substE, Circ.wires, eval_subst_sigma σ env aenv ha, hb, hc, hq]
  | ctrl q b ih =>
      intro σ env aenv hA ha
      simp only [Circ.substE, Circ.wires, eval_subst_sigma σ env aenv ha, ih σ env aenv hA ha]
  | embed o b ih =>
      intro σ env aenv hA ha
      simp only [Circ.substE, Circ.wires, eval_subst_sigma σ env aenv ha, ih σ env aenv hA ha]
  | seq a b iha ihb =>
      intro σ env aenv hA ha
      have hAa : AvoidsB σ (Circ.loopBinders a) :=
        AvoidsB.mono hA (fun x hx => List.mem_append_left _ hx)
      have hAb : AvoidsB σ (Circ.loopBinders b) :=
        AvoidsB.mono hA (fun x hx => List.mem_append_right _ hx)
      simp only [Circ.substE, Circ.wires, iha σ env aenv hAa ha, ihb σ env aenv hAb ha]
  | ite p a b iha ihb =>
      intro σ env aenv hA ha
      have hAa : AvoidsB σ (Circ.loopBinders a) :=
        AvoidsB.mono hA (fun x hx => List.mem_append_left _ hx)
      have hAb : AvoidsB σ (Circ.loopBinders b) :=
        AvoidsB.mono hA (fun x hx => List.mem_append_right _ hx)
      show (if (p.subst σ).eval env aenv then (a.substE σ).wires env aenv
            else (b.substE σ).wires env aenv) = _
      rw [eval_subst_sigma_pred σ env aenv ha, iha σ env aenv hAa ha, ihb σ env aenv hAb ha]
      rfl
  | forRange v lo hi b ih =>
      intro σ env aenv hA ha
      have hv : ∀ p ∈ σ, v ∉ p.2.freeVars [] :=
        fun p hp hmem => hA p hp v hmem (List.mem_cons_self ..)
      have hAb : AvoidsB (σ.filter (fun p => p.1 != v)) (Circ.loopBinders b) :=
        AvoidsB.mono (AvoidsB.filter hA _) (fun x hx => List.mem_cons_of_mem v hx)
      show (List.range ((hi.subst σ).eval env aenv - (lo.subst σ).eval env aenv)).foldl
          (fun acc k => acc ++ (b.substE (σ.filter (fun p => p.1 != v))).wires
            ((v, (lo.subst σ).eval env aenv + k) :: env) aenv) [] = _
      rw [eval_subst_sigma σ env aenv ha lo, eval_subst_sigma σ env aenv ha hi]
      have hfun : (fun (acc : List Nat) (k : Nat) =>
            acc ++ (b.substE (σ.filter (fun p => p.1 != v))).wires
              ((v, lo.eval (sigmaEval σ env ++ env) aenv + k) :: env) aenv)
          = (fun (acc : List Nat) (k : Nat) =>
            acc ++ b.wires ((v, lo.eval (sigmaEval σ env ++ env) aenv + k)
              :: (sigmaEval σ env ++ env)) aenv) := by
        funext acc k
        rw [ih (σ.filter (fun p => p.1 != v)) _ aenv hAb (arrFree_filter _ ha),
          stable_of_avoids hv env _,
          wires_congr b (envEq_bind v (lo.eval (sigmaEval σ env ++ env) aenv + k) env σ) aenv]
      rw [hfun]
      rfl
  | forRangeH v lo hi b ih =>
      intro σ env aenv hA ha
      have hv : ∀ p ∈ σ, v ∉ p.2.freeVars [] :=
        fun p hp hmem => hA p hp v hmem (List.mem_cons_self ..)
      have hAb : AvoidsB (σ.filter (fun p => p.1 != v)) (Circ.loopBinders b) :=
        AvoidsB.mono (AvoidsB.filter hA _) (fun x hx => List.mem_cons_of_mem v hx)
      show (List.range ((hi.subst σ).eval env aenv - (lo.subst σ).eval env aenv)).foldl
          (fun acc k => acc ++ (b.substE (σ.filter (fun p => p.1 != v))).wires
            ((v, (lo.subst σ).eval env aenv + k) :: env) aenv) [] = _
      rw [eval_subst_sigma σ env aenv ha lo, eval_subst_sigma σ env aenv ha hi]
      have hfun : (fun (acc : List Nat) (k : Nat) =>
            acc ++ (b.substE (σ.filter (fun p => p.1 != v))).wires
              ((v, lo.eval (sigmaEval σ env ++ env) aenv + k) :: env) aenv)
          = (fun (acc : List Nat) (k : Nat) =>
            acc ++ b.wires ((v, lo.eval (sigmaEval σ env ++ env) aenv + k)
              :: (sigmaEval σ env ++ env)) aenv) := by
        funext acc k
        rw [ih (σ.filter (fun p => p.1 != v)) _ aenv hAb (arrFree_filter _ ha),
          stable_of_avoids hv env _,
          wires_congr b (envEq_bind v (lo.eval (sigmaEval σ env ++ env) aenv + k) env σ) aenv]
      rw [hfun]
      rfl
  | forRangeDown v hi b ih =>
      intro σ env aenv hA ha
      have hv : ∀ p ∈ σ, v ∉ p.2.freeVars [] :=
        fun p hp hmem => hA p hp v hmem (List.mem_cons_self ..)
      have hAb : AvoidsB (σ.filter (fun p => p.1 != v)) (Circ.loopBinders b) :=
        AvoidsB.mono (AvoidsB.filter hA _) (fun x hx => List.mem_cons_of_mem v hx)
      show ((List.range ((hi.subst σ).eval env aenv)).reverse).foldl
          (fun acc k => acc ++ (b.substE (σ.filter (fun p => p.1 != v))).wires
            ((v, k) :: env) aenv) [] = _
      rw [eval_subst_sigma σ env aenv ha hi]
      have hfun : (fun (acc : List Nat) (k : Nat) =>
            acc ++ (b.substE (σ.filter (fun p => p.1 != v))).wires ((v, k) :: env) aenv)
          = (fun (acc : List Nat) (k : Nat) =>
            acc ++ b.wires ((v, k) :: (sigmaEval σ env ++ env)) aenv) := by
        funext acc k
        rw [ih (σ.filter (fun p => p.1 != v)) _ aenv hAb (arrFree_filter _ ha),
          stable_of_avoids hv env _, wires_congr b (envEq_bind v k env σ) aenv]
      rw [hfun]
      rfl

/-! ## §3. ★★ THE TRANSFER RULE — a leaf footprint certificate, at a call site

This is the point of the module.  `confinedIn` is defined over `wires`, so §2 turns it into a
statement about the SUBSTITUTED body at the caller's environment — which is exactly the form a
composite needs and the form the existing certificates could not be used in. -/

/-- **★★ A footprint certificate transfers across substitution.**

Read it as: to bound the footprint of a gadget body applied to COMPOUND arguments, prove the bound
once at the gadget's own parameter names, in the environment that binds them to the arguments'
values.  That environment is `sigmaEval σ env ++ env`, where the three `eval_var_here` lookups the
leaf certificate asks for hold definitionally. -/
theorem confinedIn_substE {Cfg : Type} (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop)
    (c : Cfg) (prog : Circ) (σ : List (String × GExpr))
    (hA : AvoidsB σ (Circ.loopBinders prog)) (harr : ∀ p ∈ σ, p.2.arrSyms = [])
    (h : confinedIn (sigmaEval σ env ++ env) aenv S c prog) :
    confinedIn env aenv S c (prog.substE σ) := by
  intro w hw
  rw [wires_substE prog σ env aenv hA harr] at hw
  exact h w hw

/-! ## §4. ANTI-VACUITY — both hypotheses are load-bearing

Neither side condition is defensive noise; each is refuted-if-dropped by an explicit counterexample,
which is the discipline this repo requires of every layout/index identity. -/

/-- **★ CAPTURE IS REAL.**  Drop `AvoidsB` and §2 is FALSE.

Substituting `x := i` into `forRange "i" 0 2 (X x)` gives `forRange "i" 0 2 (X i)`, whose footprint
is `[0, 1]` — the binder captured the argument.  Evaluating the ORIGINAL body in the extended
environment instead binds `x` to `i`'s value OUTSIDE the loop (`0`), giving `[0, 0]`.

`CallInv.substE_capture` exhibits the same failure on the `applyNat` rail; this is its `wires`
counterpart. -/
theorem wires_substE_needs_AvoidsB :
    ((Circ.forRange "i" (.lit 0) (.lit 2) (Circ.X (.var "x"))).substE [("x", .var "i")]).wires [] []
      ≠ (Circ.forRange "i" (.lit 0) (.lit 2) (Circ.X (.var "x"))).wires
          (sigmaEval [("x", .var "i")] [] ++ []) [] := by decide

/-- **★ ARRAY-FREENESS IS REAL.**  Drop it and §2 is FALSE.

`CallInv.sigmaEval` evaluates at the EMPTY `ArrEnv`, so substituting a TABLE READ `x := T[0]` and
then evaluating at a real `aenv` gives wire `7`, while `sigmaEval` binds `x` to `T[0]` read at the
empty environment — wire `0`.  This is precisely the mismatch the header describes, and it is why
the hypothesis is a hypothesis rather than an oversight. -/
theorem wires_substE_needs_arrFree :
    ((Circ.X (.var "x")).substE [("x", .idx "T" (.lit 0))]).wires [] [("T", fun _ => 7)]
      ≠ (Circ.X (.var "x")).wires
          (sigmaEval [("x", .idx "T" (.lit 0))] [] ++ []) [("T", fun _ => 7)] := by decide

/-- **★ …and the rule FIRES on a real substitution.**  Substituting a compound, capture-free,
array-free argument gives the expected footprint — so §2 is not a theorem whose hypotheses nothing
satisfies. -/
theorem wires_substE_fires :
    ((Circ.forRange "i" (.lit 0) (.lit 2) (Circ.X (.var "p"))).substE
        [("p", .add (.var "b") (.lit 5))]).wires [("b", 10)] [] = [15, 15] := by decide

end FormalRV.Shor.ProgramAdapters.CircSubst

#verify_clean FormalRV.Shor.ProgramAdapters.CircSubst.wires_congr
#verify_clean FormalRV.Shor.ProgramAdapters.CircSubst.confinedIn_substE
#verify_clean FormalRV.Shor.ProgramAdapters.CircSubst.wires_substE_needs_AvoidsB
#verify_clean FormalRV.Shor.ProgramAdapters.CircSubst.wires_substE_needs_arrFree
#verify_clean FormalRV.Shor.ProgramAdapters.CircSubst.wires_substE_fires
#verify_clean FormalRV.Shor.ProgramAdapters.CircSubst.sigmaEval_eq_of_arrFree
#verify_clean FormalRV.Shor.ProgramAdapters.CircSubst.eval_subst_sigma
#verify_clean FormalRV.Shor.ProgramAdapters.CircSubst.eval_subst_sigma_pred
#verify_clean FormalRV.Shor.ProgramAdapters.CircSubst.wires_substE
