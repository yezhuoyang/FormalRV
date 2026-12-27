import FormalRV.Descent.Passes.Ground.GroundAdmit

/-!
# Admission by contracts

`AdmitL` asks every item of a body to pass its checks at one parameter point, and a call's callee
to pass them one call level down (`AdmitCall`).  Checking that at every parameter point at once is
a proof about the source, not a computation.  This module makes that proof modular, as Hoare logic
does for correctness:

* each gadget carries a **contract** (`Contract`): a precondition on its environment and
  placement, and a rank that bounds its call depth;
* each body is admitted once, under its gadget's precondition, with every call site discharged by
  the callee's contract at a smaller rank (`LibK`);
* `callK_admit` turns that into `AdmitCall` at every call depth above the rank, so a program body
  admitted against the contracts is admitted outright (`admit_of_contracts`).

Recursion is covered by the rank: a self-call must lower it (as `unaryQROMSegCoh` lowers its depth
parameter).  Only identity-placed calls are admitted this way, as the endpoint's `GadgetsOK`
already requires.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM

/-- **A gadget's admission contract**: when it may be called, and how deep its calls go. -/
structure Contract where
  pre : VarEnv → Nat → Prop
  rank : VarEnv → Nat

variable (gs : GadgetEnv) (admS : Circ → VarEnv → Nat → Prop) (D : Nat) (ae : ArrEnv)
  (K : String → Contract)

/-- The callee's environment at a call site: its formals bound to the evaluated arguments. -/
def calleeEnv (d : GadgetDef) (as : List GExpr) (env : VarEnv) : VarEnv :=
  d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env

/-- **A call site meets its callee's contract below rank `r`.** -/
def CallK (r : Nat) (g : String) (as : List GExpr) (m : MapExpr) (env : VarEnv) (off : Nat) :
    Prop :=
  ∃ d, gs.find g = some d ∧ isRev g = false ∧ d.params.length = as.length ∧ m = MapExpr.idM ∧
    (K g).pre (calleeEnv ae d as env) off ∧ (K g).rank (calleeEnv ae d as env) < r

/-- **The library meets its contracts**: every gadget's body is admitted under its
precondition, each call in it below the gadget's own rank. -/
def LibK : Prop :=
  ∀ g d, gs.find g = some d → ∀ R, dict d.body = some R → ∀ env off, (K g).pre env off →
    AdmitL (CallK gs ae K ((K g).rank env)) admS D ae env off R

variable {gs admS D ae K}

theorem CallK.mono {r r' : Nat} (hr : r ≤ r') {g : String} {as : List GExpr} {m : MapExpr}
    {env : VarEnv} {off : Nat} (h : CallK gs ae K r g as m env off) :
    CallK gs ae K r' g as m env off := by
  obtain ⟨d, hd, hrev, har, hm, hpre, hrank⟩ := h
  exact ⟨d, hd, hrev, har, hm, hpre, by omega⟩

mutual
/-- Admission is monotone in the call rule. -/
theorem AdmitI.mono {admC admC' : String → List GExpr → MapExpr → VarEnv → Nat → Prop}
    (h : ∀ g as m env off, admC g as m env off → admC' g as m env off) :
    ∀ (env : VarEnv) (off : Nat) (i : Item Run), AdmitI admC admS D ae env off i →
      AdmitI admC' admS D ae env off i
  | _, _, .leaf _, hi => hi
  | _, _, .meas _ _, hi => hi
  | env, _off, .embed _o b, hi => AdmitL.mono h env _ b hi
  | _, off, .loop .asc _ _ _ b, hi => fun k hk ↦ AdmitL.mono h _ off b (hi k hk)
  | _, off, .loop .head _ _ _ b, hi => fun k hk ↦ AdmitL.mono h _ off b (hi k hk)
  | _, off, .loop .desc _ _ _ b, hi => fun k hk ↦ AdmitL.mono h _ off b (hi k hk)
  | env, off, .ite _p x y, hi =>
      ⟨fun hp ↦ AdmitL.mono h env off x (hi.1 hp), fun hp ↦ AdmitL.mono h env off y (hi.2 hp)⟩
  | env, off, .cond _s b, hi => ⟨hi.1, hi.2.1, AdmitL.mono h env off b hi.2.2⟩
  | env, off, .condPar _ _ _ _ b, hi => ⟨hi.1, hi.2.1, hi.2.2.1, AdmitL.mono h env off b hi.2.2.2⟩
  | env, off, .call g as m, hi => h g as m env off hi

/-- Admission of a list is monotone in the call rule. -/
theorem AdmitL.mono {admC admC' : String → List GExpr → MapExpr → VarEnv → Nat → Prop}
    (h : ∀ g as m env off, admC g as m env off → admC' g as m env off) :
    ∀ (env : VarEnv) (off : Nat) (is : List (Item Run)), AdmitL admC admS D ae env off is →
      AdmitL admC' admS D ae env off is
  | _, _, [], _ => trivial
  | env, off, i :: is, hi => ⟨AdmitI.mono h env off i hi.1, AdmitL.mono h env off is hi.2⟩
end

/-- **Contracts admit calls**: a call site meeting its callee's contract below rank `n` is
admitted to call depth `n`. -/
theorem callK_admit (hlib : LibK gs admS D ae K) :
    ∀ n g as m env off, CallK gs ae K n g as m env off → AdmitCall gs admS D ae n g as m env off
  | 0, _, _, _, _, _, ⟨_, _, _, _, _, _, hrank⟩ => absurd hrank (Nat.not_lt_zero _)
  | n + 1, g, as, m, env, off, ⟨d, hd, hrev, har, hm, hpre, hrank⟩ => by
      refine ⟨d, hd, hrev, har, Or.inl ⟨hm, fun R hR ↦ ?_⟩⟩
      have hle : (K g).rank (calleeEnv ae d as env) ≤ n := by omega
      exact AdmitL.mono (fun g' as' m' env' off' hc ↦
          callK_admit hlib n g' as' m' env' off' (hc.mono hle))
        (calleeEnv ae d as env) off R (hlib g d hd R hR _ off hpre)

/-- **A body admitted against the contracts is admitted**, to every call depth `n` above the
ranks of its call sites. -/
theorem admit_of_contracts (hlib : LibK gs admS D ae K) (n : Nat) (env : VarEnv) (off : Nat)
    (R : List (Item Run)) (h : AdmitL (CallK gs ae K n) admS D ae env off R) :
    AdmitL (AdmitCall gs admS D ae n) admS D ae env off R :=
  AdmitL.mono (fun g as m env off hc ↦ callK_admit hlib n g as m env off hc) env off R h

/-- `LibK` from a per-gadget statement over the library's members. -/
theorem libK_of_mem (h : ∀ d ∈ gs, ∀ R, dict d.body = some R → ∀ env off,
      (K d.name).pre env off → AdmitL (CallK gs ae K ((K d.name).rank env)) admS D ae env off R) :
    LibK gs admS D ae K := by
  intro g d hd R hR env off hpre
  have hmem : d ∈ gs := List.mem_of_find?_eq_some hd
  have hname : d.name = g := by
    have := List.find?_some hd
    simpa using! this
  subst hname
  exact h d hmem R hR env off hpre

/-! ## Arithmetic the admission proofs share

Facts the papers' admission obligations use beyond linear arithmetic: powers of two, the release
offset of a phase-product table, runway positions and pieces, block steps and parities. -/

theorem two_pow_lt {i k : Nat} (h : i < k) : 2 ^ i < 2 ^ k :=
  Nat.pow_lt_pow_right (by norm_num) h

/-- `(2^i − 1)·2^(k−i) = 2^k − 2^(k−i)` for `i ≤ k`. -/
theorem release_offset {i k : Nat} (h : i ≤ k) :
    (2 ^ i - 1) * 2 ^ (k - i) = 2 ^ k - 2 ^ (k - i) := by
  have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add]; congr 1; omega
  rw [hk, Nat.sub_mul, one_mul]

/-- `2^(k−i) = 2·2^(k−1−i)` for `i < k`. -/
theorem half_pow {i k : Nat} (h : i < k) : 2 ^ (k - i) = 2 * 2 ^ (k - 1 - i) := by
  rw [← pow_succ']
  congr 1
  omega

theorem rev_lt {j W : Nat} (h : j < W) : W - 1 - j < W := by omega

/-- A runway position below `W ≤ bits = gSep` is the piece's base plus its index. -/
theorem runway_pos {rb L g b W j : Nat} (hg : g = b) (hW : W ≤ b) (hj : j < W) :
    rb + L + (L + 1) * (j / g) + j % g = rb + L + j := by
  subst hg
  rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), mul_zero, add_zero]

/-- One runway piece when `gSep = bits`. -/
theorem pieces_one {b g : Nat} (hg : g = b) (hb : 0 < b) : (b + g - 1) / g = 1 := by
  subst hg
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem mul_step {k n : Nat} (s : Nat) (h : k < n) : k * s + s ≤ n * s := by
  have := Nat.mul_le_mul_right s (show k + 1 ≤ n by omega)
  rw [Nat.succ_mul] at this
  exact this

theorem par_cases (a : Nat) : (a % 2 = 0 ∧ (a + 1) % 2 = 1) ∨ (a % 2 = 1 ∧ (a + 1) % 2 = 0) := by
  omega

/-! ## A proof helper -/

open Lean Meta Elab Tactic in
/-- The exponents `x` of the powers `2 ^ x` in a term. -/
partial def collectPow2 (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := match e.getAppFnArgs with
    | (``HPow.hPow, #[_, _, _, _, b, x]) => if b.nat? == some 2 then acc.push x else acc
    | _ => acc
  match e with
  | .app f a => collectPow2 a (collectPow2 f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectPow2 b (collectPow2 t acc)
  | .letE _ t v b _ => collectPow2 b (collectPow2 v (collectPow2 t acc))
  | .mdata _ b => collectPow2 b acc
  | .proj _ _ b => collectPow2 b acc
  | _ => acc

open Lean Meta Elab Tactic in
/-- Record `0 < 2 ^ x` for every power of two in the goal and the hypotheses: `omega` treats a
power as an atom and does not know it is positive. -/
elab "pow_pos" : tactic => withMainContext do
  let mut exprs : Array Expr := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      exprs := exprs.push (← instantiateMVars d.type)
  let mut xs : Array Expr := #[]
  for e in exprs do
    xs := collectPow2 e xs
  let mut g ← getMainGoal
  let mut seen : Array Expr := #[]
  for x in xs do
    unless x.hasLooseBVars || seen.contains x do
      seen := seen.push x
      let pf ← mkAppM ``Nat.two_pow_pos #[x]
      let (_, g') ← g.note `hpow pf
      g := g'
  replaceMainGoal [g]

#verify_clean callK_admit
#verify_clean admit_of_contracts
#verify_clean libK_of_mem
#verify_clean two_pow_lt
#verify_clean release_offset
#verify_clean half_pow
#verify_clean rev_lt
#verify_clean runway_pos
#verify_clean pieces_one
#verify_clean mul_step
#verify_clean par_cases

end FormalRV.Descent.Passes
