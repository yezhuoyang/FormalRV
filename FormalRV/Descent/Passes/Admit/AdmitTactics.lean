import FormalRV.Descent.Passes.Admit.AdmitContractIntro
import FormalRV.Descent.Passes.Admit.AdmitSimp

/-!
# Proof tactics for admission contracts

A program is admitted gadget by gadget: each gadget meets its contract when its body is admitted
under its precondition and every call in it meets the callee's contract. The tactics here carry out
the steps of that proof for any library and contract table:

* `gadget_intro` unfolds a gadget to its obligations;
* `obl_split` splits the obligations, and `obl` closes the arithmetic among them as well, leaving
  the call sites;
* `callk` discharges a call site by the callee's contract;
* `leaf_ok` closes a run of gates and measurements;
* `auto_adm` is `obl`, then `callk` and `obl` on what is left.

They are scoped to the namespace `Admission`, with the two words every contract uses: `val`, the
value of a name in an environment, and `Disj`, two disjoint wire intervals.

An audit tags its table and preconditions with `admission` and its library with
`admission_library` (`AdmitSimp`). `obl_arith` closes one arithmetic goal; a program whose
arithmetic needs more adds a case to it with `macro_rules`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.QParam.GateLang
open FormalRV.QParamPPM

attribute [admission] FormalRV.Core.Symbolic.ScalarEnv.get_varEnv

variable {gs : GadgetEnv} {D : Nat} {ae : ArrEnv} {K : String → Contract}

/-- **A gadget meets its contract**, with every call identity-placed: its body is admitted under its
precondition, every call in it discharged by the callee's contract below the gadget's rank. -/
def GadgetK (gs : GadgetEnv) (admS : Circ → VarEnv → Nat → Prop) (D : Nat) (ae : ArrEnv)
    (K : String → Contract) (g : String) : Prop :=
  ∀ d, gs.find g = some d → ∀ R, dict d.body = some R → ∀ env off, (K g).pre env off →
    AdmitL (CallK gs ae K ((K g).rank env)) admS D ae env off R

/-- **A call site from the callee's formals**, identity-placed at offset `0`: the precondition and
the rank read at the callee's environment, each formal bound to its evaluated argument. -/
theorem callK_intro {g : String} (ps : List String)
    (hps : ∀ d, gs.find g = some d → d.params = ps) (hex : ∃ d, gs.find g = some d)
    (hrev : isRev g = false) {as : List GExpr} (hlen : ps.length = as.length) {r : Nat}
    {env : VarEnv} (hpre : (K g).pre (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) 0)
    (hr : (K g).rank (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) < r) :
    CallK gs ae K r g as (.gen (.var "#i")) env 0 := by
  obtain ⟨d, hd⟩ := hex
  have hp := hps d hd
  refine ⟨d, hd, hrev, by rw [hp, hlen], rfl, ?_, ?_⟩
  · simpa only [calleeEnv, hp] using hpre
  · simpa only [calleeEnv, hp] using hr

namespace Admission

/-- The value a name has in an environment. -/
abbrev val (env : VarEnv) (x : String) : Nat := FormalRV.Core.Symbolic.ScalarEnv.get env x

/-- Two wire intervals `[a, a + n)` and `[b, b + m)` are disjoint. -/
def Disj (a n b m : Nat) : Prop := a + n ≤ b ∨ b + m ≤ a

attribute [admission] val Disj

set_option hygiene false in
/-- Unfold a gadget: find it in the library, compute its IR, and read its precondition. The names
`env`, `off` and `hpre` are those the proof goes on with. -/
scoped macro "gadget_intro" : tactic => `(tactic| (
  intro d hd R hR env off hpre
  simp only [admission_library, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  simp [dict, fuse, MapExpr.idM, idxVar] at hR
  subst hR
  simp only [admission] at hpre ⊢))

set_option hygiene false in
/-- The value of a name in the gadget's environment `env`, as `simp` leaves it. -/
scoped macro "lk " s:str : term =>
  `((Option.map (fun x => x.2) (List.find? (fun p => p.1 == $s) env)).getD 0)

/-- Discharge a call site by the callee's contract, the callee's formals computed by evaluation. Its
precondition and its rank are left, unfolded. -/
scoped macro "callk" : tactic => `(tactic| (
  first
    | refine callK_intro _ (params_of_find rfl) ⟨_, rfl⟩ (by decide) rfl ?_ ?_
    | refine callKP_id _ (params_of_find rfl) ⟨_, rfl⟩ (by decide) rfl rfl ?_ ?_
    | refine callKP_shift _ (params_of_find rfl) ⟨_, rfl⟩ (by decide) rfl rfl ?_ ?_
  all_goals simp only [admission, admission_call, List.map, List.zip, List.zipWith,
    List.cons_append, List.nil_append, List.find?, nexpr_eval]
  all_goals try simp))

/-- Close one arithmetic goal of an admission proof: `omega`, with every power of two known
positive. A program adds a case to it with `macro_rules`. -/
syntax (name := oblArith) "obl_arith" : tactic

macro_rules
  | `(tactic| obl_arith) => `(tactic| (pow_pos; omega))

/-- Split the obligations of a gadget: conjunctions, binders, a `decide p = true` by `p`, and leaf
runs by the run and backend checks. -/
scoped macro "obl_split" : tactic => `(tactic| (
  repeat' (first
    | (refine Or.inl ⟨?_, by decide⟩)
    | apply And.intro
    | apply decide_eq_true
    | intro)))

/-- Split the obligations of a gadget and close the arithmetic by `obl_arith`. The call sites are
left open. -/
scoped macro "obl" : tactic => `(tactic| (obl_split; all_goals (try obl_arith)))

/-- A leaf run passes the run and backend checks: arithmetic, then the backend by evaluation. -/
scoped macro "leaf_ok" : tactic => `(tactic| (
  refine Or.inl ⟨?_, by decide⟩
  repeat' apply And.intro
  all_goals obl_arith))

/-- `obl`, then every remaining call site by its callee's contract. -/
scoped macro "auto_adm" : tactic => `(tactic| (obl; all_goals (try (callk; all_goals obl))))

end Admission

#verify_clean callK_intro

end FormalRV.Descent.Passes
