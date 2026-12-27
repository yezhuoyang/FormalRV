import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeChain
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Requires.OnePrimeSubst

/-!
# Call `requires` of the framed `gOnePrime` unit: shared tools and the first loop

This module derives the `requires` of the unit's calls from the unit's own `requires`: each call's layout
clauses as numbers, and each call's table law as the unit's law at the call's arguments. It provides the
shared conjunction and lookup tools (`conj`, `holds_conj`, `lookup_some`), the unit table offset `offE`, the
first loop's call context `ctx1`, and the first loop's `requires` at that context (`req1`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gL1Req)
open HoareLoop4LawNumeric (bind_values)
open HoareLoop1LookupContract (recordStride)
open Subst

/-- the `n`-th clause of a conjunction -/
def conj : Nat → SProp' → SProp'
  | 0, .and l _ => l
  | n + 1, .and _ r => conj n r
  | _, p => p

theorem holds_conj (de : DefEnv) (F : Nat) (c : Ctx) :
    ∀ (n : Nat) (P : SProp'), SProp'.holds de F c P → SProp'.holds de F c (conj n P) := by
  intro n
  induction n with
  | zero => intro P h; cases P <;> first | exact h.1 | exact h
  | succ n ih => intro P h; cases P <;> first | exact ih _ h.2 | exact h

theorem lookup_some (σ : List (String × SExpr)) (x : String) (t : SExpr)
    (h : List.lookup x σ = some t) : (x, t) ∈ σ := by
  induction σ with
  | nil => simp [List.lookup] at h
  | cons p σ ih =>
      obtain ⟨k, b⟩ := p
      by_cases hk : x = k
      · subst hk
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
        subst h; exact List.mem_cons_self
      · have hb : (x == k) = false := by simpa using! hk
        simp only [List.lookup, hb] at h
        exact List.mem_cons_of_mem _ (ih h)

theorem lookup_keys (σ : List (String × SExpr)) (S : List String)
    (hS : ∀ p ∈ σ, p.1 ∈ S) : ∀ x t, List.lookup x σ = some t → x ∈ S :=
  fun x t h => hS _ (lookup_some σ x t h)

/-- the value tree of a numeric clause: leaves off `S` read from `hv`, the rest from `hw` -/
macro "valn " hv:term "," hw:term : tactic => `(tactic| repeat' (first
  | exact evalF_lit_any _ _ _ _
  | exact valN_var _ _ _ _ _ ($hv _ (by decide))
  | exact valN_var _ _ _ _ _ ($hw _)
  | apply evalF_add_nat
  | apply evalF_mul_nat
  | apply valN_sub
  | apply valN_pow
  | apply valN_fdiv
  | apply valN_mod))

/-- a unit table offset `i·primeStride + off` -/
def offE (off : String) : SExpr := .add (.mul (.var "i") (.var "primeStride")) (.var off)

theorem offE_value (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (off : String)
    (hi : c.lookupVar "i" = (v "i" : ℂ)) (hp : c.lookupVar "primeStride" = (v "primeStride" : ℂ))
    (ho : c.lookupVar off = (v off : ℂ)) :
    SExpr.evalF de F c (offE off) = ((v "i" * v "primeStride" + v off : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hi)
    (valN_var _ _ _ _ _ hp)) (valN_var _ _ _ _ _ ho)

/-! ### The first loop -/

/-- the first loop's call context: the unit's, with the call's table offset bound -/
def ctx1 (c : Ctx) (v : String → Nat) : Ctx := c.withVar "tOff" (w1v v "tOff" : ℂ)

theorem ctx1_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    ∀ s, (ctx1 c v).lookupVar s = (w1v v s : ℂ) :=
  bind_values c v hv "tOff" _

theorem w1v_ne (v : String → Nat) (s : String) (h : s ∉ ["tOff"]) : w1v v s = v s := by
  simp only [w1v, Symbolic.Env.update]; rw [ite_eq_right (by simpa using! h)]

/-- the first loop's `requires` at its call context, from the unit's -/
theorem req1 (FL : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (N : OPNum v) (hr : SProp'.holds gDefs FL c oprow.requires) (α : ℕ → ℂ) :
    SProp'.holds gDefs FL (HoareLoop1Contract.ampCtx (ctx1 c v) (w1v v) α) gL1Req.requires := by
  set c1 := HoareLoop1Contract.ampCtx (ctx1 c v) (w1v v) α with hc1
  have hw : ∀ s, c1.lookupVar s = (w1v v s : ℂ) :=
    HoareLoop1Contract.ampCtx_values _ _ (ctx1_values c v hv) α
  have hvv : ∀ s, s ∉ ["tOff"] → c1.lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, w1v_ne v s hs]
  have hlaw : SProp'.holds gDefs FL c1 (conj 11 gL1Req.requires) := by
    refine transport gDefs ["tOff"] ["tOff", "i", "primeStride", "offL1"]
      [("tOff", offE "offL1")] FL v (w1v v) (by decide) (by decide)
      (lookup_keys _ _ (by decide)) ?_ _ (by decide) c1 c ?_ (fun s _ _ => hv s) ?_ ?_
    · intro c2 h2 x t hx
      obtain ⟨rfl, rfl⟩ : x = "tOff" ∧ t = offE "offL1" := by simpa using! lookup_some _ _ _ hx
      exact offE_value _ _ _ _ _ (h2 _ (by decide) (by decide)) (h2 _ (by decide) (by decide))
        (h2 _ (by decide) (by decide))
    · exact Ag.of_values _ _ _ _ _ hw hv (fun s hs => w1v_ne v s hs) rfl rfl
    · intro s hs; exact hw s
    · exact holds_conj _ _ _ 50 _ hr
  have g := N.geo
  have := N.D2; have := N.W1pos; have := N.w1two; have := N.mW1; have := N.W1m
  have := N.addr_pp1; have := N.pp_top1
  have := g.exp_dlog; have := g.dlog_acc; have := g.acc_res; have := g.res_help
  have := g.help_addr; have := g.top_dim; have := g.top_cb; have := g.recTop_dim
  have := g.rb_top; have hb := one_prime_band v g; have hrb := rb_ge' v g
  have hst : recordStride v = 2 ^ v "w1" - v "w1" + 2 * v "D" - 2 := rfl
  have : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hpw : v "W1" * recordStride v ≤ pW v := by unfold pW; omega
  unfold ResourceProof.gL1Req
  simp only [SProp'.holds]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlaw⟩
  · apply holds_lt <;> valn hvv, hw
    all_goals omega
  · apply holds_le <;> valn hvv, hw
    all_goals omega
  · apply holds_le <;> valn hvv, hw
    all_goals omega
  · apply holds_lt <;> valn hvv, hw
    all_goals omega
  · apply holds_eq <;> valn hvv, hw
    all_goals rfl
  · apply holds_le <;> valn hvv, hw
    all_goals omega
  · apply holds_le <;> valn hvv, hw
    all_goals omega
  · apply holds_le <;> valn hvv, hw
    all_goals omega
  · apply holds_le <;> valn hvv, hw
    all_goals omega
  · apply holds_le <;> valn hvv, hw
    all_goals first | omega | (rw [← hst]; omega)
  · apply holds_le <;> valn hvv, hw
    all_goals omega

end FormalRV.Audit.Gidney2025.OnePrimeFramed
