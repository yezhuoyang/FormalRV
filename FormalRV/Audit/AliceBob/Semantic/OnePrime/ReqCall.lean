import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqNum
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Requires.OnePrimeCallReq

/-!
# Call `requires` of the `abOnePrime` unit: the first loop

This module derives the first loop's `requires` at its call context from the unit's own `requires`
(`req1`): the call's layout clauses as numbers, and the call's table law as the unit's law at the call's
arguments. It follows Gidney2025's `OnePrimeCallReq`, whose tools it uses as they are: the clause
selector `conj` with `holds_conj`, the value-tree tactic `valn`, the table offset `offE`, and the call
context `ctx1` with the call values `w1v`.

The call is `gOnePrime`'s first call, with the same arguments, and the unit's table law is clause 50 of
its `requires` as in `gOnePrime`'s. The statement is Gidney2025's `req1` with this unit's row and `ABNum`
in the hypotheses; neither of the two bounds that `ABNum` weakens enters.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open ResourceProof (gDefs gL1Req)
open HoareLoop4LawNumeric (bind_values)
open HoareLoop1LookupContract (recordStride)
open Subst

/-- the first loop's `requires` at its call context, from the unit's -/
theorem req1 (FL : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (N : ABNum v) (hr : SProp'.holds gDefs FL c abrow.requires) (α : ℕ → ℂ) :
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

#verify_clean req1

end FormalRV.Audit.AliceBob.Semantic.OnePrime
