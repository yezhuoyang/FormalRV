import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqCall
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Requires.OnePrimeCallReq2

/-!
# Call `requires` of the reduction and of its inverse

This module derives the `requires` of `abReduce` and of `abUnreduce` at their call contexts from the
`abOnePrime` unit's `requires`: `req2` for the reduction and `req6` for its inverse, with the facts on the
unit's prime and truncated modulus that the calls use (`op_p`, `op_mpos`, `op_trunc`, `op_trunc_pos`). It
follows Gidney2025's `OnePrimeCallReq2`.

The parsed rows of `abReduce` and `abUnreduce` have the `requires` of `gLoop2` and `gUnloop2`
(`Reduce.row_is_gLoop2`, `Unreduce.row_fields`), and `abOnePrime` calls them with the arguments and
on the record bands of `gOnePrime`'s second and sixth calls. The statements are therefore Gidney2025's
`req2` and `req6`, on its rows `HoareLoop2Coherent.loopRow` and `HoareUnloop2Coherent.loopRow`, its call
context `ctx2` and its record bases `cb2` and `cb6`, with this unit's row and `ABNum` in the hypotheses.
Neither of the two bounds that `ABNum` weakens enters.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

/-! ### The unit's prime and truncated modulus -/

/-- the unit's prime: at least two, its order below `2^cl`, itself at most `2^ell` -/
theorem op_p (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (TB : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs FL c abrow.requires) :
    2 ≤ TB.pr (v "i") ∧ TB.pr (v "i") - 1 < 2 ^ v "cl" ∧ TB.pr (v "i") ≤ 2 ^ v "ell" := by
  have hpa := pAt_at c TB v hv FL hFL c (hv "i") hT
  have h2 : 2 ≤ TB.pr (v "i") :=
    le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) hpa (holds_conj _ _ _ 0 _ hr)
  refine ⟨h2, ?_, ?_⟩
  · exact lt_of_holds _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hpa (evalF_lit_any _ _ _ _) (by omega))
      (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "cl")))
      (holds_conj _ _ _ 1 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ hpa
      (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "ell")))
      (holds_conj _ _ _ 2 _ hr)

/-- the unit's truncated modulus is positive: the row's last clause `1 ≤ Mtrunc(modN, shT)` -/
theorem op_mpos (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hr : SProp'.holds gDefs FL c abrow.requires) :
    1 ≤ v "modN" / 2 ^ v "shT" :=
  le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 1) (mtrunc_at FL hFL c v hv c (hv "modN") (hv "shT"))
    (holds_conj _ _ _ 56 _ hr)

/-- the unit's accumulator modulus is at least the truncated modulus: the row's clause
`Mtrunc(modN, shT) ≤ trunc` -/
theorem op_trunc (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hr : SProp'.holds gDefs FL c abrow.requires) :
    v "modN" / 2 ^ v "shT" ≤ v "trunc" :=
  le_of_holds _ _ _ _ _ _ _ (mtrunc_at FL hFL c v hv c (hv "modN") (hv "shT"))
    (valN_var _ _ _ _ _ (hv "trunc")) (holds_conj _ _ _ 25 _ hr)

/-- the unit's accumulator modulus is positive -/
theorem op_trunc_pos (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hr : SProp'.holds gDefs FL c abrow.requires) :
    0 < v "trunc" :=
  lt_of_lt_of_le (op_mpos FL hFL c v hv hr) (op_trunc FL hFL c v hv hr)

/-! ### The reduction and its inverse -/

/-- the reduction's `requires` at its call context -/
theorem req2 (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (TB : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c) (N : ABNum v)
    (hr : SProp'.holds gDefs FL c abrow.requires) (α : ℕ → ℂ) :
    SProp'.holds gDefs FL (ampC (ctx2 TB c v (cb2 v)) α)
      HoareLoop2Coherent.loopRow.requires := by
  have hw : ∀ s, (ampC (ctx2 TB c v (cb2 v)) α).lookupVar s = (w2v TB v (cb2 v) s : ℂ) :=
    ctx2_values TB c v hv _
  have hvv : ∀ s, s ∉ ["modulus", "cb"] →
      (ampC (ctx2 TB c v (cb2 v)) α).lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, w2v_ne TB v _ s hs]
  obtain ⟨hp, hpc, -⟩ := op_p FL hFL c TB v hv hT hr
  have g := N.geo
  have := g.cl2; have := g.clD; have := g.dlog_acc; have := g.acc_res; have := g.res_help
  have := g.help_addr; have := g.addr_top; have := g.top_dim; have := g.top_cb
  have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hrb := rb_ge' v g
  have hc := cb6_end v
  have h3 : cb2 v + l2W v = cb3 v := rfl
  have : cb3 v ≤ cb6 v := by unfold cb6 cb5 cb4; omega
  have : v "cb" ≤ cb2 v := by unfold cb2; omega
  unfold HoareLoop2Coherent.loopRow
  simp only [SProp'.holds]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (apply holds_le <;> valn hvv, hw
       all_goals first | omega | (simp only [w2v_cb, l2W] at *; omega))
    | (apply holds_lt <;> valn hvv, hw
       all_goals first | omega | (simp only [w2v_md, l2W] at *; omega))

/-- the inverse reduction's `requires` at its call context -/
theorem req6 (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (TB : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c) (N : ABNum v)
    (hr : SProp'.holds gDefs FL c abrow.requires) (α : ℕ → ℂ) :
    SProp'.holds gDefs FL (ampC (ctx2 TB c v (cb6 v)) α)
      HoareUnloop2Coherent.loopRow.requires := by
  have hw : ∀ s, (ampC (ctx2 TB c v (cb6 v)) α).lookupVar s = (w2v TB v (cb6 v) s : ℂ) :=
    ctx2_values TB c v hv _
  have hvv : ∀ s, s ∉ ["modulus", "cb"] →
      (ampC (ctx2 TB c v (cb6 v)) α).lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, w2v_ne TB v _ s hs]
  obtain ⟨hp, hpc, -⟩ := op_p FL hFL c TB v hv hT hr
  have g := N.geo
  have := g.cl2; have := g.clD; have := g.dlog_acc; have := g.acc_res; have := g.res_help
  have := g.help_addr; have := g.addr_top; have := g.top_dim; have := g.top_cb
  have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hrb := rb_ge' v g
  have hc := cb6_end v
  have : v "cb" ≤ cb6 v := by unfold cb6 cb5 cb4 cb3 cb2; omega
  unfold HoareUnloop2Coherent.loopRow
  simp only [SProp'.holds]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (apply holds_le <;> valn hvv, hw
       all_goals first | omega | (simp only [w2v_cb, l2W] at *; omega))
    | (apply holds_lt <;> valn hvv, hw
       all_goals first | omega | (simp only [w2v_md, l2W] at *; omega))

#verify_clean op_p
#verify_clean op_trunc_pos
#verify_clean req2
#verify_clean req6

end FormalRV.Audit.AliceBob.Semantic.OnePrime
