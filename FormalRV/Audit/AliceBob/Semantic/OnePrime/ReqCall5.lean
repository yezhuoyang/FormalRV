import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqCall3
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Requires.OnePrimeCallReq5

/-!
# Call `requires` of the reverse third loop at every reading

This module derives the reverse third loop's `requires` at its call context `ctx5` and at every reading
from the `abOnePrime` unit's `requires` (`req5`). It follows Gidney2025's `OnePrimeCallReq5`, whose call
context `ctx5`, call values `w5v`, integer-value lemmas (`valZ_mul`, `holds_leZ`) and tactic `valz` it
uses as they are. One clause subtracts past zero at `W3a = 2`, so it is read over `ℤ`.

The call is `gOnePrime`'s fifth call, with the same arguments on the same record band, and the unit's
four value and table clauses it reads are clauses 27, 51, 54 and 55 of its `requires` as in
`gOnePrime`'s. The statement is Gidney2025's `req5` with this unit's row and `ABNum` in the hypotheses.
The record band of the call starts after the fourth loop's, whose width does not depend on `ell`;
neither of the two bounds that `ABNum` weakens enters.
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
open ResourceProof (gDefs)
open HoareLoop4LawNumeric (bind_values)
open HoareUnloop3Coherent (draftTop)
open Subst

/-- the reverse third loop's `requires` at its call context, at every reading -/
theorem req5 (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (TB : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c) (N : ABNum v)
    (hr : SProp'.holds gDefs FL c abrow.requires) (m : Nat) (α : ℕ → ℂ) :
    SProp'.holds HoareUnloop3Coherent.l3Defs FL
      (ampC ((ctx5 TB c v).withVar "rec" (m : ℂ)) α) draftTop.requires := by
  show SProp'.holds gDefs FL _ draftTop.requires
  set c5 := ampC ((ctx5 TB c v).withVar "rec" (m : ℂ)) α with hc5
  have hw : ∀ s, c5.lookupVar s = (Symbolic.Env.update (w5v TB v) "rec" m s : ℂ) :=
    bind_values _ _ (ctx5_values TB c v hv) "rec" m
  have hne (s : String)
      (hs : s ∉ ["modulus", "tOff", "ventC", "ventA", "recBase", "cb", "rec"]) :
      Symbolic.Env.update (w5v TB v) "rec" m s = v s := by
    have h' : s ≠ "rec" := fun e => hs (by simp [e])
    simp only [Symbolic.Env.update, ite_eq_right h']
    exact w5v_ne TB v s (fun hm => hs (by simp at hm ⊢; tauto))
  have hvv : ∀ s, s ∉ ["modulus", "tOff", "ventC", "ventA", "recBase", "cb", "rec"] →
      c5.lookupVar s = (v s : ℂ) := fun s hs => by rw [hw, hne s hs]
  have hpA : SExpr.evalF gDefs FL c5 (.app "pAt" [.var "i"]) = ((TB.pr (v "i") : Nat) : ℂ) :=
    pAt_at c TB v hv FL hFL c5 (hvv "i" (by decide)) hT
  have hlaw (n k : Nat) (hm : sbP [("tOff", offE "offL3b"), ("ventC", offE "offL3c"),
      ("modulus", .app "pAt" [.var "i"])] (conj n draftTop.requires) = conj k abrow.requires)
      (hok : okP gDefs ["modulus", "tOff", "ventC", "ventA", "recBase", "cb", "rec"]
        ["modulus", "tOff", "ventC", "ventA", "recBase", "cb", "rec", "i", "primeStride",
          "offL3b", "offL3c"]
        [("tOff", offE "offL3b"), ("ventC", offE "offL3c"), ("modulus", .app "pAt" [.var "i"])]
        (conj n draftTop.requires) = true) :
      SProp'.holds gDefs FL c5 (conj n draftTop.requires) := by
    refine transportA gDefs ["modulus", "tOff", "ventC", "ventA", "recBase", "cb", "rec"]
      ["modulus", "tOff", "ventC", "ventA", "recBase", "cb", "rec", "i", "primeStride",
        "offL3b", "offL3c"]
      [("tOff", offE "offL3b"), ("ventC", offE "offL3c"), ("modulus", .app "pAt" [.var "i"])]
      FL v (Symbolic.Env.update (w5v TB v) "rec" m) (by decide) (by decide)
      (lookup_keys _ _ (by decide)) _ hok c5 c ?_ ?_ (fun s _ _ => hv s) ?_ ?_
    · intro c2 ha2 h2 x t hx
      have hmem := lookup_some _ _ _ hx
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact offE_value _ _ _ _ _ (h2 _ (by decide) (by decide))
          (h2 _ (by decide) (by decide)) (h2 _ (by decide) (by decide))
      · exact offE_value _ _ _ _ _ (h2 _ (by decide) (by decide))
          (h2 _ (by decide) (by decide)) (h2 _ (by decide) (by decide))
      · exact pAt_at c TB v hv FL hFL c2 (h2 _ (by decide) (by decide))
          (at_of_arrs hT ha2)
    · exact Ag.of_values _ _ _ _ _ hw hv (fun s hs => hne s hs) rfl rfl
    · intro s _; exact hw s
    · rw [hm]; exact holds_conj _ _ _ k _ hr
  have hl22 := hlaw 22 27 rfl (by decide)
  have hl23 := hlaw 23 51 rfl (by decide)
  have hl24 := hlaw 24 54 rfl (by decide)
  have hl25 := hlaw 25 55 rfl (by decide)
  obtain ⟨hp, -, hpl⟩ := op_p FL hFL c TB v hv hT hr
  have g := N.geo
  have := N.W3a2; have := N.ell2; have := N.w3pos; have := N.ellW3; have := N.w3D
  have := N.resW; have := N.addr_pp3; have := N.pp_top3
  have := g.dlog_acc; have := g.acc_res; have := g.res_help; have := g.help_addr
  have := g.top_dim; have := g.top_cb; have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hrb := rb_ge' v g
  have hc := cb6_end v
  have hW3b : 0 < v "W3b" := by
    have e := N.ellW3
    rcases Nat.eq_zero_or_pos (v "W3b") with h | h
    · rw [h, zero_mul] at e; omega
    · exact h
  have : v "cb" ≤ cb5 v := by unfold cb5 cb4 cb3 cb2; omega
  have : cb5 v + u3W v ≤ v "cb" + pW v := by unfold pW cb5 cb4 cb3 cb2; omega
  have : 2 * v "w3" < 2 ^ (2 * v "w3") := Nat.lt_two_pow_self
  have : v "w3" < 2 ^ v "w3" := Nat.lt_two_pow_self
  have : v "w4" < 2 ^ v "w4" := Nat.lt_two_pow_self
  have : v "w4" / 2 < 2 ^ (v "w4" / 2) := Nat.lt_two_pow_self
  have : v "w4" - v "w4" / 2 < 2 ^ (v "w4" - v "w4" / 2) := Nat.lt_two_pow_self
  have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
  have e1 : Symbolic.Env.update (w5v TB v) "rec" m "cb" = cb5 v := rfl
  have e2 : Symbolic.Env.update (w5v TB v) "rec" m "recBase" = rb v := rfl
  have e3 : Symbolic.Env.update (w5v TB v) "rec" m "modulus" = TB.pr (v "i") := rfl
  have h5 : cb5 v = v "cb" + v "W1" * HoareLoop1LookupContract.recordStride v + l2W v +
      HoareLoop3Coherent.spanN v + HoareUnloop3RecordSource.fourthWidth v := by
    unfold cb5 cb4 cb3 cb2; omega
  -- the clause read over `ℤ`
  have hZ : SProp'.holds gDefs FL c5 (conj 17 draftTop.requires) := by
    have hN : v "top" + (v "W3a" - 2) * (v "W3b" * (2 ^ (2 * v "w3") - 2 * v "w3" +
        3 * v "ell") + v "ell" + 1) + 2 * v "ell" + 2 + HoareUnloop3RecordSource.fourthWidth v ≤
        cb5 v + (v "W3b" * (2 ^ (2 * v "w3") - 2 * v "w3" + 3 * v "ell") + v "ell" + 1) := by
      rw [h5]; unfold HoareLoop3Coherent.spanN; omega
    unfold HoareUnloop3RecordSource.fourthWidth at hN
    have s1 : 2 ≤ v "W3a" := N.W3a2
    have s2 : 2 * v "w3" ≤ 2 ^ (2 * v "w3") := by omega
    have s3 : v "w4" ≤ 2 ^ v "w4" := by omega
    have s4 : v "w4" ≤ 2 * (2 ^ v "w4" - v "w4") + 5 * v "f" + 2 ^ (v "w4" / 2) +
        2 ^ (v "w4" - v "w4" / 2) := by omega
    zify [s1, s2, s3, s4] at hN
    unfold HoareUnloop3Coherent.draftTop
    simp only [conj]
    apply holds_leZ <;> valz hvv, hw
    all_goals first
      | (simp only [e1]; push_cast at hN ⊢; linarith only [hN])
      | omega
  unfold HoareUnloop3Coherent.draftTop at hZ hl22 hl23 hl24 hl25 ⊢
  simp only [conj] at hZ hl22 hl23 hl24 hl25
  simp only [SProp'.holds]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hZ, ?_, ?_, ?_,
    ?_, hl22, hl23, hl24, hl25, ?_⟩
  all_goals first
    | (apply holds_le <;> valnx hvv, hw, hpA
       all_goals first | omega | (simp only [e1, e2, e3, HoareLoop3Coherent.spanN,
         HoareUnloop3RecordSource.fourthWidth, u3W] at *; omega))
    | (apply holds_lt <;> valnx hvv, hw, hpA
       all_goals omega)
    | (apply holds_eq <;> valnx hvv, hw, hpA
       all_goals rfl)

#verify_clean req5

end FormalRV.Audit.AliceBob.Semantic.OnePrime
