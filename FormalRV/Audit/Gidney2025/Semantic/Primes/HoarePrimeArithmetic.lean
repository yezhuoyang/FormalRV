import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.OnePrime
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ReduceModChar
import FormalRV.Verifier.ProofGate

/-!
# The prime and generator tables as the source reads them

This module reads the prime and generator tables `Pmod`, `Gpr` as the source reads them (`pAt`, `gpAt`;
`gpAt_app_value`), interprets the source's modular power (`powMod_app_value`), and states the Fermat clause
at an index (`source_prime_unit_power`). `gpAtN`, `prime_table_facts`, `prime_unit_power` and
`generator_order` are facts of one instance, the six-prime table with `N = 765770679491`, kept as data for
the witnesses built at that instance.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoarePrimeArithmetic
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof

def gpAtN (i : Nat) : Nat :=
  if i % 6 = 0 then 2 else if i % 6 = 1 then 3 else if i % 6 = 2 then 10
  else if i % 6 = 3 then 6 else if i % 6 = 4 then 2 else 2

theorem prime_table_facts (i : Nat) : (pAtN i).Prime ∧ (gpAtN i).Coprime (pAtN i) := by
  have hm := Nat.mod_lt i (by decide : 0 < 6)
  generalize he : i % 6 = k at hm
  interval_cases k <;> norm_num [pAtN, gpAtN, he]

theorem prime_unit_power (i : Nat) : (gpAtN i) ^ (pAtN i - 1) % pAtN i = 1 := by
  have hp := prime_table_facts i
  have h := Nat.ModEq.pow_card_sub_one_eq_one hp.1 hp.2
  exact (show (gpAtN i) ^ (pAtN i - 1) % pAtN i = 1 % pAtN i from h).trans
    (Nat.mod_eq_of_lt hp.1.one_lt)

/-- `gpAt(i)` reads the generator table `Gpr` of the context. -/
theorem gpAt_app_value (F : Nat) (c : Ctx) (iE : SExpr) (iv : Nat)
    (hi : SExpr.evalF gDefs (F + 1) c iE = (iv : ℂ)) (gr : Nat → Nat)
    (hG : ∀ n, c.lookupArr "Gpr" n = ((gr n : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (.app "gpAt" [iE]) = (gr iv : ℂ) := by
  have hd : ∃ d : Defn, gDefs.find? (fun p => p.1 == "gpAt") = some ("gpAt", d) ∧
      d.params = ["i"] ∧ d.body = .idx "Gpr" (.var "i") := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨d, hfind, hparams, hbody⟩ := hd
  rw [evalF_app_any gDefs (F + 1) c "gpAt" "gpAt" [iE] d hfind, hparams, hbody]
  let cc : Ctx := { c with vars := [("i", (iv : ℂ))] ++ c.vars }
  simp only [List.map_cons, List.map_nil, hi, List.zip_cons_cons, List.zip_nil_left]
  change SExpr.evalF gDefs (F + 1) cc _ = _
  rw [evalF_idx_any, evalF_var_any]
  have hcc : cc.lookupVar "i" = (iv : ℂ) := by simp [cc, Ctx.lookupVar]
  rw [hcc, FormalRV.QParamSpec.BasisRail.toN_cast]
  exact hG iv

/-- Interpret the source's general modular-power definition through the existing
natural expression lemmas. This does not add a new arithmetic evaluator. -/
theorem powMod_app_value (F : Nat) (c : Ctx) (B E M : SExpr) (b e m : Nat)
    (hb : SExpr.evalF gDefs F c B = (b : ℂ))
    (he : SExpr.evalF gDefs F c E = (e : ℂ))
    (hm : SExpr.evalF gDefs F c M = (m : ℂ)) (hgt : 1 < m) :
    SExpr.evalF gDefs (F + 1) c (.app "powMod" [B, E, M]) = ((b ^ e % m : Nat) : ℂ) := by
  have hd : gDefs.find? (fun p => p.1 == "powMod") =
      some ("powMod", ⟨["b", "ex", "md"], [],
        .iteCmp .le (.var "md") (.lit 1) (.lit 0)
          (.mod (.pow (.var "b") (.var "ex")) (.var "md"))⟩) := rfl
  rw [evalF_app_any gDefs F c "powMod" "powMod" [B, E, M] _ hd]
  simp only [List.map_cons, List.map_nil, hb, he, hm]
  let cc : Ctx := { c with vars := [("b", (b : ℂ)), ("ex", (e : ℂ)), ("md", (m : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs F cc _ = _
  have hmd : SExpr.evalF gDefs F cc (.var "md") = (m : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  rw [evalF_iteCmp_any, hmd, evalF_lit_any]
  have htest : cmpHolds .le (m : ℂ) 1 = false := by
    simp [cmpHolds]
    exact_mod_cast hgt
  simp only [Nat.cast_one, htest, Bool.false_eq_true, ↓reduceIte]
  exact evalF_mod_nat _ _ _ _ _ (b ^ e) m (by omega)
    (valN_pow _ _ _ _ _ b e
      (by simp [cc, evalF_var_any, Ctx.lookupVar])
      (by simp [cc, evalF_var_any, Ctx.lookupVar])) hmd

/-- The arithmetic rows' Fermat clause, at an index whose prime and generator satisfy it.  With
the tables read from the context, the clause is a fact of the instance, which the rows' callers
carry in their `requires`. -/
theorem source_prime_unit_power (F : Nat) (c : Ctx) (i : Nat)
    (hi : c.lookupVar "i" = (i : ℂ)) (pr gr : Nat → Nat)
    (hP : ∀ n, c.lookupArr "Pmod" n = ((pr n : ℕ) : ℂ))
    (hG : ∀ n, c.lookupArr "Gpr" n = ((gr n : ℕ) : ℂ))
    (hp1 : 1 < pr i) (hferm : gr i ^ (pr i - 1) % pr i = 1) :
    SProp'.holds gDefs (F + 3) c
      (.cmp .eq (.app "powMod" [.app "gpAt" [.var "i"],
        .sub (.app "pAt" [.var "i"]) (.lit 1), .app "pAt" [.var "i"]]) (.lit 1)) := by
  have hv : SExpr.evalF gDefs (F + 1) c (.var "i") = (i : ℂ) := by
    rw [evalF_var_any, hi]
  have hp := pAt_app_value F c (.var "i") i hv pr hP
  have hg := gpAt_app_value F c (.var "i") i hv gr hG
  have hr := powMod_app_value (F + 2) c _ _ _ (gr i) (pr i - 1) (pr i) hg
    (valN_sub _ _ _ _ _ _ 1 hp (valN_lit _ _ _ _) (by omega)) hp hp1
  rw [hferm] at hr
  exact holds_eq _ _ _ _ _ 1 1 hr (valN_lit _ _ _ _) rfl

/-- Each actual prime-table generator has the full multiplicative order. -/
theorem generator_order (i : Nat) :
    orderOf (gpAtN i : ZMod (pAtN i)) = pAtN i - 1 := by
  have h0 : orderOf (2 : ZMod 35597) = 35596 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · reduce_mod_char
    intro q hq hd
    have hf : q = 2 ∨ q = 11 ∨ q = 809 := by
      rw [show 35596 = 2 * 2 * 11 * 809 by norm_num] at hd
      simpa only [hq.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 809),
        or_assoc, or_self, or_self_left] using hd
    rcases hf with rfl | rfl | rfl <;>
      reduce_mod_char <;> decide
  have h1 : orderOf (3 : ZMod 44071) = 44070 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · reduce_mod_char
    intro q hq hd
    have hf : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 13 ∨ q = 113 := by
      rw [show 44070 = 2 * 3 * 5 * 13 * 113 by norm_num] at hd
      simpa only [hq.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 113),
        or_assoc, or_self, or_self_left] using hd
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      reduce_mod_char <;> decide
  have h2 : orderOf (10 : ZMod 46103) = 46102 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · reduce_mod_char
    intro q hq hd
    have hf : q = 2 ∨ q = 7 ∨ q = 37 ∨ q = 89 := by
      rw [show 46102 = 2 * 7 * 37 * 89 by norm_num] at hd
      simpa only [hq.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 89),
        or_assoc, or_self, or_self_left] using hd
    rcases hf with rfl | rfl | rfl | rfl <;>
      reduce_mod_char <;> decide
  have h3 : orderOf (6 : ZMod 53719) = 53718 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · reduce_mod_char
    intro q hq hd
    have hf : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 1279 := by
      rw [show 53718 = 2 * 3 * 7 * 1279 by norm_num] at hd
      simpa only [hq.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1279),
        or_assoc, or_self, or_self_left] using hd
    rcases hf with rfl | rfl | rfl | rfl <;>
      reduce_mod_char <;> decide
  have h4 : orderOf (2 : ZMod 55819) = 55818 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · reduce_mod_char
    intro q hq hd
    have hf : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 443 := by
      rw [show 55818 = 2 * 3 * 3 * 7 * 443 by norm_num] at hd
      simpa only [hq.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 443),
        or_assoc, or_self, or_self_left] using hd
    rcases hf with rfl | rfl | rfl | rfl <;>
      reduce_mod_char <;> decide
  have h5 : orderOf (2 : ZMod 65171) = 65170 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · reduce_mod_char
    intro q hq hd
    have hf : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 19 := by
      rw [show 65170 = 2 * 5 * 7 * 7 * 7 * 19 by norm_num] at hd
      simpa only [hq.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
        or_assoc, or_self, or_self_left] using hd
    rcases hf with rfl | rfl | rfl | rfl <;>
      reduce_mod_char <;> decide
  have hm := Nat.mod_lt i (by decide : 0 < 6)
  unfold gpAtN pAtN
  generalize he : i % 6 = r at hm ⊢
  interval_cases r <;>
    simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat, Nat.reduceSub]
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

#verify_clean generator_order
#verify_clean prime_table_facts
#verify_clean prime_unit_power
#verify_clean gpAt_app_value
#verify_clean powMod_app_value
#verify_clean source_prime_unit_power
end FormalRV.Audit.Gidney2025.HoarePrimeArithmetic
