import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeResidueValue
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogAfter
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogBounds
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeAdmission
import FormalRV.Audit.Gidney2025.Semantic.Contracts.HoareMaskAdmission

/-!
# Discharging the discrete-log caller clauses from the top guard

This module discharges the two discrete-log caller clauses from the parsed top guard
(`dlog_clauses_of_top`). The table range and tail cleanup are conclusions, never extra premises. The
tables are the instance's (`HoareDlogTables.Tables`); the table range and logarithm facts come from
the parsed window-table clauses (`top_table_powers`), and `1 < modN` is derived from the instance
relation `powMod(baseG, ehLogD, modN) * baseH % modN = 1` (`modN_gt_one_of_top`).
`resAt_product_of_top` shows that the parsed residue is the product, modulo the prime, of the window
products the exponent word selects.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareDlogAdmission
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gTopReq gApproxReq gPrimesReq pAt_app_value)
open HoareDlogValues HoareDlogAfter HoareDlogBounds HoareDlogTelescoping
open FormalRV.Shor.Witness (winProd)

def dlogFuel (F p j w : Nat) : Nat := F + 2 * (p + 1) + j + w + 10

def boundClause : SProp' := .allLt "i" (.var "P")
  (.allLt "y" (.pow (.lit 2) (.var "m"))
    (.cmp .lt (.app "dlogAfter" [.add (.var "i") (.lit 1), .var "y"])
      (.mul (.sub (.app "pAt" [.var "i"]) (.lit 1))
        (.pow (.lit 2) (.sub (.var "D") (.var "cl"))))))

def tailClause : SProp' := .allLt "y" (.pow (.lit 2) (.var "m"))
  (.cmp .eq (.app "dlogAfter" [.add (.var "P") (.lit 1), .var "y"]) (.lit 0))

/-- These are exactly the two discrete-log clauses of both arithmetic callees. -/
theorem clauses_of_callees (de : DefEnv) (F : Nat) (c : Ctx) :
    (SProp'.holds de F c gApproxReq.requires →
      SProp'.holds de F c (.and boundClause tailClause)) ∧
    (SProp'.holds de F c gPrimesReq.requires →
      SProp'.holds de F c (.and boundClause tailClause)) := by
  constructor <;> intro hreq
  · unfold gApproxReq at hreq
    simp only [boundClause, tailClause, SProp'.holds] at hreq ⊢
    tauto
  · unfold gPrimesReq at hreq
    simp only [boundClause, tailClause, SProp'.holds] at hreq ⊢
    tauto

private theorem scalar_conditions_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs F c gTopReq.requires) :
    v "cl" ≤ v "D" ∧ v "m" ≤ v "W1" * v "w1" ∧ v "m" < 2 ^ (v "D" - v "cl") := by
  have hf : SProp'.holds gDefs F c
      (.and (.cmp .le (.var "cl") (.var "D"))
        (.and (.cmp .le (.var "m") (.mul (.var "W1") (.var "w1")))
          (.cmp .lt (.var "m") (.pow (.lit 2) (.sub (.var "D") (.var "cl")))))) := by
    unfold gTopReq at htop
    simp only [SProp'.holds] at htop ⊢
    tauto
  have hcl : v "cl" ≤ v "D" := le_of_holds _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (hv "cl")) (valN_var _ _ _ _ _ (hv "D")) hf.1
  exact ⟨hcl, le_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "m"))
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "W1"))
      (valN_var _ _ _ _ _ (hv "w1"))) hf.2.1,
    lt_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "m"))
      (valN_pow _ _ _ _ _ 2 (v "D" - v "cl") (evalF_lit_any _ _ _ _)
        (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "D"))
          (valN_var _ _ _ _ _ (hv "cl")) hcl)) hf.2.2⟩

/-- There are at most as many windows as exponent bits (`W1*w1 < m + w1`, `2 ≤ w1`). -/
private theorem window_count_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs F c gTopReq.requires) : v "W1" ≤ v "m" := by
  have hf : SProp'.holds gDefs F c
      (.and (.cmp .lt (.mul (.var "W1") (.var "w1")) (.add (.var "m") (.var "w1")))
        (.cmp .le (.lit 2) (.var "w1"))) := by
    unfold gTopReq at htop
    simp only [SProp'.holds] at htop ⊢
    tauto
  have hw : 2 ≤ v "w1" := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ (hv "w1")) hf.2
  exact windows_le_bits _ _ _ (by omega)
    (lt_of_holds _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "W1")) (valN_var _ _ _ _ _ (hv "w1")))
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "m")) (valN_var _ _ _ _ _ (hv "w1")))
      hf.1)

/-- **`1 < modN` follows from the parsed top `requires`**: at `modN ≤ 1` the source's
`powMod(baseG, ehLogD, modN)` is `0`, so the instance relation
`powMod(baseG, ehLogD, modN) * baseH % modN = 1` would read `0 = 1` (`modN = 0` is excluded by
`1 ≤ Mtrunc(modN, shT)`). -/
theorem modN_gt_one_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs (F + 1) c gTopReq.requires) :
    1 < v "modN" := by
  by_contra hn
  have hle : v "modN" ≤ 1 := by omega
  have hpos : 0 < v "modN" :=
    Nat.pos_of_div_pos (HoareMaskAdmission.mtrunc_pos_of_top F c v hv htop)
  have hs : SProp'.holds gDefs (F + 1) c
      (.cmp .eq (.mod (.mul (.app "powMod" [.var "baseG", .var "ehLogD", .var "modN"])
        (.var "baseH")) (.var "modN")) (.lit 1)) := by
    unfold gTopReq at htop
    simp only [SProp'.holds] at htop ⊢
    tauto
  have vr : SExpr.evalF gDefs (F + 1) c (.app "powMod" [.var "baseG", .var "ehLogD",
      .var "modN"]) = ((0 : ℕ) : ℂ) := by
    rw [HoarePrimeResidueValue.powMod_app_value_le_one F c _ _ _ (v "modN")
      (valN_var _ _ _ _ _ (hv "modN")) hle, Nat.cast_zero]
  have heq := eq_of_holds _ _ _ _ _ _ _
    (valN_mod gDefs (F + 1) c _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ vr (valN_var _ _ _ _ _ (hv "baseH")))
      (valN_var _ _ _ _ _ (hv "modN")) hpos)
    (evalF_lit_any _ _ _ _) hs
  rw [Nat.zero_mul, Nat.zero_mod] at heq
  exact absurd heq (by decide)

/-- The actual source tail clause holds for arbitrary natural parameter values. -/
theorem tail_clause_holds (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : HoareDlogTables.Tables)
    (hT : T.At c) :
    SProp'.holds gDefs (dlogFuel F (v "P") (v "W1") (v "w1")) c tailClause := by
  intro y _
  let cc := c.withVar "y" (y : ℂ)
  have vc (name : String) (hne : name ≠ "y") : cc.lookupVar name = (v name : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar, Ne.symm hne] using hv name
  have vy (f : Nat) : SExpr.evalF gDefs f cc (.var "y") = (y : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have he := dlogAfter_tail_zero F cc (.add (.var "P") (.lit 1)) (.var "y")
    (v "P") (v "mx") (v "D") (v "w1") (v "W1") y T hT
    (vc "P" (by decide)) (vc "mx" (by decide)) (vc "D" (by decide))
    (vc "w1" (by decide)) (vc "W1" (by decide))
    (evalF_add_nat _ _ _ _ _ _ 1 (valN_var _ _ _ _ _ (vc "P" (by decide)))
      (evalF_lit_any _ _ _ _)) (vy _)
  exact holds_eq _ _ _ _ _ 0 0 (by simpa only [Nat.cast_zero] using! he)
    (evalF_lit_any _ _ _ _) rfl

/-- Both full discrete-log handoffs follow from the canonical top requires. -/
theorem dlog_clauses_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : HoareDlogTables.Tables)
    (hT : T.At c)
    (htop : SProp'.holds gDefs (dlogFuel F (v "P") (v "W1") (v "w1")) c gTopReq.requires) :
    SProp'.holds gDefs (dlogFuel F (v "P") (v "W1") (v "w1")) c
      (.and boundClause tailClause) := by
  let SF := dlogFuel F (v "P") (v "W1") (v "w1")
  let G := F + 2 * (v "P" + 1) + v "W1" + v "w1" + 6
  have htop4 : SProp'.holds gDefs (G + 4) c gTopReq.requires := htop
  have hs := scalar_conditions_of_top SF c v hv htop
  have hW := window_count_of_top SF c v hv htop
  have hn1 := modN_gt_one_of_top (G + 3) c v hv htop4
  have ht := HoareDlogTables.top_table_powers G c v hv T hT
    (fun i hi ↦ by
      have := (HoarePrimeAdmission.prime_values_of_top (G + 2) c v hv T hT htop4 i hi).1
      omega) hn1 htop4
  refine ⟨?_, tail_clause_holds F c v hv T hT⟩
  intro i hi y _
  have hip : i < v "P" := by simpa only [evalF_var_any, hv, toN_natCast] using! hi
  have hpv := HoarePrimeAdmission.prime_values_of_top (G + 2) c v hv T hT htop4 i hip
  let ci := c.withVar "i" (i : ℂ)
  let cc := ci.withVar "y" (y : ℂ)
  have vci (name : String) (hni : name ≠ "i") : ci.lookupVar name = (v name : ℂ) := by
    simpa [ci, Ctx.withVar, Ctx.lookupVar, Ne.symm hni] using! hv name
  have vc (name : String) (hni : name ≠ "i") (hny : name ≠ "y") :
      cc.lookupVar name = (v name : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar, Ne.symm hny] using! vci name hni
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, ci, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have vy (f : Nat) : SExpr.evalF gDefs f cc (.var "y") = (y : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  let fi := F + 2 * (v "P" - i)
  have hdepth : fi + 2 * (i + 1) + v "W1" + v "w1" + 10 = SF := by
    dsimp [fi, SF, dlogFuel]
    omega
  have he := dlogAfter_app_value (i + 1) fi cc (.add (.var "i") (.lit 1)) (.var "y")
    (v "P") (v "mx") (v "D") (v "w1") (v "W1") y T hT
    (vc "P" (by decide) (by decide)) (vc "mx" (by decide) (by decide))
    (vc "D" (by decide) (by decide)) (vc "w1" (by decide) (by decide))
    (vc "W1" (by decide) (by decide))
    (evalF_add_nat _ _ _ _ _ _ 1 (vi _) (evalF_lit_any _ _ _ _)) (vy _)
  rw [hdepth, previous_succ] at he
  have hp : 1 < T.pr i := by have := hpv.1; omega
  have vp := pAt_app_value (F + 2 * (v "P" + 1) + v "W1" + v "w1" + 8)
    cc (.var "i") i (vi _) T.pr hT.1
  have vb := evalF_mul_nat gDefs SF cc _ _ (T.pr i - 1) (2 ^ (v "D" - v "cl"))
    (valN_sub _ _ _ _ _ _ 1 vp (evalF_lit_any _ _ _ _) (by omega))
    (valN_pow _ _ _ _ _ 2 (v "D" - v "cl") (evalF_lit_any _ _ _ _)
      (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (vc "D" (by decide) (by decide)))
        (valN_var _ _ _ _ _ (vc "cl" (by decide) (by decide))) hs.1))
  exact holds_lt _ _ _ _ _ _ _ he vb
    ((Nat.mod_le _ _).trans_lt (current_sum_lt T (v "W1") (v "w1") y (v "P") (v "W1") i
      (v "D") (v "cl") (lt_of_le_of_lt hW hs.2.2) hp (fun k hk a ha ↦ (ht i hip k hk a ha).1)))

#verify_clean clauses_of_callees
#verify_clean modN_gt_one_of_top
#verify_clean tail_clause_holds
#verify_clean dlog_clauses_of_top

open scoped BigOperators
private theorem window_power (W1 p g : Nat) (table values : Nat → Nat)
    (h : ∀ j < W1, g ^ table j % p = values j % p) :
    g ^ (∑ j ∈ Finset.range W1, table j) % p = (∏ j ∈ Finset.range W1, values j) % p := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  simp only [Nat.cast_pow, Nat.cast_prod]
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (h j (Finset.mem_range.mp hj))
  simpa only [Nat.cast_pow] using he

/-- The residue of the reduced logarithm of the windows of `y` is the product of the window products,
modulo prime `i`. -/
theorem residue_product (T : HoareDlogTables.Tables) (j w y p i d cl g h N mx m : Nat)
    (hbudget : j < 2 ^ (d - cl)) (hcl : cl ≤ d)
    (hwidth : T.pr i - 1 < 2 ^ cl) (hi : i < p) (hp1 : 1 < T.pr i)
    (ht : ∀ k < j, ∀ a < 2 ^ w, T.dw ((i * j + k) * 2 ^ w + a) < T.pr i - 1 ∧
      T.gr i ^ T.dw ((i * j + k) * 2 ^ w + a) % T.pr i = winProd g h N w mx m k a % T.pr i) :
    T.gr i ^ (weightedWindows j w y (dPrevN T p j w (i + 1)) % 2 ^ d) % T.pr i =
      (∏ k ∈ Finset.range j, winProd g h N w mx m k (y / 2 ^ (k * w) % 2 ^ w)) % T.pr i := by
  have hcap : (T.pr i - 1) * 2 ^ (d - cl) ≤ 2 ^ d := by
    calc
      _ ≤ 2 ^ cl * 2 ^ (d - cl) := Nat.mul_le_mul_right _ (Nat.le_of_lt hwidth)
      _ = 2 ^ d := by rw [← pow_add, Nat.add_sub_of_le hcl]
  have hsum := (current_sum_lt T j w y p j i d cl hbudget hp1
    (fun k hk a ha ↦ (ht k hk a ha).1)).trans_le hcap
  rw [previous_succ, Nat.mod_eq_of_lt hsum]
  unfold weightedWindows
  apply window_power
  intro k hk
  show T.gr i ^ dAtN T p j w i k (y / 2 ^ (k * w) % 2 ^ w) % T.pr i =
    winProd g h N w mx m k (y / 2 ^ (k * w) % 2 ^ w) % T.pr i
  rw [dAtN, ite_eq_right (Nat.not_le.mpr hi)]
  exact (ht k hk _ (Nat.mod_lt _ (Nat.two_pow_pos w))).2

/-- The actual parsed residue is the product, modulo the prime, of the window products the
exponent word selects (each a number below `modN`): one admitted table entry per window.
All table, range and width facts are obtained from the authored top precondition. -/
theorem resAt_product_of_top (i F : Nat) (c : Ctx) (v : String → Nat) (y : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : HoareDlogTables.Tables)
    (hT : T.At c) (hi : i < v "P")
    (htop : SProp'.holds gDefs (F + 2 * i + v "W1" + v "w1" + 14) c
      gTopReq.requires) :
    SExpr.evalF gDefs (F + 2 * i + v "W1" + v "w1" + 14) c
      (.app "resAt" [.lit i, .lit y]) =
      (((∏ j ∈ Finset.range (v "W1"), winProd (v "baseG") (v "baseH") (v "modN") (v "w1")
        (v "mx") (v "m") j (y / 2 ^ (j * v "w1") % 2 ^ v "w1")) % T.pr i : Nat) : ℂ) := by
  let SF := F + 2 * i + v "W1" + v "w1" + 14
  let G := F + 2 * i + v "W1" + v "w1" + 10
  have htop4 : SProp'.holds gDefs (G + 4) c gTopReq.requires := htop
  have hs := scalar_conditions_of_top SF c v hv htop
  have hW := window_count_of_top SF c v hv htop
  have hp := HoarePrimeAdmission.prime_values_of_top (G + 2) c v hv T hT htop4 i hi
  have hn1 := modN_gt_one_of_top (G + 3) c v hv htop4
  have ht := HoareDlogTables.top_table_powers G c v hv T hT
    (fun k hk ↦ by
      have := (HoarePrimeAdmission.prime_values_of_top (G + 2) c v hv T hT htop4 k hk).1
      omega) hn1 htop4
  rw [HoarePrimeResidueValue.resAt_app_value i F c _ _ (v "P") (v "mx")
    (v "D") (v "w1") (v "W1") y T hT (by have := hp.1; omega)
    (hv "P") (hv "mx") (hv "D") (hv "w1") (hv "W1")
    (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)]
  rw [residue_product T (v "W1") (v "w1") y (v "P") i (v "D") (v "cl") (v "baseG") (v "baseH")
    (v "modN") (v "mx") (v "m") (lt_of_le_of_lt hW hs.2.2) hs.1 hp.2.1 hi
    (by have := hp.1; omega) (ht i hi)]

#verify_clean resAt_product_of_top

end FormalRV.Audit.Gidney2025.HoareDlogAdmission
