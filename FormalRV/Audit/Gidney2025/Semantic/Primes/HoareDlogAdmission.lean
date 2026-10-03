import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeResidueValue
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogAfter
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogBounds
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeAdmission

/-! Discharge the two discrete-log caller clauses from the parsed top guard.
The table range and tail cleanup are conclusions, never extra premises.
2026-10-01 generalization: the tables are the instance's (`HoareDlogTables.Tables`); the table
range and logarithm facts come from the parsed table clause (`top_table_powers`), and `1 < modN`
is derived from it (`modN_gt_one_of_top`). -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareDlogAdmission
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gTopReq gApproxReq gPrimesReq pAt_app_value)
open HoareDlogValues HoareDlogAfter HoareDlogBounds HoareDlogTelescoping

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
    (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "W1"))
      (valN_var _ _ _ _ _ (hv "w1"))) hf.2.1,
    lt_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "m"))
      (valN_pow _ _ _ _ _ 2 (v "D" - v "cl") (valN_lit _ _ _ _)
        (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "D"))
          (valN_var _ _ _ _ _ (hv "cl")) hcl)) hf.2.2⟩

/-- The split `mx + my = m` of the parsed top guard. -/
theorem m_split_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs F c gTopReq.requires) : v "m" = v "mx" + v "my" := by
  have hsplit : SProp'.holds gDefs F c
      (.cmp .eq (.add (.var "mx") (.var "my")) (.var "m")) := by
    unfold gTopReq at htop
    simp only [SProp'.holds] at htop ⊢
    tauto
  exact (eq_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "mx"))
    (valN_var _ _ _ _ _ (hv "my"))) (valN_var _ _ _ _ _ (hv "m")) hsplit).symm

/-- A Fermat unit never has a power divisible by its modulus. -/
theorem pow_mod_ne_zero_of_fermat (g p e : Nat) (hp : 2 ≤ p) (hf : g ^ (p - 1) % p = 1) :
    g ^ e % p ≠ 0 := by
  intro h0
  have hcop : Nat.Coprime g p := by
    have h1 : Nat.gcd g p ∣ g ^ (p - 1) :=
      (Nat.gcd_dvd_left g p).trans (dvd_pow_self g (by omega))
    have h2 : Nat.gcd g p ∣ p := Nat.gcd_dvd_right g p
    have h3 : Nat.gcd g p ∣ g ^ (p - 1) % p := (Nat.dvd_mod_iff h2).mpr h1
    rw [hf] at h3
    exact Nat.dvd_one.mp h3
  have hcop' : Nat.Coprime (g ^ e) p := Nat.Coprime.pow_left e hcop
  have hdvd : p ∣ Nat.gcd (g ^ e) p := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
  rw [Nat.Coprime.gcd_eq_one hcop'] at hdvd
  have := Nat.le_of_dvd one_pos hdvd
  omega

/-- ★ **`1 < modN` follows from the parsed top `requires`**: at the first prime (`0 < P`) the
first `g`-table entry (`1 ≤ mx`) is a power of a Fermat unit, hence nonzero modulo `pAt(0)`, while
at `modN ≤ 1` the source's `powMod(baseG, 1, modN)` is `0`. -/
theorem modN_gt_one_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : HoareDlogTables.Tables)
    (hT : T.At c) (htop : SProp'.holds gDefs (F + 3) c gTopReq.requires) :
    1 < v "modN" := by
  by_contra hn
  have hle : v "modN" ≤ 1 := by omega
  have hs : SProp'.holds gDefs (F + 3) c
      (.and (.cmp .lt (.lit 0) (.var "P")) (.and (.cmp .le (.lit 1) (.var "mx"))
        (.allLt "i" (.var "P") (.allLt "k" (.var "mx")
          (HoareDlogTables.entryTable "dgAt" "baseG"))))) := by
    unfold gTopReq at htop
    simp only [HoareDlogTables.entryTable, SProp'.holds] at htop ⊢
    tauto
  have hP : 0 < v "P" := lt_of_holds _ _ _ _ _ _ _
    (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hv "P")) hs.1
  have hmx : 1 ≤ v "mx" := le_of_holds _ _ _ _ _ _ _
    (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hv "mx")) hs.2.1
  have h2 := (HoarePrimeAdmission.prime_values_of_top (F + 1) c v hv T hT htop 0 hP).1
  have hf := HoarePrimeAdmission.prime_fermat_of_top F c v hv T hT htop 0 hP
  set ck := (c.withVar "i" ((0 : ℕ) : ℂ)).withVar "k" ((0 : ℕ) : ℂ)
  have he := hs.2.2 0 (by simpa only [evalF_var_any, hv, toN_natCast] using hP) 0 (by
    have hvar : (c.withVar "i" ((0 : ℕ) : ℂ)).lookupVar "mx" = (v "mx" : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hv "mx"
    simpa only [evalF_var_any, hvar, toN_natCast] using hmx)
  change SProp'.holds gDefs (F + 3) ck (HoareDlogTables.entryTable "dgAt" "baseG") at he
  have hci : ck.lookupVar "i" = ((0 : ℕ) : ℂ) := by simp [ck, Ctx.withVar, Ctx.lookupVar]
  have hck : ck.lookupVar "k" = ((0 : ℕ) : ℂ) := by simp [ck, Ctx.withVar, Ctx.lookupVar]
  have hik (name : String) (h1 : name ≠ "i") (h2 : name ≠ "k") :
      ck.lookupVar name = (v name : ℂ) := by
    simpa [ck, Ctx.withVar, Ctx.lookupVar, h1, h2, Ne.symm h1, Ne.symm h2] using hv name
  have vi (f : Nat) : SExpr.evalF gDefs f ck (.var "i") = ((0 : ℕ) : ℂ) := by
    rw [evalF_var_any, hci]
  have vk (f : Nat) : SExpr.evalF gDefs f ck (.var "k") = ((0 : ℕ) : ℂ) := by
    rw [evalF_var_any, hck]
  have vp (f : Nat) : SExpr.evalF gDefs (f + 2) ck (.app "pAt" [.var "i"]) = (T.pr 0 : ℂ) :=
    pAt_app_value f ck (.var "i") 0 (vi _) T.pr hT.1
  have vg := HoarePrimeArithmetic.gpAt_app_value F ck (.var "i") 0 (vi _) T.gr hT.2.1
  have vd := HoareDlogTables.dgAt_app_value F ck (.var "i") (.var "k") 0 0 (v "mx")
    (vi _) (vk _) (hik "mx" (by decide) (by decide)) T.dg hT.2.2.1
  have vl := HoarePrimeArithmetic.powMod_app_value (F + 2) ck _ _ _ (T.gr 0)
    (T.dg (0 * v "mx" + 0)) (T.pr 0) vg vd (vp F) (by omega)
  have vr0 := HoarePrimeResidueValue.powMod_app_value_le_one (F + 2) ck (.var "baseG")
    (.pow (.lit 2) (.var "k")) (.var "modN") (v "modN")
    (valN_var _ _ _ _ _ (hik "modN" (by decide) (by decide))) hle
  have vr : SExpr.evalF gDefs (F + 3) ck (.app "powMod" [.var "baseG",
      .pow (.lit 2) (.var "k"), .var "modN"]) = ((0 : ℕ) : ℂ) := by
    rw [vr0, Nat.cast_zero]
  have vm := valN_mod gDefs (F + 3) ck _ _ _ _ vr (vp (F + 1)) (by omega)
  have heq := eq_of_holds _ _ _ _ _ _ _ vl vm
    (by simp only [HoareDlogTables.entryTable] at he; exact he.2)
  exact pow_mod_ne_zero_of_fermat (T.gr 0) (T.pr 0) _ h2 hf (by rw [Nat.zero_mod] at heq; exact heq)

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
    (v "P") (v "mx") (v "D") (v "w1") (v "W1") y T hT (v "my") (vc "my" (by decide))
    (vc "P" (by decide)) (vc "mx" (by decide)) (vc "D" (by decide))
    (vc "w1" (by decide)) (vc "W1" (by decide))
    (valN_add _ _ _ _ _ _ 1 (valN_var _ _ _ _ _ (vc "P" (by decide)))
      (valN_lit _ _ _ _)) (vy _)
  exact holds_eq _ _ _ _ _ 0 0 (by simpa only [Nat.cast_zero] using he)
    (valN_lit _ _ _ _) rfl

/-- Both full discrete-log handoffs follow from the canonical top requires. -/
theorem dlog_clauses_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : HoareDlogTables.Tables)
    (hT : T.At c)
    (htop : SProp'.holds gDefs (dlogFuel F (v "P") (v "W1") (v "w1")) c gTopReq.requires) :
    SProp'.holds gDefs (dlogFuel F (v "P") (v "W1") (v "w1")) c
      (.and boundClause tailClause) := by
  let SF := dlogFuel F (v "P") (v "W1") (v "w1")
  let G := F + 2 * (v "P" + 1) + v "W1" + v "w1" + 7
  have htop3 : SProp'.holds gDefs (G + 3) c gTopReq.requires := htop
  have hs := scalar_conditions_of_top SF c v hv htop
  have hsplit := m_split_of_top SF c v hv htop
  have hn1 := modN_gt_one_of_top G c v hv T hT htop3
  have ht := HoareDlogTables.top_table_powers G c v hv T.pr T.gr T.dg T.dh hT.1 hT.2.1
    hT.2.2.1 hT.2.2.2
    (fun i hi ↦ by
      have := (HoarePrimeAdmission.prime_values_of_top (G + 1) c v hv T hT htop3 i hi).1
      omega) hn1 htop3
  refine ⟨?_, tail_clause_holds F c v hv T hT⟩
  intro i hi y hy
  have hip : i < v "P" := by simpa only [evalF_var_any, hv, toN_natCast] using hi
  have hpv := HoarePrimeAdmission.prime_values_of_top (G + 1) c v hv T hT htop3 i hip
  let ci := c.withVar "i" (i : ℂ)
  let cc := ci.withVar "y" (y : ℂ)
  have vci (name : String) (hni : name ≠ "i") : ci.lookupVar name = (v name : ℂ) := by
    simpa [ci, Ctx.withVar, Ctx.lookupVar, Ne.symm hni] using hv name
  have vc (name : String) (hni : name ≠ "i") (hny : name ≠ "y") :
      cc.lookupVar name = (v name : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar, Ne.symm hny] using vci name hni
  have hym : y < 2 ^ v "m" := by
    change y < toN (SExpr.evalF gDefs SF ci _) at hy
    rw [valN_pow gDefs SF ci _ _ 2 (v "m") (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (vci "m" (by decide))), toN_natCast] at hy
    exact hy
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, ci, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have vy (f : Nat) : SExpr.evalF gDefs f cc (.var "y") = (y : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  let fi := F + 2 * (v "P" - i)
  have hdepth : fi + 2 * (i + 1) + v "W1" + v "w1" + 10 = SF := by
    dsimp [fi, SF, dlogFuel]
    omega
  have he := dlogAfter_app_value (i + 1) fi cc (.add (.var "i") (.lit 1)) (.var "y")
    (v "P") (v "mx") (v "D") (v "w1") (v "W1") y T hT (v "my")
    (vc "my" (by decide) (by decide))
    (vc "P" (by decide) (by decide)) (vc "mx" (by decide) (by decide))
    (vc "D" (by decide) (by decide)) (vc "w1" (by decide) (by decide))
    (vc "W1" (by decide) (by decide))
    (valN_add _ _ _ _ _ _ 1 (vi _) (valN_lit _ _ _ _)) (vy _)
  rw [hdepth, previous_succ] at he
  have hp : 1 < T.pr i := by have := hpv.1; omega
  have vp := pAt_app_value (F + 2 * (v "P" + 1) + v "W1" + v "w1" + 8)
    cc (.var "i") i (vi _) T.pr hT.1
  have vb := valN_mul gDefs SF cc _ _ (T.pr i - 1) (2 ^ (v "D" - v "cl"))
    (valN_sub _ _ _ _ _ _ 1 vp (valN_lit _ _ _ _) (by omega))
    (valN_pow _ _ _ _ _ 2 (v "D" - v "cl") (valN_lit _ _ _ _)
      (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (vc "D" (by decide) (by decide)))
        (valN_var _ _ _ _ _ (vc "cl" (by decide) (by decide))) hs.1))
  exact holds_lt _ _ _ _ _ _ _ he vb
    ((Nat.mod_le _ _).trans_lt (current_sum_lt T (v "W1") (v "w1") y (v "m")
      (v "P") (v "mx") (v "my") i (v "D") (v "cl") hs.2.1 hym hs.2.2 hp
      (fun k hk ↦ ((ht.1 i hip k hk).1)) (fun k hk ↦ ((ht.2 i hip k hk).1)) (by omega)))

#verify_clean clauses_of_callees
#verify_clean m_split_of_top
#verify_clean pow_mod_ne_zero_of_fermat
#verify_clean modN_gt_one_of_top
#verify_clean tail_clause_holds
#verify_clean dlog_clauses_of_top

open scoped BigOperators
private theorem selected_power (m y p g : Nat) (table values : Nat → Nat)
    (h : ∀ k < m, g ^ table k % p = values k % p) :
    g ^ (∑ k ∈ Finset.range m, if y.testBit k then table k else 0) % p =
      (∏ k ∈ Finset.range m, if y.testBit k then values k else 1) % p := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  simp only [Nat.cast_pow, Nat.cast_prod, Nat.cast_ite, Nat.cast_one]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro k hk
  by_cases hb : y.testBit k = true
  · simp only [hb, ↓reduceIte]
    have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (h k (Finset.mem_range.mp hk))
    simpa only [Nat.cast_pow] using he
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, pow_zero]

private theorem residue_product (T : HoareDlogTables.Tables) (j w y m p mx my i d cl bG bH N : Nat)
    (hm : m = mx + my) (hcover : m ≤ j * w) (hy : y < 2 ^ m)
    (hbudget : m < 2 ^ (d - cl)) (hcl : cl ≤ d)
    (hwidth : T.pr i - 1 < 2 ^ cl) (hi : i < p) (hp1 : 1 < T.pr i)
    (hg : ∀ k < mx, T.dg (i * mx + k) < T.pr i - 1 ∧
      T.gr i ^ T.dg (i * mx + k) % T.pr i = (bG ^ (2 ^ k) % N) % T.pr i)
    (hh : ∀ k < my, T.dh (i * my + k) < T.pr i - 1 ∧
      T.gr i ^ T.dh (i * my + k) % T.pr i = (bH ^ (2 ^ k) % N) % T.pr i) :
    T.gr i ^ (weightedWindows j w y (dPrevN T p mx my (i + 1)) % 2 ^ d) % T.pr i =
      (∏ k ∈ Finset.range m, if y.testBit k then
        (if k < mx then bG ^ (2 ^ k) % N
         else bH ^ (2 ^ (k - mx)) % N) else 1) % T.pr i := by
  have hcap : (T.pr i - 1) * 2 ^ (d - cl) ≤ 2 ^ d := by
    calc
      _ ≤ 2 ^ cl * 2 ^ (d - cl) := Nat.mul_le_mul_right _ (Nat.le_of_lt hwidth)
      _ = 2 ^ d := by rw [← pow_add, Nat.add_sub_of_le hcl]
  have hsum := (current_sum_lt T j w y m p mx my i d cl hcover hy hbudget hp1
    (fun k hk ↦ (hg k hk).1) (fun k hk ↦ (hh k hk).1) (by omega)).trans_le hcap
  rw [previous_succ, Nat.mod_eq_of_lt hsum, weightedWindows_eq_low_bits j w y m _ hcover hy]
  apply selected_power
  intro k hk
  simp only [dAtN, Nat.not_le.mpr hi, ↓reduceIte]
  by_cases hkm : k < mx
  · simpa only [hkm, ↓reduceIte] using (hg k hkm).2
  · simpa only [hkm, ↓reduceIte] using (hh (k - mx) (by omega)).2


/-- The actual parsed residue is the selected product of the admitted g/h multipliers.
All table, range and width facts are obtained from the authored top precondition. -/
theorem resAt_product_of_top (i F : Nat) (c : Ctx) (v : String → Nat) (y : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : HoareDlogTables.Tables)
    (hT : T.At c)
    (hi : i < v "P") (hy : y < 2 ^ v "m")
    (htop : SProp'.holds gDefs (F + 2 * i + v "W1" + v "w1" + 14) c
      gTopReq.requires) :
    SExpr.evalF gDefs (F + 2 * i + v "W1" + v "w1" + 14) c
      (.app "resAt" [.lit i, .lit y]) =
      (((∏ k ∈ Finset.range (v "m"), if y.testBit k then
        (if k < v "mx" then v "baseG" ^ (2 ^ k) % v "modN"
         else v "baseH" ^ (2 ^ (k - v "mx")) % v "modN")
        else 1) % T.pr i : Nat) : ℂ) := by
  let SF := F + 2 * i + v "W1" + v "w1" + 14
  let G := F + 2 * i + v "W1" + v "w1" + 11
  have htop3 : SProp'.holds gDefs (G + 3) c gTopReq.requires := htop
  have hs := scalar_conditions_of_top SF c v hv htop
  have hp := HoarePrimeAdmission.prime_values_of_top (G + 1) c v hv T hT htop3 i hi
  have hn1 := modN_gt_one_of_top G c v hv T hT htop3
  have ht := HoareDlogTables.top_table_powers G c v hv T.pr T.gr T.dg T.dh hT.1 hT.2.1
    hT.2.2.1 hT.2.2.2
    (fun k hk ↦ by
      have := (HoarePrimeAdmission.prime_values_of_top (G + 1) c v hv T hT htop3 k hk).1
      omega) hn1 htop3
  have hm := m_split_of_top SF c v hv htop
  rw [HoarePrimeResidueValue.resAt_app_value i F c _ _ (v "P") (v "mx")
    (v "D") (v "w1") (v "W1") y T hT (v "my") (hv "my") (by have := hp.1; omega)
    (hv "P") (hv "mx") (hv "D") (hv "w1") (hv "W1")
    (valN_lit _ _ _ _) (valN_lit _ _ _ _)]
  rw [residue_product T (v "W1") (v "w1") y (v "m") (v "P") (v "mx") (v "my") i
    (v "D") (v "cl") (v "baseG") (v "baseH") (v "modN") hm hs.2.1 hy hs.2.2 hs.1 hp.2.1 hi
    (by have := hp.1; omega) (ht.1 i hi) (ht.2 i hi)]

#verify_clean resAt_product_of_top

end FormalRV.Audit.Gidney2025.HoareDlogAdmission
