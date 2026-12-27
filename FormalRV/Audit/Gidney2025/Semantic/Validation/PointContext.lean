import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.WitnessTablesAt
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Requires.OnePrimeSubst
import FormalRV.Shor.Witness.RSA2048

/-!
# What every concrete parameter point of `Gidney2025.prog` shares

This module collects what every concrete parameter point of the generalized `Gidney2025.prog` shares: its
context from the point's variables, constructed tables and instance tables (`pointCtx`, with the array
lookups and `Tables.At`), the loop-3 block functions of the coherent pair over any instance tables (`v3a`,
`v3inv`, `f3c`, `f3a`, `f3b1`, `f3b` and their identities), the predicate that a context carries a point's
tables (`GoodAt`), and the `lookup3aInvVal` evaluation over any instance tables (`lookup3aInv_gval`).

The paper point (`PaperPointTables`, `PaperPointTableLaws`) and the Gidney2025Fixed point
(`Gidney2025Fixed/Semantic/Validation/PointTables`, `PointTableLaws`) are instances: each defines its
variables, its instance tables and its constructed `Tanf`/`Tbar`, and proves the per-point laws that read
its literal widths, offsets and fuel. The block functions here read only `w3 = 3`, `W3b = 7` and the loop-3
word width `ell + 1 = 22`, which both points share.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.PointContext

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Binding (natEnv)
open FormalRV.QParamSpec.BasisRail (valN_mod valN_pow valN_shr)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs pAt_app_value)
open FormalRV.Audit.Gidney2025.HoarePrimeArithmetic (gpAt_app_value powMod_app_value)
open FormalRV.Audit.Gidney2025.HoareContributionValues (modInv_app_value)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Audit.Gidney2025.WitnessTablesAt (g_inv_lookup)

/-- The paper point's modulus exceeds one. -/
theorem N_gt_one : 1 < FormalRV.Shor.Witness.RSA2048.N :=
  lt_of_lt_of_le (by norm_num) FormalRV.Shor.Witness.RSA2048.size_clauses.2.2.1

/-! ## §1  The context of a point -/

/-- THE CONTEXT OF A POINT: its variables `params`, the constructed tables `Tanf`/`Tbar`, the
instance arrays of `TB` (`Pmod = TB.pr`, `Pm1 = TB.pr - 1`, `Gpr = TB.gr`, `DLW = TB.dw`), and the
record base `rb` at the program's declared width. -/
noncomputable def pointCtx (params : List (String × Nat)) (tanf tbar : Nat → Nat) (TB : Tables)
    (rb : Nat) : Ctx :=
  { vars := natEnv params
    arrs := [ ("Tanf", fun j => ((tanf j : Nat) : ℂ)), ("Tbar", fun j => ((tbar j : Nat) : ℂ))
            , ("Pmod", fun j => ((TB.pr j : Nat) : ℂ)), ("Pm1", fun j => ((TB.pr j - 1 : Nat) : ℂ))
            , ("Gpr", fun j => ((TB.gr j : Nat) : ℂ)), ("DLW", fun j => ((TB.dw j : Nat) : ℂ)) ]
    rbase := rb }

section ctx
variable {params : List (String × Nat)} {tanf tbar : Nat → Nat} {TB : Tables} {rb : Nat}

theorem pointCtx_vars : (pointCtx params tanf tbar TB rb).vars = natEnv params := rfl

theorem pointCtx_rbase : (pointCtx params tanf tbar TB rb).recBase = rb := rfl

theorem lookup_Tanf (j : Nat) :
    (pointCtx params tanf tbar TB rb).lookupArr "Tanf" j = ((tanf j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, pointCtx]

theorem lookup_Tbar (j : Nat) :
    (pointCtx params tanf tbar TB rb).lookupArr "Tbar" j = ((tbar j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, pointCtx]

theorem lookup_Pmod (j : Nat) :
    (pointCtx params tanf tbar TB rb).lookupArr "Pmod" j = ((TB.pr j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, pointCtx]

theorem lookup_Pm1 (j : Nat) :
    (pointCtx params tanf tbar TB rb).lookupArr "Pm1" j = ((TB.pr j - 1 : Nat) : ℂ) := by
  simp [Ctx.lookupArr, pointCtx]

theorem lookup_Gpr (j : Nat) :
    (pointCtx params tanf tbar TB rb).lookupArr "Gpr" j = ((TB.gr j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, pointCtx]

theorem lookup_DLW (j : Nat) :
    (pointCtx params tanf tbar TB rb).lookupArr "DLW" j = ((TB.dw j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, pointCtx]

/-- a point's context carries its instance tables. -/
theorem pointCtx_tables : TB.At (pointCtx params tanf tbar TB rb) :=
  ⟨lookup_Pmod, lookup_Gpr, lookup_DLW⟩

end ctx

/-- the variables of a point read off the names of `S`: a lookup of a name outside `S` -/
theorem find_natEnv_off (S : List String) (s : String) (hs : s ∉ S) :
    ∀ l : List (String × Nat), (natEnv l).find? (fun p => p.1 == s) =
      (natEnv (l.filter (fun p => !S.contains p.1))).find? (fun p => p.1 == s) := by
  intro l
  induction l with
  | nil => rfl
  | cons q t ih =>
    by_cases hq : S.contains q.1 = true
    · have hne : (q.1 == s) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        exact hs (List.contains_iff_mem.mp hq)
      simp only [natEnv, List.map_cons, List.find?_cons, hne, List.filter_cons, hq,
        Bool.not_true, Bool.false_eq_true, ite_false] at ih ⊢
      exact ih
    · simp only [natEnv, List.map_cons, List.find?_cons, List.filter_cons, hq, Bool.not_false,
        ite_true] at ih ⊢
      cases q.1 == s <;> simp only [ih]

/-- two contexts of points whose variables agree off `S` (the same list once the names of `S`
are dropped), over the same tables, agree off `S`: a clause that reads no name of `S` holds at
one exactly when it holds at the other (`PrimesFramed.holds_agree`). -/
theorem ag_pointCtx (S : List String) {p1 p2 : List (String × Nat)} {tanf tbar : Nat → Nat}
    {TB : Tables} {rb1 rb2 : Nat}
    (h : p1.filter (fun p => !S.contains p.1) = p2.filter (fun p => !S.contains p.1)) :
    OnePrimeFramed.Subst.Ag S (pointCtx p1 tanf tbar TB rb1) (pointCtx p2 tanf tbar TB rb2) := by
  refine ⟨fun s hs ↦ ?_, rfl, rfl⟩
  simp only [Ctx.lookupVar, pointCtx, find_natEnv_off S s hs p1, find_natEnv_off S s hs p2, h]

/-! ## §2  The loop-3 block functions over instance tables (`w3 = 3`, `W3b = 7`, width 22) -/

/-- the `lookup3aVal(w3, i, j, k, addr)` value at `w3 = 3` -/
noncomputable def v3a (TB : Tables) (i j k a : Nat) : Nat :=
  ((a % 2 ^ 3 * 2 ^ (k * 3)) % TB.pr i * ((TB.gr i) ^ ((a / 2 ^ 3) * 2 ^ (j * 3)) % TB.pr i))
    % TB.pr i

/-- the `lookup3aInvVal(w3, i, j, k, addr)` value at `w3 = 3` -/
noncomputable def v3inv (TB : Tables) (i j k a : Nat) : Nat :=
  ((a % 2 ^ 3 * 2 ^ (k * 3)) % TB.pr i *
    (((TB.gr i) ^ (TB.pr i - 2) % TB.pr i) ^ ((a / 2 ^ 3) * 2 ^ (j * 3)) % TB.pr i)) % TB.pr i

/-- L3c block of prime `i`: `lookup3cVal(i, addr)` -/
noncomputable def f3c (TB : Tables) (i a : Nat) : Nat := TB.gr i ^ a % TB.pr i

/-- L3a block `q = j*7 + k`: the negated loop-3 window `(2^22 - (p - v) % p) % 2^22` -/
noncomputable def f3a (TB : Tables) (i q a : Nat) : Nat :=
  (2 ^ 22 - (TB.pr i - v3a TB i (q / 7) (q % 7) a) % TB.pr i) % 2 ^ 22

/-- the coherent pair's cube-1 word at `idx = t*14 + r`: the inverse window for `r < 7`, the
negated forward window `(p - v) % p` for `r ≥ 7` -/
noncomputable def f3b1 (TB : Tables) (i idx a : Nat) : Nat :=
  if idx % 14 < 7 then v3inv TB i (idx / 14) (idx % 14) a
  else (TB.pr i - v3a TB i (idx / 14) (idx % 14 - 7) a) % TB.pr i

/-- L3b block `q = 2*idx + cube`: cube 1 is `f3b1`, cube 0 its complement `(2^22 - (p - ·))` -/
noncomputable def f3b (TB : Tables) (i q a : Nat) : Nat :=
  if q % 2 = 1 then f3b1 TB i (q / 2) a else (2 ^ 22 - (TB.pr i - f3b1 TB i (q / 2) a)) % 2 ^ 22

section blocks
variable (TB : Tables)

theorem v3a_lt {i : Nat} (hp : 0 < TB.pr i) (j k a : Nat) : v3a TB i j k a < TB.pr i :=
  Nat.mod_lt _ hp

theorem v3inv_lt {i : Nat} (hp : 0 < TB.pr i) (j k a : Nat) : v3inv TB i j k a < TB.pr i :=
  Nat.mod_lt _ hp

theorem f3b1_lt {i : Nat} (hp : 0 < TB.pr i) (idx a : Nat) : f3b1 TB i idx a < TB.pr i := by
  unfold f3b1
  split_ifs
  · exact v3inv_lt TB hp _ _ _
  · exact Nat.mod_lt _ hp

theorem f3b_c1 (i idx a : Nat) : f3b TB i (2 * idx + 1) a = f3b1 TB i idx a := by
  unfold f3b
  rw [ite_eq_left (show (2 * idx + 1) % 2 = 1 by omega), show (2 * idx + 1) / 2 = idx by omega]

theorem f3b_c0 (i idx a : Nat) :
    f3b TB i (2 * idx) a = (2 ^ 22 - (TB.pr i - f3b1 TB i idx a)) % 2 ^ 22 := by
  unfold f3b
  rw [ite_eq_right (show ¬ (2 * idx % 2 = 1) by omega), show 2 * idx / 2 = idx by omega]

theorem f3b1_lo (i t r a : Nat) (hr : r < 7) : f3b1 TB i (t * 14 + r) a = v3inv TB i t r a := by
  unfold f3b1
  rw [ite_eq_left (show (t * 14 + r) % 14 < 7 by omega), show (t * 14 + r) / 14 = t by omega,
    show (t * 14 + r) % 14 = r by omega]

theorem f3b1_hi (i t r a : Nat) (hr : r < 7) :
    f3b1 TB i (t * 14 + 7 + r) a = (TB.pr i - v3a TB i t r a) % TB.pr i := by
  unfold f3b1
  rw [ite_eq_right (show ¬ ((t * 14 + 7 + r) % 14 < 7) by omega),
    show (t * 14 + 7 + r) / 14 = t by omega, show (t * 14 + 7 + r) % 14 - 7 = r by omega]

end blocks

/-! ## §3  Contexts that carry a point's tables -/

/-- a context carries a point's constructed tables `tanf`/`tbar` and its instance tables `TB` -/
structure GoodAt (tanf tbar : Nat → Nat) (TB : Tables) (c : Ctx) : Prop where
  tanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ)
  tbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : Nat) : ℂ)
  tab : TB.At c

theorem GoodAt.wv {tanf tbar : Nat → Nat} {TB : Tables} {c : Ctx} (h : GoodAt tanf tbar TB c)
    (s : String) (x : ℂ) : GoodAt tanf tbar TB (c.withVar s x) :=
  ⟨h.tanf, h.tbar, h.tab⟩

/-- a point's context carries the point's tables. -/
theorem goodAt_pointCtx (params : List (String × Nat)) (tanf tbar : Nat → Nat) (TB : Tables)
    (rb : Nat) : GoodAt tanf tbar TB (pointCtx params tanf tbar TB rb) :=
  ⟨lookup_Tanf, lookup_Tbar, pointCtx_tables⟩

/-! ## §4  `lookup3aInvVal` over instance tables -/

/-- `lookup3aInvVal` over `gDefs` at a context carrying instance tables `TB` (as
`WitnessTablesAt.lookup3aInv_gval` at the witness point's tables). -/
theorem lookup3aInv_gval (TB : Tables) (F : Nat) (c : Ctx) (htab : TB.At c) (W I J K A : SExpr)
    (w i j k a : Nat) (hp : 1 < TB.pr i)
    (hw : SExpr.evalF gDefs (F + 5) c W = (w : ℂ))
    (hi : SExpr.evalF gDefs (F + 5) c I = (i : ℂ))
    (hj : SExpr.evalF gDefs (F + 5) c J = (j : ℂ))
    (hk : SExpr.evalF gDefs (F + 5) c K = (k : ℂ))
    (ha : SExpr.evalF gDefs (F + 5) c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 6) c (.app "lookup3aInvVal" [W, I, J, K, A]) =
      (((a % 2 ^ w * 2 ^ (k * w)) % TB.pr i *
        (((TB.gr i) ^ (TB.pr i - 2) % TB.pr i) ^ ((a / 2 ^ w) * 2 ^ (j * w)) % TB.pr i)) %
          TB.pr i : Nat) := by
  rw [evalF_app_any gDefs (F + 5) c "lookup3aInvVal" "lookup3aInvVal" [W, I, J, K, A] _
    g_inv_lookup]
  simp only [List.map_cons, List.map_nil, hw, hi, hj, hk, ha]
  let cc : Ctx := { c with vars := [("wW", (w : ℂ)), ("i", (i : ℂ)),
    ("j", (j : ℂ)), ("k", (k : ℂ)), ("addr", (a : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 5) cc _ = _
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vw (f : Nat) : SExpr.evalF gDefs f cc (.var "wW") = (w : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (a : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vj (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vk (f : Nat) : SExpr.evalF gDefs f cc (.var "k") = (k : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vp (f : Nat) : SExpr.evalF gDefs (f + 2) cc (.app "pAt" [.var "i"]) =
      ((TB.pr i : Nat) : ℂ) := pAt_app_value f cc (.var "i") i (vi _) TB.pr htab.1
  have vg (f : Nat) : SExpr.evalF gDefs (f + 2) cc (.app "gpAt" [.var "i"]) =
      ((TB.gr i : Nat) : ℂ) := gpAt_app_value f cc (.var "i") i (vi _) TB.gr htab.2.1
  have vtw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.var "wW") 2 w
    (evalF_lit_any _ _ _ _) (vw f)
  have vkw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.mul (.var "k") (.var "wW"))
    2 (k * w) (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ _ _ (vk f) (vw f))
  have vjw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.mul (.var "j") (.var "wW"))
    2 (j * w) (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ _ _ (vj f) (vw f))
  have vinv := modInv_app_value (F + 2) cc _ _ (TB.gr i) (TB.pr i) (vg (F + 1)) (vp (F + 1)) hp
  have vsh : SExpr.evalF gDefs (F + 4) cc (.shr (.var "addr") (.var "wW")) =
      ((a / 2 ^ w : Nat) : ℂ) :=
    valN_shr gDefs (F + 4) cc _ _ _ _ (va _) (vw _)
  have vpow := powMod_app_value (F + 4) cc _ _ _ ((TB.gr i) ^ (TB.pr i - 2) % TB.pr i)
    ((a / 2 ^ w) * 2 ^ (j * w)) (TB.pr i) vinv
    (evalF_mul_nat _ _ _ _ _ _ _ vsh (vjw _)) (vp (F + 2)) hp
  exact valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (va _) (vtw _) (Nat.two_pow_pos _))
      (vkw _)) (vp (F + 3)) (by omega)) vpow) (vp (F + 3)) (by omega)

end FormalRV.Audit.Gidney2025.PointContext
