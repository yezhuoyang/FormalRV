import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeArithmetic

/-! The discrete-log tables of the source: `dgAt(i, k) = DLG[i*mx + k]` and
`dhAt(i, k) = DLH[i*my + k]`.  The top `requires` states what they are: for every prime index
`i < P`, the entry for `k` is a logarithm, below `pAt(i) - 1`, of `baseG^(2^k) mod modN` (resp.
`baseH^(2^k)`) to the base `gpAt(i)` modulo `pAt(i)` (`top_table_powers`). -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareDlogTables
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)

/-- ★ **The instance's tables**: primes `Pmod`, generators `Gpr`, and the two logarithm tables
`DLG`, `DLH`, as functions. -/
structure Tables where
  pr : Nat → Nat
  gr : Nat → Nat
  dg : Nat → Nat
  dh : Nat → Nat

/-- A context carries the tables `T`. -/
def Tables.At (T : Tables) (c : Ctx) : Prop :=
  (∀ n, c.lookupArr "Pmod" n = ((T.pr n : ℕ) : ℂ)) ∧ (∀ n, c.lookupArr "Gpr" n = ((T.gr n : ℕ) : ℂ)) ∧
    (∀ n, c.lookupArr "DLG" n = ((T.dg n : ℕ) : ℂ)) ∧ (∀ n, c.lookupArr "DLH" n = ((T.dh n : ℕ) : ℂ))

/-- Binding a name keeps the tables. -/
theorem Tables.At.withVar {T : Tables} {c : Ctx} (h : T.At c) (x : String) (v : ℂ) :
    T.At (c.withVar x v) := h

/-- A two-index table read: `t[i*w + k]`. -/
theorem tableAt_app_value (name arr width : String) (F : Nat) (c : Ctx) (I K : SExpr) (i k wv : Nat)
    (hd : gDefs.find? (fun p ↦ p.1 == name) =
      some (name, ⟨["i", "k"], [], .idx arr (.add (.mul (.var "i") (.var width)) (.var "k"))⟩))
    (hw : width ≠ "i" ∧ width ≠ "k")
    (hi : SExpr.evalF gDefs (F + 1) c I = (i : ℂ))
    (hk : SExpr.evalF gDefs (F + 1) c K = (k : ℂ))
    (hwv : c.lookupVar width = (wv : ℂ)) (t : Nat → Nat)
    (hT : ∀ n, c.lookupArr arr n = ((t n : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (.app name [I, K]) = (t (i * wv + k) : ℂ) := by
  rw [evalF_app_any gDefs (F + 1) c name name _ _ hd]
  simp only [List.map_cons, List.map_nil, hi, hk]
  let cc : Ctx := { c with vars := [("i", (i : ℂ)), ("k", (k : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 1) cc _ = _
  have vi : SExpr.evalF gDefs (F + 1) cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vk : SExpr.evalF gDefs (F + 1) cc (.var "k") = (k : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vw : SExpr.evalF gDefs (F + 1) cc (.var width) = (wv : ℂ) := by
    simpa [cc, evalF_var_any, Ctx.lookupVar, Ne.symm hw.1, Ne.symm hw.2] using hwv
  have vidx := valN_add gDefs (F + 1) cc _ _ _ _ (valN_mul _ _ _ _ _ _ _ vi vw) vk
  rw [evalF_idx_any, vidx, toN_cast]
  exact hT _

theorem dgAt_app_value (F : Nat) (c : Ctx) (I K : SExpr) (i k mxv : Nat)
    (hi : SExpr.evalF gDefs (F + 1) c I = (i : ℂ))
    (hk : SExpr.evalF gDefs (F + 1) c K = (k : ℂ))
    (hmx : c.lookupVar "mx" = (mxv : ℂ)) (dg : Nat → Nat)
    (hDG : ∀ n, c.lookupArr "DLG" n = ((dg n : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (.app "dgAt" [I, K]) = (dg (i * mxv + k) : ℂ) :=
  tableAt_app_value "dgAt" "DLG" "mx" F c I K i k mxv rfl (by decide) hi hk hmx dg hDG

theorem dhAt_app_value (F : Nat) (c : Ctx) (I K : SExpr) (i k myv : Nat)
    (hi : SExpr.evalF gDefs (F + 1) c I = (i : ℂ))
    (hk : SExpr.evalF gDefs (F + 1) c K = (k : ℂ))
    (hmy : c.lookupVar "my" = (myv : ℂ)) (dh : Nat → Nat)
    (hDH : ∀ n, c.lookupArr "DLH" n = ((dh n : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (.app "dhAt" [I, K]) = (dh (i * myv + k) : ℂ) :=
  tableAt_app_value "dhAt" "DLH" "my" F c I K i k myv rfl (by decide) hi hk hmy dh hDH

/-- The table clause of the top row, at one table: entry `k` of prime `i` is below `pAt(i) - 1`
and is a logarithm of `b^(2^k) mod modN` modulo `pAt(i)` to the base `gpAt(i)`. -/
def entryTable (tbl base : String) : SProp' :=
  .and (.cmp .lt (.app tbl [.var "i", .var "k"]) (.sub (.app "pAt" [.var "i"]) (.lit 1)))
    (.cmp .eq (.app "powMod" [.app "gpAt" [.var "i"], .app tbl [.var "i", .var "k"],
        .app "pAt" [.var "i"]])
      (.mod (.app "powMod" [.var base, .pow (.lit 2) (.var "k"), .var "modN"])
        (.app "pAt" [.var "i"])))

theorem entryTable_iff (F : Nat) (c : Ctx) (tbl base : String) (i k b nv e : Nat)
    (pr gr : Nat → Nat)
    (hP : ∀ n, c.lookupArr "Pmod" n = ((pr n : ℕ) : ℂ))
    (hG : ∀ n, c.lookupArr "Gpr" n = ((gr n : ℕ) : ℂ))
    (hi : c.lookupVar "i" = (i : ℂ)) (hk : c.lookupVar "k" = (k : ℂ))
    (hb : c.lookupVar base = (b : ℂ)) (hn : c.lookupVar "modN" = (nv : ℂ)) (hn1 : 1 < nv)
    (hp1 : 1 < pr i)
    (he : ∀ f, SExpr.evalF gDefs (f + 2) c (.app tbl [.var "i", .var "k"]) = (e : ℂ)) :
    SProp'.holds gDefs (F + 3) c (entryTable tbl base) ↔
      e < pr i - 1 ∧ gr i ^ e % pr i = (b ^ (2 ^ k) % nv) % pr i := by
  have vi (f : Nat) : SExpr.evalF gDefs f c (.var "i") = (i : ℂ) := by rw [evalF_var_any, hi]
  have vk (f : Nat) : SExpr.evalF gDefs f c (.var "k") = (k : ℂ) := by rw [evalF_var_any, hk]
  have vb (f : Nat) : SExpr.evalF gDefs f c (.var base) = (b : ℂ) := by rw [evalF_var_any, hb]
  have vn (f : Nat) : SExpr.evalF gDefs f c (.var "modN") = (nv : ℂ) := by rw [evalF_var_any, hn]
  have vp (f : Nat) : SExpr.evalF gDefs (f + 2) c (.app "pAt" [.var "i"]) = (pr i : ℂ) :=
    ResourceProof.pAt_app_value f c (.var "i") i (vi _) pr hP
  have vg := HoarePrimeArithmetic.gpAt_app_value F c (.var "i") i (vi _) gr hG
  have vl := HoarePrimeArithmetic.powMod_app_value (F + 2) c _ _ _ (gr i) e (pr i) vg (he F)
    (vp F) hp1
  have vr := HoarePrimeArithmetic.powMod_app_value (F + 2) c _ _ _ b (2 ^ k) nv (vb _)
    (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (vk _)) (vn _) hn1
  have vm := valN_mod gDefs (F + 3) c _ _ _ _ vr (vp (F + 1)) (by omega)
  have vs := valN_sub gDefs (F + 3) c _ _ _ 1 (vp (F + 1)) (valN_lit _ _ _ _) (by omega)
  simp only [entryTable, SProp'.holds]
  change (CmpOp.rel .lt (toI (SExpr.evalF gDefs (F + 3) c _)) (toI (SExpr.evalF gDefs (F + 3) c _))
    ∧ CmpOp.rel .eq (toI (SExpr.evalF gDefs (F + 3) c _))
      (toI (SExpr.evalF gDefs (F + 3) c _))) ↔ _
  rw [he (F + 1), vs, vl, vm]
  simp only [CmpOp.rel, toI_cast, Nat.cast_lt, Nat.cast_inj]

/-- ★ **The table clause of the top row**, read off the parsed `requires`: every entry of both
tables is a logarithm below `p - 1` at every prime index `i < P`. -/
theorem top_table_powers (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (pr gr dg dh : Nat → Nat)
    (hP : ∀ n, c.lookupArr "Pmod" n = ((pr n : ℕ) : ℂ))
    (hG : ∀ n, c.lookupArr "Gpr" n = ((gr n : ℕ) : ℂ))
    (hDG : ∀ n, c.lookupArr "DLG" n = ((dg n : ℕ) : ℂ))
    (hDH : ∀ n, c.lookupArr "DLH" n = ((dh n : ℕ) : ℂ))
    (hp1 : ∀ i < v "P", 1 < pr i) (hn1 : 1 < v "modN")
    (htop : SProp'.holds gDefs (F + 3) c ResourceProof.gTopReq.requires) :
    (∀ i < v "P", ∀ k < v "mx", dg (i * v "mx" + k) < pr i - 1 ∧
      gr i ^ dg (i * v "mx" + k) % pr i = (v "baseG" ^ (2 ^ k) % v "modN") % pr i) ∧
    (∀ i < v "P", ∀ k < v "my", dh (i * v "my" + k) < pr i - 1 ∧
      gr i ^ dh (i * v "my" + k) % pr i = (v "baseH" ^ (2 ^ k) % v "modN") % pr i) := by
  have hs : SProp'.holds gDefs (F + 3) c
      (.and (.allLt "i" (.var "P") (.allLt "k" (.var "mx") (entryTable "dgAt" "baseG")))
        (.allLt "i" (.var "P") (.allLt "k" (.var "my") (entryTable "dhAt" "baseH")))) := by
    unfold ResourceProof.gTopReq at htop
    simp only [entryTable, SProp'.holds] at htop ⊢
    tauto
  have hp : toN (SExpr.evalF gDefs (F + 3) c (.var "P")) = v "P" := by
    simp [evalF_var_any, hv, toN_natCast]
  have hb (name : String) (hn : name ≠ "i") (i : Nat) :
      toN (SExpr.evalF gDefs (F + 3) (c.withVar "i" (i : ℂ)) (.var name)) = v name := by
    have hvar : (c.withVar "i" (i : ℂ)).lookupVar name = (v name : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar, hn, Ne.symm hn] using hv name
    rw [evalF_var_any, hvar, toN_natCast]
  have hik (i k : Nat) (name : String) (h1 : name ≠ "i") (h2 : name ≠ "k") :
      ((c.withVar "i" (i : ℂ)).withVar "k" (k : ℂ)).lookupVar name = (v name : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar, h1, h2, Ne.symm h1, Ne.symm h2] using hv name
  constructor
  · intro i hi k hk
    set ck := (c.withVar "i" (i : ℂ)).withVar "k" (k : ℂ)
    have hci : ck.lookupVar "i" = (i : ℂ) := by simp [ck, Ctx.withVar, Ctx.lookupVar]
    have hck : ck.lookupVar "k" = (k : ℂ) := by simp [ck, Ctx.withVar, Ctx.lookupVar]
    exact (entryTable_iff F ck "dgAt" "baseG" i k (v "baseG") (v "modN") _ pr gr hP hG hci hck
      (hik i k "baseG" (by decide) (by decide)) (hik i k "modN" (by decide) (by decide)) hn1
      (hp1 i hi) (fun f ↦ dgAt_app_value f ck _ _ i k (v "mx")
        (by rw [evalF_var_any, hci]) (by rw [evalF_var_any, hck])
        (hik i k "mx" (by decide) (by decide)) dg hDG)).mp
      (hs.1 i (by simpa only [hp] using hi) k (by simpa only [hb "mx" (by decide) i] using hk))
  · intro i hi k hk
    set ck := (c.withVar "i" (i : ℂ)).withVar "k" (k : ℂ)
    have hci : ck.lookupVar "i" = (i : ℂ) := by simp [ck, Ctx.withVar, Ctx.lookupVar]
    have hck : ck.lookupVar "k" = (k : ℂ) := by simp [ck, Ctx.withVar, Ctx.lookupVar]
    exact (entryTable_iff F ck "dhAt" "baseH" i k (v "baseH") (v "modN") _ pr gr hP hG hci hck
      (hik i k "baseH" (by decide) (by decide)) (hik i k "modN" (by decide) (by decide)) hn1
      (hp1 i hi) (fun f ↦ dhAt_app_value f ck _ _ i k (v "my")
        (by rw [evalF_var_any, hci]) (by rw [evalF_var_any, hck])
        (hik i k "my" (by decide) (by decide)) dh hDH)).mp
      (hs.2 i (by simpa only [hp] using hi) k (by simpa only [hb "my" (by decide) i] using hk))

#verify_clean tableAt_app_value
#verify_clean dgAt_app_value
#verify_clean dhAt_app_value
#verify_clean entryTable_iff
#verify_clean top_table_powers
end FormalRV.Audit.Gidney2025.HoareDlogTables
