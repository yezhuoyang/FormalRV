import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeArithmetic
import FormalRV.Shor.Witness.WindowProducts

/-!
# The source's window discrete-log table

This module reads the window discrete-log table of the source:
`dwAt(wW, i, j, a) = DLW[(i*W1 + j)*2^wW + a]` (`dwAt_app_value`), over the instance's tables `Tables`
(primes `Pmod`, generators `Gpr`, window table `DLW`). The top `requires` states what it holds: for every
prime index `i < P`, window `j < W1` and address `a < 2^w1`, the entry is a logarithm, below `pAt(i) - 1`,
of the window product `winProd(w1, mx, j, a)` (a number below `modN`) to the base `gpAt(i)` modulo `pAt(i)`
(`top_table_powers`). `winProd` evaluates to `FormalRV.Shor.Witness.winProd` (`winProd_app_value`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareDlogTables
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gBit_app_value)
open FormalRV.Shor.Witness (winExpG winExpH winProd)

/-- **The instance's tables**: primes `Pmod`, generators `Gpr`, and the window logarithm table
`DLW`, as functions. -/
structure Tables where
  pr : Nat → Nat
  gr : Nat → Nat
  dw : Nat → Nat

/-- A context carries the tables `T`. -/
def Tables.At (T : Tables) (c : Ctx) : Prop :=
  (∀ n, c.lookupArr "Pmod" n = ((T.pr n : ℕ) : ℂ)) ∧ (∀ n, c.lookupArr "Gpr" n = ((T.gr n : ℕ) : ℂ)) ∧
    (∀ n, c.lookupArr "DLW" n = ((T.dw n : ℕ) : ℂ))

/-- Binding a name keeps the tables. -/
theorem Tables.At.withVar {T : Tables} {c : Ctx} (h : T.At c) (x : String) (v : ℂ) :
    T.At (c.withVar x v) := h

/-- The window table read: `DLW[(i*W1 + j)*2^wW + a]`. -/
theorem dwAt_app_value (F : Nat) (c : Ctx) (W I J A : SExpr) (w i j a W1 : Nat)
    (hw : SExpr.evalF gDefs (F + 1) c W = (w : ℂ))
    (hi : SExpr.evalF gDefs (F + 1) c I = (i : ℂ))
    (hj : SExpr.evalF gDefs (F + 1) c J = (j : ℂ))
    (ha : SExpr.evalF gDefs (F + 1) c A = (a : ℂ))
    (hW1 : c.lookupVar "W1" = (W1 : ℂ)) (dw : Nat → Nat)
    (hDW : ∀ n, c.lookupArr "DLW" n = ((dw n : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (.app "dwAt" [W, I, J, A]) =
      (dw ((i * W1 + j) * 2 ^ w + a) : ℂ) := by
  have hd : gDefs.find? (fun p ↦ p.1 == "dwAt") =
      some ("dwAt", ⟨["wW", "i", "j", "a"], [],
        .idx "DLW" (.add (.mul (.add (.mul (.var "i") (.var "W1")) (.var "j"))
          (.pow (.lit 2) (.var "wW"))) (.var "a"))⟩) := rfl
  rw [evalF_app_any gDefs (F + 1) c "dwAt" "dwAt" _ _ hd]
  simp only [List.map_cons, List.map_nil, hw, hi, hj, ha]
  let cc : Ctx := { c with vars :=
    [("wW", (w : ℂ)), ("i", (i : ℂ)), ("j", (j : ℂ)), ("a", (a : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 1) cc _ = _
  have vw : SExpr.evalF gDefs (F + 1) cc (.var "wW") = (w : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vi : SExpr.evalF gDefs (F + 1) cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vj : SExpr.evalF gDefs (F + 1) cc (.var "j") = (j : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have va : SExpr.evalF gDefs (F + 1) cc (.var "a") = (a : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vW1 : SExpr.evalF gDefs (F + 1) cc (.var "W1") = (W1 : ℂ) := by
    simpa [cc, evalF_var_any, Ctx.lookupVar] using! hW1
  have vidx := evalF_add_nat gDefs (F + 1) cc _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vi vW1) vj)
      (valN_pow _ _ _ _ _ 2 w (evalF_lit_any _ _ _ _) vw)) va
  rw [evalF_idx_any, vidx, toN_natCast]
  exact hDW _

private def position : SExpr := .add (.mul (.var "j") (.var "wW")) (.var "b")

/-- `winBitG(wW, mxW, j, b)`: the weight of exponent bit `j*wW + b` in the `g` exponent. -/
private theorem winBitG_app_value (F : Nat) (c : Ctx) (W M J B : SExpr) (w mx j b : Nat)
    (hw : SExpr.evalF gDefs F c W = (w : ℂ)) (hm : SExpr.evalF gDefs F c M = (mx : ℂ))
    (hj : SExpr.evalF gDefs F c J = (j : ℂ)) (hb : SExpr.evalF gDefs F c B = (b : ℂ)) :
    SExpr.evalF gDefs (F + 1) c (.app "winBitG" [W, M, J, B]) =
      ((if j * w + b < mx then 2 ^ (j * w + b) else 0 : Nat) : ℂ) := by
  have hd : gDefs.find? (fun p ↦ p.1 == "winBitG") =
      some ("winBitG", ⟨["wW", "mxW", "j", "b"], [],
        .iteCmp .lt position (.var "mxW") (.pow (.lit 2) position) (.lit 0)⟩) := rfl
  rw [evalF_app_any gDefs F c "winBitG" "winBitG" _ _ hd]
  simp only [List.map_cons, List.map_nil, hw, hm, hj, hb]
  let cc : Ctx := { c with vars :=
    [("wW", (w : ℂ)), ("mxW", (mx : ℂ)), ("j", (j : ℂ)), ("b", (b : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs F cc _ = _
  have vw : SExpr.evalF gDefs F cc (.var "wW") = (w : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vm : SExpr.evalF gDefs F cc (.var "mxW") = (mx : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vj : SExpr.evalF gDefs F cc (.var "j") = (j : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vb : SExpr.evalF gDefs F cc (.var "b") = (b : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vpos : SExpr.evalF gDefs F cc position = ((j * w + b : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vj vw) vb
  exact valN_if_lt gDefs F cc _ _ _ _ (j * w + b) mx _ vpos vm
    (fun h ↦ by rw [ite_eq_left h]; exact valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vpos)
    (fun h ↦ by rw [ite_eq_right h]; exact evalF_lit_any _ _ _ _)

/-- `winBitH(wW, mxW, j, b)`: the weight of exponent bit `j*wW + b` in the `h` exponent; bits from
`m` on are padding of the last window. -/
private theorem winBitH_app_value (F : Nat) (c : Ctx) (W M J B : SExpr) (w mx j b m : Nat)
    (hw : SExpr.evalF gDefs F c W = (w : ℂ)) (hm : SExpr.evalF gDefs F c M = (mx : ℂ))
    (hj : SExpr.evalF gDefs F c J = (j : ℂ)) (hb : SExpr.evalF gDefs F c B = (b : ℂ))
    (hmm : c.lookupVar "m" = (m : ℂ)) :
    SExpr.evalF gDefs (F + 1) c (.app "winBitH" [W, M, J, B]) =
      (((if j * w + b < mx then 0 else 2 ^ (j * w + b - mx)) *
        (if j * w + b < m then 1 else 0) : Nat) : ℂ) := by
  have hd : gDefs.find? (fun p ↦ p.1 == "winBitH") =
      some ("winBitH", ⟨["wW", "mxW", "j", "b"], [],
        .mul (.iteCmp .lt position (.var "mxW") (.lit 0)
            (.pow (.lit 2) (.sub position (.var "mxW"))))
          (.iteCmp .lt position (.var "m") (.lit 1) (.lit 0))⟩) := rfl
  rw [evalF_app_any gDefs F c "winBitH" "winBitH" _ _ hd]
  simp only [List.map_cons, List.map_nil, hw, hm, hj, hb]
  let cc : Ctx := { c with vars :=
    [("wW", (w : ℂ)), ("mxW", (mx : ℂ)), ("j", (j : ℂ)), ("b", (b : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs F cc _ = _
  have vw : SExpr.evalF gDefs F cc (.var "wW") = (w : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vm : SExpr.evalF gDefs F cc (.var "mxW") = (mx : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vj : SExpr.evalF gDefs F cc (.var "j") = (j : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vb : SExpr.evalF gDefs F cc (.var "b") = (b : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vmm : SExpr.evalF gDefs F cc (.var "m") = (m : ℂ) := by
    simpa [cc, evalF_var_any, Ctx.lookupVar] using! hmm
  have vpos : SExpr.evalF gDefs F cc position = ((j * w + b : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vj vw) vb
  exact evalF_mul_nat _ _ _ _ _ _ _
    (valN_if_lt gDefs F cc _ _ _ _ (j * w + b) mx _ vpos vm
      (fun h ↦ by rw [ite_eq_left h]; exact evalF_lit_any _ _ _ _)
      (fun h ↦ by
        rw [ite_eq_right h]
        exact valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
          (valN_sub _ _ _ _ _ _ _ vpos vm (Nat.le_of_not_lt h))))
    (valN_if_lt gDefs F cc _ _ _ _ (j * w + b) m _ vpos vmm
      (fun h ↦ by rw [ite_eq_left h]; exact evalF_lit_any _ _ _ _)
      (fun h ↦ by rw [ite_eq_right h]; exact evalF_lit_any _ _ _ _))

private def selected (bitWeight : String) : SExpr :=
  .sum "b" (.var "wW") (.mul (.app "bit" [.var "a", .var "b"])
    (.app bitWeight [.var "wW", .var "mxW", .var "j", .var "b"]))

/-- `winProd(wW, mxW, j, a)` is the window product of the two bases modulo `modN`. -/
theorem winProd_app_value (F : Nat) (c : Ctx) (W M J A : SExpr) (w mx j a g h N m : Nat)
    (hw : SExpr.evalF gDefs (F + 3) c W = (w : ℂ))
    (hmx : SExpr.evalF gDefs (F + 3) c M = (mx : ℂ))
    (hj : SExpr.evalF gDefs (F + 3) c J = (j : ℂ))
    (ha : SExpr.evalF gDefs (F + 3) c A = (a : ℂ))
    (hg : c.lookupVar "baseG" = (g : ℂ)) (hh : c.lookupVar "baseH" = (h : ℂ))
    (hN : c.lookupVar "modN" = (N : ℂ)) (hm : c.lookupVar "m" = (m : ℂ)) (hN1 : 1 < N) :
    SExpr.evalF gDefs (F + 4) c (.app "winProd" [W, M, J, A]) =
      (winProd g h N w mx m j a : ℂ) := by
  have hd : gDefs.find? (fun p ↦ p.1 == "winProd") =
      some ("winProd", ⟨["wW", "mxW", "j", "a"], [],
        .mod (.mul (.app "powMod" [.var "baseG", selected "winBitG", .var "modN"])
          (.app "powMod" [.var "baseH", selected "winBitH", .var "modN"])) (.var "modN")⟩) := rfl
  rw [evalF_app_any gDefs (F + 3) c "winProd" "winProd" _ _ hd]
  simp only [List.map_cons, List.map_nil, hw, hmx, hj, ha]
  let cc : Ctx := { c with vars :=
    [("wW", (w : ℂ)), ("mxW", (mx : ℂ)), ("j", (j : ℂ)), ("a", (a : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 3) cc _ = _
  have vw (f : Nat) : SExpr.evalF gDefs f cc (.var "wW") = (w : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vg (f : Nat) : SExpr.evalF gDefs f cc (.var "baseG") = (g : ℂ) := by
    simpa [cc, evalF_var_any, Ctx.lookupVar] using! hg
  have vh (f : Nat) : SExpr.evalF gDefs f cc (.var "baseH") = (h : ℂ) := by
    simpa [cc, evalF_var_any, Ctx.lookupVar] using! hh
  have vN (f : Nat) : SExpr.evalF gDefs f cc (.var "modN") = (N : ℂ) := by
    simpa [cc, evalF_var_any, Ctx.lookupVar] using! hN
  have vb (b f : Nat) : SExpr.evalF gDefs f (cc.withVar "b" (b : ℂ)) (.var "b") = (b : ℂ) := by
    simp [evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have vin (b f : Nat) (name : String) (val : Nat) (hval : cc.lookupVar name = (val : ℂ))
      (hne : name ≠ "b") :
      SExpr.evalF gDefs f (cc.withVar "b" (b : ℂ)) (.var name) = (val : ℂ) := by
    rw [evalF_var_any]
    simpa [Ctx.withVar, Ctx.lookupVar, hne, Ne.symm hne] using! hval
  have cw : cc.lookupVar "wW" = (w : ℂ) := by simp [cc, Ctx.lookupVar]
  have cmx : cc.lookupVar "mxW" = (mx : ℂ) := by simp [cc, Ctx.lookupVar]
  have cj : cc.lookupVar "j" = (j : ℂ) := by simp [cc, Ctx.lookupVar]
  have ca : cc.lookupVar "a" = (a : ℂ) := by simp [cc, Ctx.lookupVar]
  have cm (b : Nat) : (cc.withVar "b" (b : ℂ)).lookupVar "m" = (m : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar] using! hm
  have hbit (b : Nat) := gBit_app_value (F + 1) (cc.withVar "b" (b : ℂ)) (.var "a") (.var "b")
    a b (vin b _ "a" a ca (by decide)) (vb b _)
  have hsG : SExpr.evalF gDefs (F + 2) cc (selected "winBitG") = (winExpG w mx j a : ℂ) := by
    rw [selected, valN_sum gDefs (F + 2) cc "b" _ _ w
      (fun b ↦ (if a.testBit b then 1 else 0) * (if j * w + b < mx then 2 ^ (j * w + b) else 0))
      (vw _) (fun b _ ↦ evalF_mul_nat _ _ _ _ _ _ _ (hbit b)
        (winBitG_app_value (F + 1) (cc.withVar "b" (b : ℂ)) _ _ _ _ w mx j b
          (vin b _ "wW" w cw (by decide)) (vin b _ "mxW" mx cmx (by decide))
          (vin b _ "j" j cj (by decide)) (vb b _))),
      foldl_range_add_eq_sum]
    rfl
  have hsH : SExpr.evalF gDefs (F + 2) cc (selected "winBitH") = (winExpH w mx m j a : ℂ) := by
    rw [selected, valN_sum gDefs (F + 2) cc "b" _ _ w
      (fun b ↦ (if a.testBit b then 1 else 0) *
        ((if j * w + b < mx then 0 else 2 ^ (j * w + b - mx)) * (if j * w + b < m then 1 else 0)))
      (vw _) (fun b _ ↦ evalF_mul_nat _ _ _ _ _ _ _ (hbit b)
        (winBitH_app_value (F + 1) (cc.withVar "b" (b : ℂ)) _ _ _ _ w mx j b m
          (vin b _ "wW" w cw (by decide)) (vin b _ "mxW" mx cmx (by decide))
          (vin b _ "j" j cj (by decide)) (vb b _) (cm b))),
      foldl_range_add_eq_sum]
    rfl
  exact valN_mod gDefs (F + 3) cc _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _
      (HoarePrimeArithmetic.powMod_app_value (F + 2) cc _ _ _ g _ N (vg _) hsG (vN _) hN1)
      (HoarePrimeArithmetic.powMod_app_value (F + 2) cc _ _ _ h _ N (vh _) hsH (vN _) hN1))
    (vN _) (by omega)

/-- The bound clause of the top row at one entry: the logarithm is below `pAt(i) - 1`. -/
def entryBound : SProp' :=
  .cmp .lt (.app "dwAt" [.var "w1", .var "i", .var "j", .var "a"])
    (.sub (.app "pAt" [.var "i"]) (.lit 1))

/-- The law clause of the top row at one entry: the entry is a logarithm of the window product
modulo `pAt(i)` to the base `gpAt(i)`. -/
def entryLaw : SProp' :=
  .cmp .eq (.app "powMod" [.app "gpAt" [.var "i"],
      .app "dwAt" [.var "w1", .var "i", .var "j", .var "a"], .app "pAt" [.var "i"]])
    (.mod (.app "winProd" [.var "w1", .var "mx", .var "j", .var "a"]) (.app "pAt" [.var "i"]))

/-- A clause at every prime index, window and address. -/
def allEntries (body : SProp') : SProp' :=
  .allLt "i" (.var "P") (.allLt "j" (.var "W1") (.allLt "a" (.pow (.lit 2) (.var "w1")) body))

/-- The values the two entry clauses read, at a context that binds `i`, `j`, `a`. -/
structure EntryCtx (c : Ctx) (T : Tables) (i j a W1 w mx m g h N : Nat) : Prop where
  tab : T.At c
  i : c.lookupVar "i" = (i : ℂ)
  j : c.lookupVar "j" = (j : ℂ)
  a : c.lookupVar "a" = (a : ℂ)
  W1 : c.lookupVar "W1" = (W1 : ℂ)
  w1 : c.lookupVar "w1" = (w : ℂ)
  mx : c.lookupVar "mx" = (mx : ℂ)
  m : c.lookupVar "m" = (m : ℂ)
  baseG : c.lookupVar "baseG" = (g : ℂ)
  baseH : c.lookupVar "baseH" = (h : ℂ)
  modN : c.lookupVar "modN" = (N : ℂ)

theorem entryBound_iff (F : Nat) (c : Ctx) (T : Tables) (i j a W1 w mx m g h N : Nat)
    (hc : EntryCtx c T i j a W1 w mx m g h N) (hp1 : 1 < T.pr i) :
    SProp'.holds gDefs (F + 3) c entryBound ↔ T.dw ((i * W1 + j) * 2 ^ w + a) < T.pr i - 1 := by
  have vi (f : Nat) : SExpr.evalF gDefs f c (.var "i") = (i : ℂ) := by rw [evalF_var_any, hc.i]
  have vd := dwAt_app_value (F + 1) c (.var "w1") (.var "i") (.var "j") (.var "a") w i j a W1
    (valN_var _ _ _ _ _ hc.w1) (vi _) (valN_var _ _ _ _ _ hc.j) (valN_var _ _ _ _ _ hc.a)
    hc.W1 T.dw hc.tab.2.2
  have vs := valN_sub gDefs (F + 3) c _ _ _ 1
    (ResourceProof.pAt_app_value (F + 1) c (.var "i") i (vi _) T.pr hc.tab.1) (evalF_lit_any _ _ _ _)
    (by omega)
  exact ⟨lt_of_holds gDefs (F + 3) c _ _ _ _ vd vs, holds_lt gDefs (F + 3) c _ _ _ _ vd vs⟩

theorem entryLaw_iff (F : Nat) (c : Ctx) (T : Tables) (i j a W1 w mx m g h N : Nat)
    (hc : EntryCtx c T i j a W1 w mx m g h N) (hp1 : 1 < T.pr i) (hn1 : 1 < N) :
    SProp'.holds gDefs (F + 4) c entryLaw ↔
      T.gr i ^ T.dw ((i * W1 + j) * 2 ^ w + a) % T.pr i = winProd g h N w mx m j a % T.pr i := by
  have vi (f : Nat) : SExpr.evalF gDefs f c (.var "i") = (i : ℂ) := by rw [evalF_var_any, hc.i]
  have vp (f : Nat) : SExpr.evalF gDefs (f + 2) c (.app "pAt" [.var "i"]) = (T.pr i : ℂ) :=
    ResourceProof.pAt_app_value f c (.var "i") i (vi _) T.pr hc.tab.1
  have vd := dwAt_app_value (F + 1) c (.var "w1") (.var "i") (.var "j") (.var "a") w i j a W1
    (valN_var _ _ _ _ _ hc.w1) (vi _) (valN_var _ _ _ _ _ hc.j) (valN_var _ _ _ _ _ hc.a)
    hc.W1 T.dw hc.tab.2.2
  have vl := HoarePrimeArithmetic.powMod_app_value (F + 3) c _ _ _ (T.gr i) _ (T.pr i)
    (HoarePrimeArithmetic.gpAt_app_value (F + 1) c (.var "i") i (vi _) T.gr hc.tab.2.1) vd
    (vp (F + 1)) hp1
  have vw := winProd_app_value F c (.var "w1") (.var "mx") (.var "j") (.var "a") w mx j a g h N m
    (valN_var _ _ _ _ _ hc.w1) (valN_var _ _ _ _ _ hc.mx) (valN_var _ _ _ _ _ hc.j)
    (valN_var _ _ _ _ _ hc.a) hc.baseG hc.baseH hc.modN hc.m hn1
  have vm := valN_mod gDefs (F + 4) c _ _ _ _ vw (vp (F + 2)) (by omega)
  exact ⟨eq_of_holds gDefs (F + 4) c _ _ _ _ vl vm, holds_eq gDefs (F + 4) c _ _ _ _ vl vm⟩

/-- The context of one entry under the three binders of a table clause. -/
theorem entryCtx_of (c : Ctx) (T : Tables) (v : String → Nat) (hT : T.At c)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (i j a : Nat) :
    EntryCtx (((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).withVar "a" (a : ℂ)) T i j a
      (v "W1") (v "w1") (v "mx") (v "m") (v "baseG") (v "baseH") (v "modN") := by
  have rest (name : String) (h1 : name ≠ "i") (h2 : name ≠ "j") (h3 : name ≠ "a") :
      (((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).withVar "a" (a : ℂ)).lookupVar name =
        (v name : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3] using! hv name
  exact
    { tab := hT
      i := by simp [Ctx.withVar, Ctx.lookupVar]
      j := by simp [Ctx.withVar, Ctx.lookupVar]
      a := by simp [Ctx.withVar, Ctx.lookupVar]
      W1 := rest "W1" (by decide) (by decide) (by decide)
      w1 := rest "w1" (by decide) (by decide) (by decide)
      mx := rest "mx" (by decide) (by decide) (by decide)
      m := rest "m" (by decide) (by decide) (by decide)
      baseG := rest "baseG" (by decide) (by decide) (by decide)
      baseH := rest "baseH" (by decide) (by decide) (by decide)
      modN := rest "modN" (by decide) (by decide) (by decide) }

/-- A table clause holds at every entry in range, read off its three binders. -/
theorem allEntries_at (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (body : SProp')
    (h : SProp'.holds gDefs F c (allEntries body))
    (i j a : Nat) (hi : i < v "P") (hj : j < v "W1") (ha : a < 2 ^ v "w1") :
    SProp'.holds gDefs F (((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).withVar "a" (a : ℂ))
      body := by
  have hci (name : String) (hn : name ≠ "i") :
      (c.withVar "i" (i : ℂ)).lookupVar name = (v name : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar, hn, Ne.symm hn] using! hv name
  have hcj (name : String) (h1 : name ≠ "i") (h2 : name ≠ "j") :
      ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).lookupVar name = (v name : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar, h1, h2, Ne.symm h1, Ne.symm h2] using! hv name
  refine h i ?_ j ?_ a ?_
  · rw [valN_toN (valN_var _ _ _ _ _ (hv "P"))]; exact hi
  · rw [valN_toN (valN_var _ _ _ _ _ (hci "W1" (by decide)))]; exact hj
  · rw [valN_toN (valN_pow _ _ _ _ _ 2 (v "w1") (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hcj "w1" (by decide) (by decide))))]
    exact ha

/-- **The table clauses of the top row**, read off the parsed `requires`: every entry of the
window table is a logarithm of its window product, below `p - 1`, at every prime index `i < P`. -/
theorem top_table_powers (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c)
    (hp1 : ∀ i < v "P", 1 < T.pr i) (hn1 : 1 < v "modN")
    (htop : SProp'.holds gDefs (F + 4) c ResourceProof.gTopReq.requires) :
    ∀ i < v "P", ∀ j < v "W1", ∀ a < 2 ^ v "w1",
      T.dw ((i * v "W1" + j) * 2 ^ v "w1" + a) < T.pr i - 1 ∧
      T.gr i ^ T.dw ((i * v "W1" + j) * 2 ^ v "w1" + a) % T.pr i =
        winProd (v "baseG") (v "baseH") (v "modN") (v "w1") (v "mx") (v "m") j a % T.pr i := by
  have hs : SProp'.holds gDefs (F + 4) c (.and (allEntries entryBound) (allEntries entryLaw)) := by
    unfold ResourceProof.gTopReq at htop
    simp only [allEntries, entryBound, entryLaw, SProp'.holds] at htop ⊢
    tauto
  intro i hi j hj a ha
  have hc := entryCtx_of c T v hT hv i j a
  exact ⟨(entryBound_iff (F + 1) _ T i j a _ _ _ _ _ _ _ hc (hp1 i hi)).mp
      (allEntries_at _ c v hv _ hs.1 i j a hi hj ha),
    (entryLaw_iff F _ T i j a _ _ _ _ _ _ _ hc (hp1 i hi) hn1).mp
      (allEntries_at _ c v hv _ hs.2 i j a hi hj ha)⟩

#verify_clean dwAt_app_value
#verify_clean winProd_app_value
#verify_clean entryBound_iff
#verify_clean entryLaw_iff
#verify_clean allEntries_at
#verify_clean top_table_powers
end FormalRV.Audit.Gidney2025.HoareDlogTables
