import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.Model
import FormalRV.Audit.IonQ.Semantic.Composition.Top
import FormalRV.Audit.IonQ.Semantic.Success.ReadoutOracle
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# The curve for the model the runs define

`hcurve` of `MeanSuccess` asks that, on the pairs of scalars with every window exact, the data
after the windows be the same exactly when the group elements are.  For the model the runs define
(`Model.iqMdl`) a point addition's window is exact when it computes the reduced affine sum of the
table's entry (`Model.AddExact`), so `hcurve` is a statement about the tables and the curve.

* `iqWt`, `iqVal`, `iqChunk`: the weight of a read bit in the scalar `a + dlog·b` (the readout
  reads each register's bits reversed), the scalar of the read bits, of a window's address;
  `iqVal_expWord`: the exponent word stands for `a + dlog·b`; `iqVal_succ`: one window more;
* `ptData_testBit`, `ptData_inj`: the data of a point and its bits;
* `firstNx_pt`: the first lookup leaves the table's point; `affSum_add`: the reduced affine sum
  of two points with different `x` is their sum on a curve with `a₁ = a₂ = a₃ = 0`
  (`WeierstrassCurve.Affine.Point.add_of_X_ne`);
* `TablesOk`: the tables hold the multiples `c·G` of a generator, `c` the scalar of the address;
* `iq_traj`: on exact windows the data is the point the read bits stand for; `iq_curve`: `hcurve`
  for `iqMdl`, from `TablesOk`, a prime modulus and a generator of order `ordR`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Exact

open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.IonQ.Driver (iqQ iqR0 iqNE iqNA iqRb iqXw iqAnc iqCtl IqModel iqWid iqExact
  iqData)
open FormalRV.Audit.Shared.Semiclassical (blkPos trData trExact)
open FormalRV.Audit.Shared.MeasAdder (regVal regVal_testBit regVal_lt regVal_succ regVal_eq_mod)
open FormalRV.Audit.IonQ.Success (Pair expWord)
open FormalRV.Symbolic (tableOf)
open FormalRV.Framework (bitReverseVal_lt)

/-! ## The scalar the read bits stand for -/

/-- The weight of read bit `i` in the scalar `a + dlog·b`: the first register's bits reversed in
the first `iqNA` read bits, then the second register's, times `dlog`. -/
def iqWt (v : String → Nat) (i : Nat) : Nat :=
  if i < iqNA v then 2 ^ (iqNA v - 1 - i) else v "dlog" * 2 ^ (iqNE v - iqNA v - 1 - (i - iqNA v))

/-- The scalar the first `n` read bits of the word `E` stand for. -/
def iqVal (v : String → Nat) (n E : Nat) : Nat :=
  ∑ i ∈ Finset.range n, if E.testBit i then iqWt v i else 0

/-- The scalar window `k`'s address `a` stands for. -/
def iqChunk (v : String → Nat) (k a : Nat) : Nat :=
  ∑ j ∈ Finset.range (iqWid v k), if a.testBit j then iqWt v (blkPos (iqWid v) k + j) else 0

/-- The table index of window `k` at the address `0`. -/
def iqOff (v : String → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => 2 ^ v "w0" + m * 2 ^ v "wWin"

/-- The bits of a word below `n`, as a sum. -/
theorem sum_testBit (x n : Nat) :
    (∑ j ∈ Finset.range n, if x.testBit j then 2 ^ j else 0) = x % 2 ^ n := by
  have h : ∀ n, (∑ j ∈ Finset.range n, if x.testBit j then 2 ^ j else 0) =
      regVal 0 n (fun j ↦ x.testBit j) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [Finset.sum_range_succ, ih, regVal_succ, Nat.zero_add]
  rw [h, regVal_eq_mod (fun i _ ↦ by rw [Nat.zero_add])]

/-- **The two registers' bits, reversed and weighted, sum to `a + dlog·b`.** -/
theorem val_split (n1 n2 dlog a b : Nat) (ha : a < 2 ^ n1) (hb : b < 2 ^ n2) :
    (∑ i ∈ Finset.range (n1 + n2),
      if (FormalRV.QParamSpec.CorpusShor.revN n1 a +
          2 ^ n1 * FormalRV.QParamSpec.CorpusShor.revN n2 b).testBit i then
        (if i < n1 then 2 ^ (n1 - 1 - i) else dlog * 2 ^ (n2 - 1 - (i - n1))) else 0) =
      a + dlog * b := by
  have hra : FormalRV.QParamSpec.CorpusShor.revN n1 a < 2 ^ n1 := by
    rw [FormalRV.QParamSpec.CorpusShor.revN_eq_bitReverseVal]; exact bitReverseVal_lt _ _
  rw [Finset.sum_range_add]
  have h1 : (∑ i ∈ Finset.range n1,
      if (FormalRV.QParamSpec.CorpusShor.revN n1 a +
          2 ^ n1 * FormalRV.QParamSpec.CorpusShor.revN n2 b).testBit i then
        (if i < n1 then 2 ^ (n1 - 1 - i) else dlog * 2 ^ (n2 - 1 - (i - n1))) else 0) = a := by
    calc _ = ∑ i ∈ Finset.range n1, (fun j ↦ if a.testBit j then 2 ^ j else 0) (n1 - 1 - i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := Finset.mem_range.mp hi
          rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hra, ite_eq_left hi',
            FormalRV.QParamSpec.CorpusShor.testBit_revN _ _ _ hi', ite_eq_left hi']
      _ = a := by rw [Finset.sum_range_reflect (fun j ↦ if a.testBit j then 2 ^ j else 0) n1,
            sum_testBit, Nat.mod_eq_of_lt ha]
  have h2 : (∑ j ∈ Finset.range n2,
      if (FormalRV.QParamSpec.CorpusShor.revN n1 a +
          2 ^ n1 * FormalRV.QParamSpec.CorpusShor.revN n2 b).testBit (n1 + j) then
        (if n1 + j < n1 then 2 ^ (n1 - 1 - (n1 + j))
          else dlog * 2 ^ (n2 - 1 - (n1 + j - n1))) else 0) = dlog * b := by
    calc _ = dlog * ∑ j ∈ Finset.range n2,
          (fun i ↦ if b.testBit i then 2 ^ i else 0) (n2 - 1 - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' := Finset.mem_range.mp hj
          rw [Nat.add_comm (FormalRV.QParamSpec.CorpusShor.revN n1 a),
            Nat.testBit_two_pow_mul_add _ hra, ite_eq_right (show ¬ (n1 + j < n1) by omega),
            show n1 + j - n1 = j by omega, FormalRV.QParamSpec.CorpusShor.testBit_revN _ _ _ hj',
            ite_eq_right (show ¬ (n1 + j < n1) by omega)]
          by_cases hb' : b.testBit (n2 - 1 - j) <;> simp [hb']
      _ = dlog * b := by
          rw [Finset.sum_range_reflect (fun i ↦ if b.testBit i then 2 ^ i else 0) n2,
            sum_testBit, Nat.mod_eq_of_lt hb]
  rw [h1, h2]

/-- **The exponent word stands for `a + dlog·b`.** -/
theorem iqVal_expWord (v : String → Nat) (hNA : iqNA v ≤ iqNE v)
    (e : Pair (iqNA v) (iqNE v - iqNA v)) :
    iqVal v (iqNE v) (expWord (iqNA v) (iqNE v - iqNA v) e) = e.1.val + v "dlog" * e.2.val := by
  have h := val_split (iqNA v) (iqNE v - iqNA v) (v "dlog") e.1.val e.2.val e.1.isLt e.2.isLt
  unfold iqVal iqWt expWord
  rw [show Finset.range (iqNE v) = Finset.range (iqNA v + (iqNE v - iqNA v)) by congr 1; omega]
  exact h

/-- The read bits below `n` of a word cut above them. -/
theorem iqVal_mod (v : String → Nat) {n n' : Nat} (h : n ≤ n') (E : Nat) :
    iqVal v n (E % 2 ^ n') = iqVal v n E := by
  unfold iqVal
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.testBit_mod_two_pow, decide_eq_true (by have := Finset.mem_range.mp hi; omega),
    Bool.true_and]

/-- **One window more**: the scalar of the read bits grows by the window's address. -/
theorem iqVal_succ (v : String → Nat) (k E : Nat) :
    iqVal v (blkPos (iqWid v) (k + 1)) E =
      iqVal v (blkPos (iqWid v) k) E + iqChunk v k (E / 2 ^ blkPos (iqWid v) k) := by
  unfold iqVal iqChunk
  rw [show blkPos (iqWid v) (k + 1) = blkPos (iqWid v) k + iqWid v k from rfl,
    Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.testBit_div_two_pow, Nat.add_comm j]

/-! ## The data of a point -/

/-- The bits of a point's data. -/
theorem ptData_testBit (v : String → Nat) {x y : Nat} (hx : x < 2 ^ (v "nb" + 1))
    (hy : y < 2 ^ (v "nb" + 1)) (hc : 2 * (v "nb" + 1) ≤ iqCtl v) (w : Nat) :
    (ptData v x y).testBit w = if w < v "nb" + 1 then y.testBit w
      else if w < 2 * (v "nb" + 1) then x.testBit (w - (v "nb" + 1)) else decide (w = iqCtl v) := by
  have e : ptData v x y =
      2 ^ (v "nb" + 1) * (2 ^ (v "nb" + 1) * 2 ^ (iqCtl v - 2 * (v "nb" + 1)) + x) + y := by
    have : 2 ^ iqCtl v =
        2 ^ (v "nb" + 1) * (2 ^ (v "nb" + 1) * 2 ^ (iqCtl v - 2 * (v "nb" + 1))) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    unfold ptData; rw [this]; ring
  rw [e, Nat.testBit_two_pow_mul_add _ hy]
  split_ifs with h1 h2
  · rfl
  · rw [Nat.testBit_two_pow_mul_add _ hx, ite_eq_left (by omega)]
  · rw [Nat.testBit_two_pow_mul_add _ hx, ite_eq_right (by omega), Nat.testBit_two_pow]
    exact decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- **A point's data determines the point.** -/
theorem ptData_inj (v : String → Nat) {x y x' y' : Nat} (hx : x < 2 ^ (v "nb" + 1))
    (hy : y < 2 ^ (v "nb" + 1)) (hx' : x' < 2 ^ (v "nb" + 1)) (hy' : y' < 2 ^ (v "nb" + 1))
    (hc : 2 * (v "nb" + 1) ≤ iqCtl v) (h : ptData v x y = ptData v x' y') : x = x' ∧ y = y' := by
  have hb := fun w ↦ congrArg (fun z ↦ z.testBit w) h
  simp only [ptData_testBit v hx hy hc, ptData_testBit v hx' hy' hc] at hb
  refine ⟨Nat.eq_of_testBit_eq fun w ↦ ?_, Nat.eq_of_testBit_eq fun w ↦ ?_⟩
  · by_cases hw : w < v "nb" + 1
    · have := hb (w + (v "nb" + 1))
      simpa only [ite_eq_right (show ¬ (w + (v "nb" + 1) < v "nb" + 1) by omega),
        ite_eq_left (show w + (v "nb" + 1) < 2 * (v "nb" + 1) by omega), Nat.add_sub_cancel] using! this
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
        (by omega))), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx' (Nat.pow_le_pow_right
        (by norm_num) (by omega)))]
  · by_cases hw : w < v "nb" + 1
    · have := hb w
      simpa only [ite_eq_left hw] using! this
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num)
        (by omega))), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy' (Nat.pow_le_pow_right
        (by norm_num) (by omega)))]

/-! ## The first window -/

/-- **The first lookup leaves the table's point** in the cleared registers. -/
theorem firstNx_pt (aenv : ArrEnv) (v : String → Nat) (a : Nat)
    (htx : tableOf aenv "Tx" a < 2 ^ v "nb") (hty : tableOf aenv "Ty" a < 2 ^ v "nb") :
    firstNx aenv v a (2 ^ iqCtl v % 2 ^ iqQ v) =
      ptData v (tableOf aenv "Tx" a) (tableOf aenv "Ty" a) := by
  have hc : 2 * (v "nb" + 1) ≤ iqCtl v := by simp only [iqCtl, iqXw]; omega
  have hcQ : iqCtl v < iqQ v := by simp only [iqCtl, iqXw, iqQ]; omega
  have h2 : 2 ^ v "nb" < 2 ^ (v "nb" + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  apply Nat.eq_of_testBit_eq
  intro w
  rw [ptData_testBit v (by omega) (by omega) hc w]
  unfold firstNx
  by_cases hw : w < iqQ v
  · rw [regVal_testBit 0 _ hw, Nat.zero_add]
    unfold firstBits
    rw [ite_eq_right (show ¬ (iqQ v ≤ w ∧ w < iqQ v + (2 ^ v "w0" - 1)) by omega)]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow, decide_eq_true hw,
      decide_eq_true hcQ, Bool.true_and, decide_true]
    by_cases h1 : w < v "nb"
    · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_left (by omega),
        decide_eq_false (show ¬ (iqCtl v = w) by omega)]
      simp
    · by_cases h3 : v "nb" + 1 ≤ w ∧ w < v "nb" + 1 + v "nb"
      · rw [ite_eq_left h3, ite_eq_right (by omega), ite_eq_left (by omega),
          decide_eq_false (show ¬ (iqCtl v = w) by omega)]
        simp
      · rw [ite_eq_right h3, ite_eq_right h1]
        by_cases h4 : w < v "nb" + 1
        · rw [ite_eq_left h4, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hty
            (Nat.pow_le_pow_right (by norm_num) (by omega))),
            decide_eq_false (show ¬ (iqCtl v = w) by omega)]
        · by_cases h5 : w < 2 * (v "nb" + 1)
          · rw [ite_eq_right h4, ite_eq_left h5, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le htx
              (Nat.pow_le_pow_right (by norm_num) (by omega))),
              decide_eq_false (show ¬ (iqCtl v = w) by omega)]
          · rw [ite_eq_right h4, ite_eq_right h5]
            exact decide_eq_decide.mpr ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (regVal_lt _ _ _)
      (Nat.pow_le_pow_right (by norm_num) (by omega))), ite_eq_right (by omega), ite_eq_right (by omega),
      decide_eq_false (by omega)]

/-! ## The affine sum is the group law -/

/-- **The affine sum of two points with different `x` is their sum on the curve** `W` with
`a₁ = a₂ = a₃ = 0`. -/
theorem affSum_add {p : Nat} [Fact p.Prime] (W : WeierstrassCurve.Affine (ZMod p))
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) {x y : ZMod p} {tx ty : Nat}
    (hP : W.Nonsingular x y) (hT : W.Nonsingular (tx : ZMod p) (ty : ZMod p)) (hne : x ≠ tx) :
    ∃ h : W.Nonsingular ((affSum p x.val y.val tx ty).1 : ZMod p)
        ((affSum p x.val y.val tx ty).2 : ZMod p),
      WeierstrassCurve.Affine.Point.some _ _ hP + WeierstrassCurve.Affine.Point.some _ _ hT =
        WeierstrassCurve.Affine.Point.some _ _ h := by
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hne]
  have hX : ((affSum p x.val y.val tx ty).1 : ZMod p) =
      W.addX x tx (W.slope x tx y ty) := by
    simp only [affSum, ZMod.natCast_val, ZMod.cast_id', id,
      WeierstrassCurve.Affine.slope_of_X_ne hne, WeierstrassCurve.Affine.addX, ha₁, ha₂]
    ring
  have hY : ((affSum p x.val y.val tx ty).2 : ZMod p) =
      W.addY x tx y (W.slope x tx y ty) := by
    simp only [affSum, ZMod.natCast_val, ZMod.cast_id', id,
      WeierstrassCurve.Affine.slope_of_X_ne hne, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX,
      ha₁, ha₂, ha₃]
    ring
  refine ⟨hX ▸ hY ▸ (WeierstrassCurve.Affine.nonsingular_add hP hT fun h ↦ hne h.1), ?_⟩
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hX.symm, hY.symm⟩

/-! ## The windows on the curve -/

/-- The masks of the first `k` windows, summed. -/
def offSum (off : Nat → Nat) (k : Nat) : Nat := ∑ i ∈ Finset.range k, off i

/-- **The tables hold the masked multiples of the generator** (the paper's randomized window
setup, Algorithm 1): for each window `k` and address `a`, the entries `Tx`, `Ty` at `iqOff k + a`
are the reduced coordinates of the point `(c + off k)·G`, `c` the scalar the address stands for
(`iqChunk`) and `off k` the window's mask.  The first window is a lookup in place of the paper's
first addition, so its mask holds the random start `a₀` too.  No entry is the point at infinity:
the mask avoids `−c` for every address. -/
def TablesOk (aenv : ArrEnv) (v : String → Nat) [Fact (iqP v).Prime]
    (W : WeierstrassCurve.Affine (ZMod (iqP v))) (Gpt : W.Point) (off : Nat → Nat) : Prop :=
  ∀ k ≤ v "nWin", ∀ a < 2 ^ iqWid v k,
    tableOf aenv "Tx" (iqOff v k + a) < iqP v ∧ tableOf aenv "Ty" (iqOff v k + a) < iqP v ∧
    ∃ h : W.Nonsingular (tableOf aenv "Tx" (iqOff v k + a) : ZMod (iqP v))
        (tableOf aenv "Ty" (iqOff v k + a) : ZMod (iqP v)),
      WeierstrassCurve.Affine.Point.some _ _ h = (iqChunk v k a + off k) • Gpt

/-- The reduced `x` of a point, `0` at infinity. -/
def ptX {p : Nat} {W : WeierstrassCurve.Affine (ZMod p)} : W.Point → Nat
  | .zero => 0
  | .some x _ _ => x.val

/-- The reduced `y` of a point, `0` at infinity. -/
def ptY {p : Nat} {W : WeierstrassCurve.Affine (ZMod p)} : W.Point → Nat
  | .zero => 0
  | .some _ y _ => y.val

/-- The window a table index belongs to. -/
def tabWin (v : String → Nat) (i : Nat) : Nat :=
  if i < 2 ^ v "w0" then 0 else (i - 2 ^ v "w0") / 2 ^ v "wWin" + 1

/-- The address within its window of a table index. -/
def tabAddr (v : String → Nat) (i : Nat) : Nat :=
  if i < 2 ^ v "w0" then i else (i - 2 ^ v "w0") % 2 ^ v "wWin"

/-- The index `iqOff k + a` is window `k`'s address `a`. -/
theorem tab_index (v : String → Nat) {k a : Nat} (ha : a < 2 ^ iqWid v k) :
    tabWin v (iqOff v k + a) = k ∧ tabAddr v (iqOff v k + a) = a := by
  rcases k with _ | m
  · simp only [iqWid, ite_eq_left] at ha
    simp only [tabWin, tabAddr, iqOff, Nat.zero_add, ite_eq_left ha, and_self]
  · simp only [iqWid, Nat.add_one_ne_zero, ite_false] at ha
    have hge : ¬ (2 ^ v "w0" + m * 2 ^ v "wWin" + a < 2 ^ v "w0") := by omega
    have e : 2 ^ v "w0" + m * 2 ^ v "wWin" + a - 2 ^ v "w0" = a + 2 ^ v "wWin" * m := by
      rw [Nat.mul_comm]; omega
    have hd : (a + 2 ^ v "wWin" * m) / 2 ^ v "wWin" = m := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    simp only [tabWin, tabAddr, iqOff, ite_eq_right hge, e, hd, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, and_self]

/-- **The paper's masked tables** as arrays: entry `iqOff k + a` of `Tx` and `Ty` holds the
reduced coordinates of `(c + off k)·G`. -/
noncomputable def paperTabs (v : String → Nat) {p : Nat} [Fact p.Prime]
    (W : WeierstrassCurve.Affine (ZMod p)) (Gpt : W.Point) (off : Nat → Nat) : ArrEnv :=
  [("Tx", fun i ↦ ptX ((iqChunk v (tabWin v i) (tabAddr v i) + off (tabWin v i)) • Gpt)),
    ("Ty", fun i ↦ ptY ((iqChunk v (tabWin v i) (tabAddr v i) + off (tabWin v i)) • Gpt))]

/-- **The masked tables exist**: when no entry is the point at infinity, the paper's arrays hold
the masked multiples (`TablesOk` is met). -/
theorem tablesOk_paper (v : String → Nat) [Fact (iqP v).Prime]
    (W : WeierstrassCurve.Affine (ZMod (iqP v))) (Gpt : W.Point) (off : Nat → Nat)
    (hne : ∀ k ≤ v "nWin", ∀ a < 2 ^ iqWid v k, (iqChunk v k a + off k) • Gpt ≠ 0) :
    TablesOk (paperTabs v W Gpt off) v W Gpt off := by
  intro k hk a ha
  have hx : tableOf (paperTabs v W Gpt off) "Tx" (iqOff v k + a) =
      ptX ((iqChunk v k a + off k) • Gpt) := by
    simp [paperTabs, tableOf, (tab_index v ha).1, (tab_index v ha).2]
  have hy : tableOf (paperTabs v W Gpt off) "Ty" (iqOff v k + a) =
      ptY ((iqChunk v k a + off k) • Gpt) := by
    simp [paperTabs, tableOf, (tab_index v ha).1, (tab_index v ha).2]
  have h0 := hne k hk a ha
  rw [hx, hy]
  generalize (iqChunk v k a + off k) • Gpt = P at h0 ⊢
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl h0
  · refine ⟨ZMod.val_lt x, ZMod.val_lt y, ?_, ?_⟩
    · simpa only [ptX, ptY, ZMod.natCast_zmod_val] using! h
    · simp only [ptX, ptY, ZMod.natCast_zmod_val]

/-- **Masks exist**: when each window has fewer addresses than the generator's order, some mask per
window keeps every entry off the point at infinity, and the paper's arrays meet `TablesOk`. -/
theorem tablesOk_exists (v : String → Nat) [Fact (iqP v).Prime]
    (W : WeierstrassCurve.Affine (ZMod (iqP v))) (Gpt : W.Point) {r : Nat}
    (hord : addOrderOf Gpt = r) (hw0 : 2 ^ v "w0" < r) (hwW : 2 ^ v "wWin" < r) :
    ∃ off, TablesOk (paperTabs v W Gpt off) v W Gpt off := by
  have hex : ∀ k, ∃ o, ∀ a < 2 ^ iqWid v k, ¬ r ∣ iqChunk v k a + o := by
    intro k
    have hlt : ((Finset.range (2 ^ iqWid v k)).image
        (fun a ↦ (r - iqChunk v k a % r) % r)).card < (Finset.range r).card := by
      refine lt_of_le_of_lt Finset.card_image_le ?_
      rw [Finset.card_range, Finset.card_range]
      unfold iqWid; split_ifs <;> assumption
    obtain ⟨o, ho, hno⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨o, fun a ha hd ↦ hno (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, ?_⟩)⟩
    have hor : o < r := Finset.mem_range.mp ho
    -- `o ≡ −c` modulo `r`, and both sides are below `r`
    have hz : ((iqChunk v k a + o : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have he : ((o : ℕ) : ZMod r) = (((r - iqChunk v k a % r) % r : ℕ) : ZMod r) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ (by omega)).le, ZMod.natCast_self,
        ZMod.natCast_mod, zero_sub, eq_neg_iff_add_eq_zero, add_comm, ← Nat.cast_add, hz]
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hor, Nat.mod_mod] at hv
    exact hv.symm
  choose off hoff using hex
  refine ⟨off, tablesOk_paper v W Gpt off fun k _ a ha h0 ↦ hoff k a ha ?_⟩
  rw [← hord]
  exact addOrderOf_dvd_of_nsmul_eq_zero h0

set_option maxHeartbeats 1000000 in
/-- **On exact windows the data is the point the read bits stand for**: after the first `k ≥ 1`
windows on a word `E` read so far, the data is the point `(c + o)·G` in reduced coordinates, `c`
the scalar of the read bits and `o` the masks of those windows. -/
theorem iq_traj (aenv : ArrEnv) (v : String → Nat) (dim : Nat) [Fact (iqP v).Prime]
    (W : WeierstrassCurve.Affine (ZMod (iqP v))) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0)
    (ha₃ : W.a₃ = 0) (Gpt : W.Point) (off : Nat → Nat) (htab : TablesOk aenv v W Gpt off) :
    ∀ k, 1 ≤ k → k ≤ v "nWin" + 1 → ∀ E, E < 2 ^ blkPos (iqWid v) k →
      trExact (iqWid v) (iqMdl aenv v dim).G (iqMdl aenv v dim).nx
        ((iqMdl aenv v dim).dat (2 ^ iqCtl v)) k E →
      ∃ (x y : ZMod (iqP v)) (h : W.Nonsingular x y),
        trData (iqWid v) (iqMdl aenv v dim).nx ((iqMdl aenv v dim).dat (2 ^ iqCtl v)) k E =
          ptData v x.val y.val ∧
        WeierstrassCurve.Affine.Point.some x y h =
          (iqVal v (blkPos (iqWid v) k) E + offSum off k) • Gpt := by
  have hp : iqP v ≤ 2 ^ v "nb" := Nat.sub_le _ _
  have h2 : 2 ^ v "nb" < 2 ^ (v "nb" + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hc : 2 * (v "nb" + 1) ≤ iqCtl v := by simp only [iqCtl, iqXw]; omega
  intro k hk1
  induction k with
  | zero => omega
  | succ k ih =>
    intro hkn E hE hex
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- the first window: the first lookup
      have hE0 : E < 2 ^ v "w0" := by
        have : blkPos (iqWid v) (0 + 1) = v "w0" := by simp [blkPos, iqWid]
        rwa [this] at hE
      obtain ⟨htx, hty, hT, hTG⟩ := htab 0 (Nat.zero_le _) E hE0
      simp only [iqOff, Nat.zero_add] at htx hty hT hTG
      refine ⟨(tableOf aenv "Tx" E : ZMod (iqP v)), (tableOf aenv "Ty" E : ZMod (iqP v)), hT, ?_,
        ?_⟩
      · show firstNx aenv v (E / 2 ^ 0) (2 ^ iqCtl v % 2 ^ iqQ v) = _
        rw [pow_zero, Nat.div_one, ZMod.val_cast_of_lt htx, ZMod.val_cast_of_lt hty]
        exact firstNx_pt aenv v E (by omega) (by omega)
      · rw [hTG, iqVal_succ, show iqVal v (blkPos (iqWid v) 0) E = 0 from rfl, Nat.zero_add,
          show blkPos (iqWid v) 0 = 0 from rfl, pow_zero, Nat.div_one,
          show offSum off (0 + 1) = off 0 by simp [offSum]]
    · -- a point addition
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hpos : blkPos (iqWid v) (m + 1 + 1) = blkPos (iqWid v) (m + 1) + v "wWin" := rfl
      obtain ⟨hex1, hG⟩ := hex
      obtain ⟨x, y, hP, hd, hPG⟩ := ih (by omega) (by omega) (E % 2 ^ blkPos (iqWid v) (m + 1))
        (Nat.mod_lt _ (by positivity)) hex1
      set a := E / 2 ^ blkPos (iqWid v) (m + 1) with ha
      have haw : a < 2 ^ v "wWin" := by
        rw [ha, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm, ← hpos]
        exact hE
      obtain ⟨-, x', y', hx', hy', hd', hne, hstep⟩ := hG
      rw [hd] at hd' hstep
      have hxy := ptData_inj v (by have := ZMod.val_lt x; omega) (by have := ZMod.val_lt y; omega)
        (by omega) (by omega) hc hd'
      obtain ⟨htx, hty, hT, hTG⟩ := htab (m + 1) (by omega) a haw
      simp only [iqOff] at htx hty hT hTG
      have hne' : x ≠ (tableOf aenv "Tx" (2 ^ v "w0" + m * 2 ^ v "wWin" + a) : ZMod (iqP v)) := by
        rwa [← hxy.1, ZMod.natCast_zmod_val] at hne
      obtain ⟨h3, hsum⟩ := affSum_add W ha₁ ha₂ ha₃ hP hT hne'
      refine ⟨_, _, h3, ?_, ?_⟩
      · show addNx aenv v m a _ = _
        rw [hd, hstep, ← hxy.1, ← hxy.2,
          ZMod.val_cast_of_lt (by unfold affSum; exact ZMod.val_lt _),
          ZMod.val_cast_of_lt (by unfold affSum; exact ZMod.val_lt _)]
      · rw [← hsum, hPG, hTG, ← add_nsmul, iqVal_mod v (Nat.le_refl _), iqVal_succ v (m + 1) E,
          show offSum off (m + 1 + 1) = offSum off (m + 1) + off (m + 1) from
            Finset.sum_range_succ _ _]
        rw [← ha]
        congr 1
        omega

/-- **The curve** (`hcurve` of `MeanSuccess`) for the model the runs define: on the pairs of
scalars with every window exact, the data after the windows is the same exactly when the scalars
`a + dlog·b` are congruent modulo the generator's order, for a curve `W` with `a₁ = a₂ = a₃ = 0`
over the prime field of `iqP` whose tables hold the masked multiples of the generator `G`: the
masks shift every pair's point by the same multiple. -/
theorem iq_curve (aenv : ArrEnv) (v : String → Nat) (dim : Nat) [Fact (iqP v).Prime]
    (W : WeierstrassCurve.Affine (ZMod (iqP v))) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0)
    (ha₃ : W.a₃ = 0) (Gpt : W.Point) (hord : addOrderOf Gpt = v "ordR") (off : Nat → Nat)
    (htab : TablesOk aenv v W Gpt off) (hNA : iqNA v ≤ iqNE v) :
    ∀ e e' : Pair (iqNA v) (iqNE v - iqNA v),
      iqExact v (iqMdl aenv v dim) e → iqExact v (iqMdl aenv v dim) e' →
      (iqData v (iqMdl aenv v dim) e = iqData v (iqMdl aenv v dim) e' ↔
        (e.1.val + v "dlog" * e.2.val) % v "ordR" =
          (e'.1.val + v "dlog" * e'.2.val) % v "ordR") := by
  have hp : iqP v ≤ 2 ^ v "nb" := Nat.sub_le _ _
  have h2 : 2 ^ v "nb" < 2 ^ (v "nb" + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hc : 2 * (v "nb" + 1) ≤ iqCtl v := by simp only [iqCtl, iqXw]; omega
  have hlast : blkPos (iqWid v) (v "nWin" + 1) = iqNE v := FormalRV.Audit.IonQ.Driver.iqPos_last v
  have key : ∀ e : Pair (iqNA v) (iqNE v - iqNA v), iqExact v (iqMdl aenv v dim) e →
      ∃ (x y : ZMod (iqP v)) (h : W.Nonsingular x y),
        iqData v (iqMdl aenv v dim) e = ptData v x.val y.val ∧
        WeierstrassCurve.Affine.Point.some x y h =
          (e.1.val + v "dlog" * e.2.val + offSum off (v "nWin" + 1)) • Gpt := by
    intro e hex
    have hE : expWord (iqNA v) (iqNE v - iqNA v) e < 2 ^ blkPos (iqWid v) (v "nWin" + 1) := by
      rw [hlast]
      exact lt_of_lt_of_eq (FormalRV.Audit.IonQ.Success.expWord_lt _ _ e) (by congr 1; omega)
    obtain ⟨x, y, h, hd, hG⟩ := iq_traj aenv v dim W ha₁ ha₂ ha₃ Gpt off htab (v "nWin" + 1)
      (by omega) le_rfl _ hE hex
    refine ⟨x, y, h, hd, hG.trans ?_⟩
    rw [hlast, iqVal_expWord v hNA]
  intro e e' hex hex'
  obtain ⟨x, y, h, hd, hG⟩ := key e hex
  obtain ⟨x', y', h', hd', hG'⟩ := key e' hex'
  rw [hd, hd']
  constructor
  · intro heq
    obtain ⟨hx, hy⟩ := ptData_inj v (by have := ZMod.val_lt x; omega)
      (by have := ZMod.val_lt y; omega) (by have := ZMod.val_lt x'; omega)
      (by have := ZMod.val_lt y'; omega) hc heq
    have hpt : WeierstrassCurve.Affine.Point.some x y h =
        WeierstrassCurve.Affine.Point.some x' y' h' := by
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨ZMod.val_injective _ hx, ZMod.val_injective _ hy⟩
    rw [hG, hG', nsmul_eq_nsmul_iff_modEq, hord] at hpt
    exact Nat.ModEq.add_right_cancel' _ hpt
  · intro hmod
    have hpt : (e.1.val + v "dlog" * e.2.val + offSum off (v "nWin" + 1)) • Gpt =
        (e'.1.val + v "dlog" * e'.2.val + offSum off (v "nWin" + 1)) • Gpt := by
      rw [nsmul_eq_nsmul_iff_modEq, hord]; exact Nat.ModEq.add_right _ hmod
    rw [← hG, ← hG'] at hpt
    simp only [WeierstrassCurve.Affine.Point.some.injEq] at hpt
    rw [hpt.1, hpt.2]

#verify_clean sum_testBit
#verify_clean val_split
#verify_clean iqVal_expWord
#verify_clean iqVal_succ
#verify_clean ptData_inj
#verify_clean firstNx_pt
#verify_clean affSum_add
#verify_clean tab_index
#verify_clean tablesOk_paper
#verify_clean tablesOk_exists
#verify_clean iq_traj
#verify_clean iq_curve

end FormalRV.Audit.IonQ.Compilation.Exact
