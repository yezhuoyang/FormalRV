/-
  FormalRV.Examples.Grover.Read — ★★★★★ **THE LAST LINK OF `grover_S`: `readsProb` of the final state.**

  `groverS` concludes `readsProb dim rec n s (c_eval C |0…0⟩) = groverProb n k`.  Every other level
  produces a `superOf` with known amplitudes; this connects that to the Born read-off
  `tr(recProj · ρ)` through the record band that `mzInto` writes.

  ⚠⚠ **THE READOUT CELL MIGRATED, AND EVERY OBJECT IN §1 MOVED WITH IT.**  The lowering now honours
  `Circ.measure`'s record index, so the program's cell is `Circ.mzInto i r` =
  `measure i r ⨾ cif r (X i)` in place of `Circ.mzRecord i r` =
  `measure i i ⨾ cif i (CX i r ⨾ X i)`.  Consequences here, all of them CONTENT changes and none of
  them a weakening:
    * `recCell` is `meas q (X r) cskip ⨾ meas r (X q) cskip` — one `Com.embedU` fewer;
    * `recCell_outer` GAINED three hypotheses (`hr`, `hqr`, and `proj r dim true * · = 0` on both
      legs).  The second measurement now guards on the RECORD, not on a wire the first one already
      projected, so the branch is no longer decided by algebra alone.  This is the
      record-starts-at-`|0⟩` / write-once contract appearing as the side condition it always was
      (`FormalRV/QParamSpec/Parser.lean`'s `checkFile` enforces it syntactically);
    * the record index is NOT shifted by the lowering's `off` (the qubit index is), so
      `recordBand_lowers_eq` names `recE.eval … + (0 + k)` where it named `off + (…)`.  At the
      program's own `off = 0` the two coincide, so `grover_recordBand_is_recLoop` is unchanged in
      content.
  `cell_on_outerOf`, `recLoop_outerOf` and everything downstream of them keep their statements.

  ⚠⚠ **THE RECORD BAND MOVED TO `rec + n` (2026-08-18) — AND THIS FILE WAS GREEN WHILE DEAD.**
  Under the 0-based private-record convention the program's surface slot `c[j]` is record wire
  `qubits + j`, and `grover` declares `q: rec + n`; its readout cell is now
  `mzInto i ((rec + n) + i)`.  The two CONCRETE theorems at the foot (`grover_recordBand_is_recLoop`
  and `grover_readsProb_of_premeasurement`) had `(GExpr.var "rec").add (.var "i")` baked in, so
  after the `.prog` change their `hC` hypothesis was unsatisfiable at `FormalRV.QParamSpec.Programs.grover`:
  the module still compiled, the `#verify_clean` lines still passed, and NOTHING in the file was
  about the program any more.  It surfaced only because two consumers failed to typecheck.
  ★ The generic layer needed no change — `recordBand_lowers_eq` was already parametric in `recE`,
  and `recLoop`/`mvAll`/`readsProb` were already parametric in the base.  Only the two pins that
  name the program were wrong, which is the point of keeping the pins separate from the algebra.
  `grover_readsProb_of_premeasurement` also DROPPED `hnr : n ≤ rec`: at base `rec + n` the
  separation it asserted is `n ≤ rec + n`, true for every `rec`, i.e. a hypothesis no caller could
  fail.  See `FormalRV/QParamSpec/FormalRV.Examples.Grover.Ancilla.lean`'s `kz_groverProg` for the same shape.
-/
/-
  LANE: Grover — `readsProb` of the final state, the LAST link of `grover_S`.
  ⚠ This block used to read "SCRATCH FILE.  Contains a deliberate SENTINEL that MUST error."  That
  claim is FALSE and is corrected rather than deleted: there is no sentinel in this file and there
  has not been one for some time — the module compiles clean, and the five `#verify_clean` lines at
  the foot are what state its standing.
-/
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.Verifier.ProofGate
import FormalRV.Examples.Grover.Iterate
import FormalRV.Examples.Grover.BandSpan
namespace FormalRV.Examples.Grover.Spec.Read
open FormalRV.QParamSpec

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.QParam.Ex1 (bandAssign)
open Matrix


/-! ## §1. The lowered `mzInto` cell, and its label action -/

/-- The `BaseCom` that `Circ.mzInto q r` lowers to (see `FormalRV.Examples.Grover.Spec.gN_lower`).

    ⚠ It was the lowering of `Circ.mzRecord q r`,
    `meas q cskip cskip ⨾ meas q (CNOT q r ⨾ X q) cskip` — a bare collapse of `q`, then a
    RE-MEASUREMENT of the same wire guarding a `CNOT` that copied the outcome onto `r`.  That copy
    existed only because `Circ.toBaseCom` discarded `measure`'s record index; the measurement now
    writes `r` itself and the second `Com.meas` guards on `r`. -/
noncomputable def recCell (dim q r : Nat) : BaseCom dim :=
  Com.useq (Com.meas q (Com.embedU (BaseUCom.X r)) Com.cskip)
    (Com.meas r (Com.embedU (BaseUCom.X q)) Com.cskip)

/-- The label action of one cell on a basis state whose record wire `r` reads `0`:
    wire `q` is reset to `0` and its old value is deposited at `r`. -/
def mvR (q r : Nat) (h : Nat → Bool) : Nat → Bool :=
  fun j => if j = q then false else if j = r then h q else h j

theorem conjOuter {dim : Nat} (M : Square dim) (u v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    M * (u * vᴴ) * Mᴴ = (M * u) * (M * v)ᴴ := by
  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem meas_outer {dim : Nat} (q : Nat) (c₁ c₂ : BaseCom dim)
    (u v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (Com.meas q c₁ c₂) (u * vᴴ)
      = c_eval c₁ ((proj q dim true * u) * (proj q dim true * v)ᴴ)
        + c_eval c₂ ((proj q dim false * u) * (proj q dim false * v)ᴴ) := by
  rw [FormalRV.Framework.BaseCom.c_eval_meas, conjOuter, conjOuter]

theorem embedU_outer {dim : Nat} (u : BaseUCom dim) (x y : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (Com.embedU u) (x * yᴴ) = (uc_eval u * x) * (uc_eval u * y)ᴴ := by
  rw [FormalRV.Framework.BaseCom.c_eval_embedU]; exact conjOuter _ _ _

/-- ★ THE CELL, ON AN ARBITRARY OUTER PRODUCT — the bipartite generalisation of
    `FormalRV.Examples.Grover.Spec.gN_recCell_pure` (which is the `u = v` slice).

    ⚠⚠ **THE STATEMENT CHANGED AND SO DID ITS HYPOTHESES, BECAUSE THE CELL DID.**  It used to be
    stated at `Circ.mzRecord`'s lowering and took NO hypotheses: the second measurement re-read `q`,
    which the first had already projected, so the branch was decided by algebra alone.  The cell is
    now `meas q (X r) cskip ⨾ meas r (X q) cskip`, whose second measurement guards on the RECORD, so
    three side conditions become real:

      * `hu` / `hv` : `proj r dim true * · = 0` — **THE RECORD-STARTS-AT-`|0⟩` CONTRACT.**  A write
        is `r := r XOR outcome` (`GateLangLower.lean`, `.measure` arm), so on a state where `r` is
        already set the two cancel, the guard reads `false`, the reset never fires and the cell does
        NOT release `q`.  This is a genuine precondition the old shape hid, not a convenience.
        (Same contract `FormalRV/QParamSpec/Parser.lean`'s `checkFile` enforces syntactically as write-once.)
      * `hr : r < dim` and `hqr : q ≠ r` — the record exists and is a different wire.

    The `CNOT q r` in the conclusion is likewise replaced by `X r`: the measurement deposits the
    outcome on `r` directly, so the copy is gone. -/
theorem recCell_outer {dim : Nat} (q r : Nat) (hr : r < dim) (hqr : q ≠ r)
    (u v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hu : proj r dim true * u = 0) (hv : proj r dim true * v = 0) :
    c_eval (recCell dim q r) (u * vᴴ)
      = (uc_eval (BaseUCom.X q : BaseUCom dim)
            * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * u)))
          * (uc_eval (BaseUCom.X q : BaseUCom dim)
            * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v)))ᴴ
        + (proj q dim false * u) * (proj q dim false * v)ᴴ := by
  -- `r` reads `0`, so `proj r false` is the identity on both legs.
  have hcomp : ∀ w : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ, proj r dim true * w = 0 →
      proj r dim false * w = w := by
    intro w hw
    conv_rhs => rw [← Matrix.one_mul w, ← BaseUCom.proj_true_add_proj_false r dim hr]
    rw [Matrix.add_mul, hw, zero_add]
  -- outcome 1 on `q`: the measurement wrote `r`, so the record guard fires.
  have hA1 : ∀ w : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ, proj r dim true * w = 0 →
      proj r dim true * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * w))
        = uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * w) := by
    intro w hw
    rw [← Matrix.mul_assoc, proj_X_swap, Matrix.mul_assoc]
    show uc_eval (BaseUCom.X r : BaseUCom dim) * (proj r dim false * (proj q dim true * w)) = _
    rw [proj_pair_comm dim q r hqr, hcomp w hw]
  have hA0 : ∀ w : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ, proj r dim true * w = 0 →
      proj r dim false * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * w)) = 0 := by
    intro w hw
    rw [← Matrix.mul_assoc, proj_X_swap, Matrix.mul_assoc]
    show uc_eval (BaseUCom.X r : BaseUCom dim) * (proj r dim true * (proj q dim true * w)) = _
    rw [proj_pair_comm dim q r hqr, hw]
    simp
  -- outcome 0 on `q`: nothing was written, so the record guard does not fire.
  have hB1 : ∀ w : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ, proj r dim true * w = 0 →
      proj r dim true * (proj q dim false * w) = 0 := by
    intro w hw; rw [proj_pair_comm dim q r hqr, hw]; simp
  have hB0 : ∀ w : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ, proj r dim true * w = 0 →
      proj r dim false * (proj q dim false * w) = proj q dim false * w := by
    intro w hw; rw [proj_pair_comm dim q r hqr, hcomp w hw]
  show c_eval (Com.meas r _ Com.cskip) (c_eval (Com.meas q _ Com.cskip) (u * vᴴ)) = _
  rw [meas_outer, embedU_outer, FormalRV.Framework.BaseCom.c_eval_skip,
    FormalRV.Framework.BaseCom.c_eval_add, meas_outer, meas_outer,
    hA1 u hu, hA1 v hv, hA0 u hu, hA0 v hv, hB1 u hu, hB1 v hv, hB0 u hu, hB0 v hv]
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero,
    FormalRV.Framework.BaseCom.c_eval_zero, FormalRV.Framework.BaseCom.c_eval_skip,
    add_zero, zero_add]
  rw [embedU_outer]

/-- ★ ONE CELL ON A BASIS OUTER PRODUCT.  ⚠ It DEPHASES: the `f q ≠ g q` off-diagonal dies. -/
theorem cell_on_outerOf (dim q r : Nat) (hq : q < dim) (hr : r < dim) (hqr : q ≠ r)
    (f g : Nat → Bool) (hfr : f r = false) (hgr : g r = false) :
    c_eval (recCell dim q r) (outerOf dim f g)
      = if f q = g q then outerOf dim (mvR q r f) (mvR q r g) else 0 := by
  have hzero : ∀ h : Nat → Bool, h r = false → proj r dim true * f_to_vec dim h = 0 := by
    intro h hhr
    rw [proj_true_on_f_to_vec dim r hr h, hhr]
    simp
  -- ⚠ `X r` where the old cell had `CNOT q r`: the deposit is unconditional inside the
  -- `proj q true` branch, and `h r = false` is what makes it land on `h q`.
  have hXC : ∀ h : Nat → Bool, h r = false →
      uc_eval (BaseUCom.X q : BaseUCom dim)
        * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * f_to_vec dim h))
        = if h q then f_to_vec dim (mvR q r h) else 0 := by
    intro h hhr
    rw [proj_true_on_f_to_vec dim q hq h]
    by_cases hhq : h q = true
    · rw [if_pos hhq, if_pos hhq, f_to_vec_X_uc_eval dim r hr h,
        f_to_vec_X_uc_eval dim q hq]
      congr 1
      funext j
      by_cases hjq : j = q
      · subst hjq
        simp [update, mvR, hqr, hhq]
      · by_cases hjr : j = r
        · subst hjr
          simp [update, mvR, hjq, hhr, hhq]
        · simp [update, mvR, hjq, hjr]
    · rw [if_neg hhq, if_neg hhq, Matrix.mul_zero, Matrix.mul_zero]
  have hP0 : ∀ h : Nat → Bool, h r = false →
      proj q dim false * f_to_vec dim h = if h q then 0 else f_to_vec dim (mvR q r h) := by
    intro h hhr
    rw [proj_false_on_f_to_vec dim q hq h]
    by_cases hhq : h q = true
    · rw [if_pos hhq, if_pos hhq]
    · rw [if_neg hhq, if_neg hhq]
      congr 1
      funext j
      by_cases hjq : j = q
      · subst hjq; simp [mvR, hhq]
      · by_cases hjr : j = r
        · subst hjr; simp [mvR, hjq, hhr, hhq]
        · simp [mvR, hjq, hjr]
  show c_eval (recCell dim q r) (f_to_vec dim f * (f_to_vec dim g)ᴴ) = _
  rw [recCell_outer q r hr hqr _ _ (hzero f hfr) (hzero g hgr),
    hXC f hfr, hXC g hgr, hP0 f hfr, hP0 g hgr]
  show _ = if f q = g q then f_to_vec dim (mvR q r f) * (f_to_vec dim (mvR q r g))ᴴ else 0
  by_cases hf : f q = true <;> by_cases hg : g q = true <;>
    simp [hf, hg, Matrix.mul_zero, Matrix.zero_mul]

/-! ## §2. The record loop -/

/-- The record band, as the `BaseCom` fold the program lowers to. -/
noncomputable def recLoop (dim rec : Nat) : Nat → BaseCom dim
  | 0 => Com.cskip
  | (m + 1) => Com.useq (recLoop dim rec m) (recCell dim m (rec + m))

/-- The label action of the whole loop. -/
def mvAll (rec : Nat) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, h => h
  | (m + 1), h => mvR m (rec + m) (mvAll rec m h)

/-- ★ THE CLOSED FORM of the loop's label action: the input band `[0,m)` is CLEARED and its bits
    are deposited on `[rec, rec+m)`. -/
theorem mvAll_apply (rec : Nat) : ∀ (m : Nat), m ≤ rec → ∀ (h : Nat → Bool) (j : Nat),
    mvAll rec m h j
      = if j < m then false else if rec ≤ j ∧ j < rec + m then h (j - rec) else h j := by
  intro m
  induction m with
  | zero => intro _ h j; simp [mvAll]
  | succ k ih =>
      intro hk h j
      have hkr : k < rec := by omega
      show mvR k (rec + k) (mvAll rec k h) j = _
      simp only [mvR]
      by_cases hjk : j = k
      · rw [if_pos hjk, if_pos (show j < k + 1 by omega)]
      · rw [if_neg hjk]
        by_cases hjr : j = rec + k
        · rw [if_pos hjr, ih (by omega) h k,
            if_neg (show ¬ (k < k) by omega),
            if_neg (show ¬ (rec ≤ k ∧ k < rec + k) by omega),
            if_neg (show ¬ (j < k + 1) by omega),
            if_pos (show rec ≤ j ∧ j < rec + (k + 1) by omega),
            show j - rec = k by omega]
        · rw [if_neg hjr, ih (by omega) h j]
          by_cases h1 : j < k
          · rw [if_pos h1, if_pos (show j < k + 1 by omega)]
          · rw [if_neg h1, if_neg (show ¬ (j < k + 1) by omega)]
            by_cases h2 : rec ≤ j ∧ j < rec + k
            · rw [if_pos h2, if_pos (show rec ≤ j ∧ j < rec + (k + 1) by omega)]
            · rw [if_neg h2, if_neg (show ¬ (rec ≤ j ∧ j < rec + (k + 1)) by omega)]

/-- ★★★ THE RECORD LOOP ON A BASIS OUTER PRODUCT.  ∀-parametric in `dim`, `rec`, `m`, `f`, `g`. -/
theorem recLoop_outerOf (dim rec : Nat) : ∀ (m : Nat), m ≤ rec → rec + m ≤ dim →
    ∀ (f g : Nat → Bool), (∀ i, i < m → f (rec + i) = false) →
      (∀ i, i < m → g (rec + i) = false) →
      c_eval (recLoop dim rec m) (outerOf dim f g)
        = if (∀ i, i < m → f i = g i) then outerOf dim (mvAll rec m f) (mvAll rec m g) else 0 := by
  intro m
  induction m with
  | zero =>
      intro _ _ f g _ _
      rw [if_pos (by omega)]
      rfl
  | succ k ih =>
      intro hk hfit f g hf hg
      have hkr : k < rec := by omega
      have hkd : k < dim := by omega
      have hrkd : rec + k < dim := by omega
      show c_eval (recCell dim k (rec + k)) (c_eval (recLoop dim rec k) (outerOf dim f g)) = _
      rw [ih (by omega) (by omega) f g (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))]
      by_cases hagree : ∀ i, i < k → f i = g i
      · rw [if_pos hagree]
        have hfr : mvAll rec k f (rec + k) = false := by
          rw [mvAll_apply rec k (by omega) f (rec + k), if_neg (by omega), if_neg (by omega)]
          exact hf k (by omega)
        have hgr : mvAll rec k g (rec + k) = false := by
          rw [mvAll_apply rec k (by omega) g (rec + k), if_neg (by omega), if_neg (by omega)]
          exact hg k (by omega)
        have hfk : mvAll rec k f k = f k := by
          rw [mvAll_apply rec k (by omega) f k, if_neg (by omega), if_neg (by omega)]
        have hgk : mvAll rec k g k = g k := by
          rw [mvAll_apply rec k (by omega) g k, if_neg (by omega), if_neg (by omega)]
        rw [cell_on_outerOf dim k (rec + k) hkd hrkd (by omega) _ _ hfr hgr, hfk, hgk]
        by_cases hfg : f k = g k
        · rw [if_pos hfg, if_pos]
          · rfl
          · intro i hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
            · exact hagree i h
            · subst h; exact hfg
        · rw [if_neg hfg, if_neg]
          intro hc
          exact hfg (hc k (by omega))
      · rw [if_neg hagree, FormalRV.Framework.BaseCom.c_eval_zero, if_neg]
        intro hc
        exact hagree (fun i hi => hc i (by omega))

/-! ## §3. The read-off -/

theorem recProj_on_f_to_vec (dim rec s : Nat) : ∀ (m : Nat), rec + m ≤ dim → ∀ h : Nat → Bool,
    recProj dim rec m s * f_to_vec dim h
      = (if ∀ i, i < m → h (rec + i) = s.testBit i then (1 : ℂ) else 0) • f_to_vec dim h := by
  intro m
  induction m with
  | zero =>
      intro _ h
      rw [show recProj dim rec 0 s = (1 : Square dim) from rfl, Matrix.one_mul, if_pos (by omega),
        one_smul]
  | succ k ih =>
      intro hfit h
      rw [recProj_succ, Matrix.mul_assoc, f_to_vec_proj dim (rec + k) (by omega) _ h,
        Matrix.mul_smul, ih (by omega) h, smul_smul]
      by_cases h1 : ∀ i, i < k → h (rec + i) = s.testBit i
      · by_cases h2 : h (rec + k) = s.testBit k
        · rw [if_pos h1, if_pos h2, one_mul,
            if_pos (show ∀ i, i < k + 1 → h (rec + i) = s.testBit i from fun i hi => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
              · exact h1 i hlt
              · subst heq; exact h2)]
        · rw [if_pos h1, if_neg h2, zero_mul,
            if_neg (show ¬ (∀ i, i < k + 1 → h (rec + i) = s.testBit i) from
              fun hc => h2 (hc k (by omega)))]
      · rw [if_neg h1, mul_zero,
          if_neg (show ¬ (∀ i, i < k + 1 → h (rec + i) = s.testBit i) from
            fun hc => h1 (fun i hi => hc i (by omega)))]

theorem readsProb_pure (dim rec m s : Nat) (hfit : rec + m ≤ dim) (h : Nat → Bool) :
    readsProb dim rec m s (outerOf dim h h)
      = if ∀ i, i < m → h (rec + i) = s.testBit i then (1 : ℂ) else 0 := by
  show Matrix.trace (recProj dim rec m s * (f_to_vec dim h * (f_to_vec dim h)ᴴ)) = _
  rw [← Matrix.mul_assoc, recProj_on_f_to_vec dim rec s m hfit h, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  show _ * Matrix.trace (outerOf dim h h) = _
  rw [FormalRV.Shor.ProgramAdapters.CircBornRail.trace_outerOf,
    FormalRV.Shor.ProgramAdapters.CircPairRail.f_to_vec_unit]
  simp

theorem readsProb_sum {dim rec m s : Nat} {ι : Type} (T : Finset ι) (ρ : ι → DensityMat dim) :
    readsProb dim rec m s (∑ i ∈ T, ρ i) = ∑ i ∈ T, readsProb dim rec m s (ρ i) := by
  show Matrix.trace (recProj dim rec m s * ∑ i ∈ T, ρ i) = _
  rw [Matrix.mul_sum, Matrix.trace_sum]
  rfl

theorem readsProb_smul {dim rec m s : Nat} (c : ℂ) (ρ : DensityMat dim) :
    readsProb dim rec m s (c • ρ) = c * readsProb dim rec m s ρ := by
  show Matrix.trace (recProj dim rec m s * (c • ρ)) = _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rfl

theorem readsProb_zero {dim rec m s : Nat} :
    readsProb dim rec m s (0 : DensityMat dim) = 0 := by
  show Matrix.trace (recProj dim rec m s * (0 : DensityMat dim)) = 0
  rw [Matrix.mul_zero, Matrix.trace_zero]

/-! ## §4. The band bookkeeping -/

theorem testBit_ext (n x y : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ i, i < n → Nat.testBit x i = Nat.testBit y i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact h i hi
  · rw [Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem bandAssign_low (n x i : Nat) (hi : i < n) : bandAssign 0 n x i = Nat.testBit x i := by
  simp only [bandAssign]
  rw [if_pos (by omega), Nat.sub_zero]

theorem bandAssign_high (base n x j : Nat) (hj : ¬ (base ≤ j ∧ j < base + n)) :
    bandAssign base n x j = false := by
  simp only [bandAssign]
  rw [if_neg hj]

/-- ★ THE LOOP MOVES THE BAND: `bandAssign 0 n x  ↦  bandAssign rec n x`. -/
theorem mvAll_bandAssign (rec n x : Nat) (hnr : n ≤ rec) :
    mvAll rec n (bandAssign 0 n x) = bandAssign rec n x := by
  funext j
  rw [mvAll_apply rec n hnr (bandAssign 0 n x) j]
  by_cases h1 : j < n
  · rw [if_pos h1, (bandAssign_high rec n x j (by omega)).symm]
  · rw [if_neg h1]
    by_cases h2 : rec ≤ j ∧ j < rec + n
    · rw [if_pos h2, bandAssign_low n x (j - rec) (by omega)]
      simp only [bandAssign]
      rw [if_pos (by omega)]
    · rw [if_neg h2, bandAssign_high 0 n x j (by omega),
        bandAssign_high rec n x j (by omega)]

theorem bandAssign_rec_bit (rec n x i : Nat) (hi : i < n) :
    bandAssign rec n x (rec + i) = Nat.testBit x i := by
  simp only [bandAssign]
  rw [if_pos (by omega), show rec + i - rec = i by omega]

/-! ## §5. ★★★★★★ THE LANE'S HEADLINE -/

/-- ★ THE PER-PAIR READ-OFF. -/
theorem pair_read (dim n rec s x y : Nat) (hnr : n ≤ rec) (hfit : rec + n ≤ dim)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) (hs : s < 2 ^ n) :
    readsProb dim rec n s
        (c_eval (recLoop dim rec n) (outerOf dim (bandAssign 0 n x) (bandAssign 0 n y)))
      = if x = y then (if x = s then (1 : ℂ) else 0) else 0 := by
  rw [recLoop_outerOf dim rec n hnr hfit _ _
      (fun i hi => bandAssign_high 0 n x (rec + i) (by omega))
      (fun i hi => bandAssign_high 0 n y (rec + i) (by omega))]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos (fun _ _ => rfl), if_pos rfl, mvAll_bandAssign rec n x hnr, readsProb_pure _ _ _ _ hfit]
    by_cases hxs : x = s
    · subst hxs
      rw [if_pos rfl, if_pos]
      intro i hi
      exact bandAssign_rec_bit rec n x i hi
    · rw [if_neg hxs, if_neg]
      intro hc
      exact hxs (testBit_ext n x s hx hs
        (fun i hi => by rw [← bandAssign_rec_bit rec n x i hi]; exact hc i hi))
  · rw [if_neg hxy, if_neg]
    · exact readsProb_zero
    · intro hc
      exact hxy (testBit_ext n x y hx hy (fun i hi => by
        rw [← bandAssign_low n x i hi, ← bandAssign_low n y i hi]; exact hc i hi))

/-- ★★★★★★ **THE LAST LINK.**  From the pre-measurement superposition on the INPUT band, the
    record band reads `s` with probability EXACTLY `|α s|²`.

    ⚠ WHAT IS ASSUMED ABOUT THE PRE-MEASUREMENT STATE: it is
    `superOf dim (Finset.range (2^n)) α (bandAssign 0 n)` — an arbitrary superposition over the
    `2^n` computational-basis states of the input band `[0,n)`, with EVERY other wire (ancillas
    and the whole record band) at `|0⟩`.  That is exactly the shape L1's
    `grover_iterate_on_superOf_unconditional` produces.  Nothing is assumed about `α`: no
    normalisation, no positivity.

    ⚠ `hnr : n ≤ rec` is `GroverW`'s band-layout clause (`n ≤ anc` and `anc + (n-2) ≤ rec`);
    `hfit : rec + n ≤ dim` is `GroverW.hdim`; `hs : s < 2^n` is `GroverW.hs`. -/
theorem readsProb_recLoop_superOf (dim n rec s : Nat) (hnr : n ≤ rec) (hfit : rec + n ≤ dim)
    (hs : s < 2 ^ n) (α : Nat → ℂ) :
    readsProb dim rec n s
        (c_eval (recLoop dim rec n) (superOf dim (Finset.range (2 ^ n)) α (bandAssign 0 n)))
      = α s * star (α s) := by
  show readsProb dim rec n s (c_eval (recLoop dim rec n)
    (∑ x ∈ Finset.range (2 ^ n), ∑ y ∈ Finset.range (2 ^ n),
      (α x * star (α y)) • outerOf dim (bandAssign 0 n x) (bandAssign 0 n y))) = _
  rw [FormalRV.Framework.BaseCom.c_eval_finset_sum, readsProb_sum]
  have hstep : ∀ x ∈ Finset.range (2 ^ n),
      readsProb dim rec n s (c_eval (recLoop dim rec n)
        (∑ y ∈ Finset.range (2 ^ n),
          (α x * star (α y)) • outerOf dim (bandAssign 0 n x) (bandAssign 0 n y)))
        = if x = s then α x * star (α x) else 0 := by
    intro x hxmem
    have hx : x < 2 ^ n := Finset.mem_range.mp hxmem
    rw [FormalRV.Framework.BaseCom.c_eval_finset_sum, readsProb_sum]
    have hinner : ∀ y ∈ Finset.range (2 ^ n),
        readsProb dim rec n s (c_eval (recLoop dim rec n)
          ((α x * star (α y)) • outerOf dim (bandAssign 0 n x) (bandAssign 0 n y)))
          = if y = x then (if x = s then α x * star (α x) else 0) else 0 := by
      intro y hymem
      have hy : y < 2 ^ n := Finset.mem_range.mp hymem
      rw [FormalRV.Framework.BaseCom.c_eval_smul, readsProb_smul,
        pair_read dim n rec s x y hnr hfit hx hy hs]
      by_cases hxy : x = y
      · subst hxy
        rw [if_pos rfl, if_pos rfl]
        by_cases hxs : x = s
        · rw [if_pos hxs, if_pos hxs, mul_one]
        · rw [if_neg hxs, if_neg hxs, mul_zero]
      · rw [if_neg hxy, if_neg (fun hc => hxy hc.symm), mul_zero]
    rw [Finset.sum_congr rfl hinner,
      Finset.sum_eq_single_of_mem x hxmem (fun b _ hb => if_neg hb), if_pos rfl]
  rw [Finset.sum_congr rfl hstep,
    Finset.sum_eq_single_of_mem s (Finset.mem_range.mpr hs) (fun b _ hb => if_neg hb), if_pos rfl]

/-- The same number as a REAL squared modulus, which is the shape `groverProb` is stated in. -/
theorem readsProb_recLoop_superOf_normSq (dim n rec s : Nat) (hnr : n ≤ rec)
    (hfit : rec + n ≤ dim) (hs : s < 2 ^ n) (α : Nat → ℂ) :
    readsProb dim rec n s
        (c_eval (recLoop dim rec n) (superOf dim (Finset.range (2 ^ n)) α (bandAssign 0 n)))
      = ((Complex.normSq (α s) : ℝ) : ℂ) := by
  rw [readsProb_recLoop_superOf dim n rec s hnr hfit hs α, Complex.normSq_eq_conj_mul_self]
  rw [mul_comm]
  rfl

/-! ## §6. `recLoop` IS THE PROGRAM'S OWN RECORD BAND — not a circuit I invented -/

theorem recLoop_eq_foldl (dim rec : Nat) : ∀ m : Nat,
    recLoop dim rec m
      = (List.range m).foldl (fun acc k => Com.useq acc (recCell dim k (rec + k))) Com.cskip := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append]
      show Com.useq (recLoop dim rec k) (recCell dim k (rec + k)) = _
      rw [ih]
      rfl

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-- ★★ THE ELABORATED RECORD BAND LOWERS TO A FOLD OF `recCell`s — the EQUATIONAL companion of
    `FormalRV.Examples.Grover.Spec.recordBand_lowers`, which only says `isSome`.

    ⚠⚠ **THE RECORD INDEX IS NO LONGER SHIFTED BY `off`, AND THE TERM NAMED HERE CHANGED WITH IT.**
    It used to read `off + (recE.eval … + (0 + k))`; `Circ.toBaseCom`'s `.measure` / `.cif` arms
    shift the QUBIT index by `off` and leave the RECORD index alone, matching `Circ.runAt`
    (`rd s.c (c.eval env aenv)` against `rd s.q (off + …)`).  Writing `off +` on the record would
    simply not be the emitted term.  ⚠ At `off = 0` — the only offset the Grover program uses — old
    and new coincide, so nothing downstream weakened.

    The elaboration chain is one step shorter than it was: `mzInto`'s `cif` body is a bare `X`, so
    the old `elab_seq ; elab_CX` pair is gone. -/
theorem recordBand_lowers_eq {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat)
    (nE recE : GExpr) :
    (elabAt groverGenv aenv (g + 5) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.mzInto (.var "i") (recE.add (.var "i"))))).toBaseCom aenv dim envL off
      = some ((List.range (nE.eval env aenv - 0)).foldl
          (fun acc k => Com.useq acc
            (recCell dim (off + (0 + k))
              (recE.eval (("i", 0 + k) :: env) aenv + (0 + k)))) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  exact FormalRV.Examples.Grover.Spec.lower_unrollAsc_eq (fun k => by
    rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    rfl) _

/-- ★★★ AT GROVER'S OWN ENVIRONMENT the record band IS `recLoop dim (rec + n) n`.

    ⚠⚠ **THE BAND BASE IS `rec + n`, NOT `rec` (2026-08-18).**  Under the 0-based private-record
    convention a program's surface slot `c[j]` denotes record wire `qubits + j`, and `grover`
    declares `q: rec + n` — so its readout cell is `mzInto i ((rec + n) + i)`.  Stating this at
    `rec` was not merely a weaker claim: `(GExpr.var "rec").add (.var "i")` is a DIFFERENT term
    from the program's, so `hC` could not be discharged at `FormalRV.QParamSpec.Programs.grover` at all and
    the lane below was unreachable while still compiling.  That is the vacuity shape this file
    exists to rule out, so it is fixed here rather than worked around at the call sites.
    `recordBand_lowers_eq` needed no change — it was already parametric in `recE`. -/
theorem grover_recordBand_is_recLoop (dim n k s anc rec : Nat) (g : Nat) :
    (elabAt groverGenv [] (g + 5) (groverEnv n k s anc rec)
        (Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i"))))).toBaseCom
        [] dim (groverEnv n k s anc rec) 0
      = some (recLoop dim (rec + n) n) := by
  rw [recordBand_lowers_eq [] (groverEnv n k s anc rec) (groverEnv n k s anc rec) g 0
    (.var "n") ((GExpr.var "rec").add (.var "n")), recLoop_eq_foldl]
  congr 1
  show (List.range (n - 0)).foldl
      (fun acc j => Com.useq acc (recCell dim (0 + (0 + j)) (rec + n + (0 + j)))) Com.cskip
    = (List.range n).foldl (fun acc j => Com.useq acc (recCell dim j (rec + n + j))) Com.cskip
  simp only [Nat.sub_zero, Nat.zero_add]

/-- ★★★★★★ **THE LANE, ON THE PROGRAM'S OWN LOWERING.**  `Crec` is quantified and pinned by the
    lowering equation, so nothing here is about a circuit invented in this file.

    ⚠ **`hnr` IS GONE, AND THAT IS A STRENGTHENING.**  The old separation hypothesis `n ≤ rec`
    said "the record band starts above the data band".  With the band at `rec + n` the same fact
    is `n ≤ rec + n`, which holds for every `rec` — so demanding it of the caller would be a
    hypothesis that no instantiation can fail.  `hfit` becomes `rec + n + n ≤ dim`, which is
    exactly `GroverW.hdim`; the caller hands it over verbatim rather than deriving it. -/
theorem grover_readsProb_of_premeasurement
    (dim n k s anc rec g : Nat) (hfit : rec + n + n ≤ dim) (hs : s < 2 ^ n)
    (α : Nat → ℂ) (Crec : BaseCom dim)
    (hC : (elabAt groverGenv [] (g + 5) (groverEnv n k s anc rec)
            (Circ.forRange "i" (.lit 0) (.var "n")
              (Circ.mzInto (.var "i")
                (((GExpr.var "rec").add (.var "n")).add (.var "i"))))).toBaseCom []
            dim (groverEnv n k s anc rec) 0 = some Crec) :
    readsProb dim (rec + n) n s
        (c_eval Crec (superOf dim (Finset.range (2 ^ n)) α (bandAssign 0 n)))
      = α s * star (α s) := by
  have hEq : Crec = recLoop dim (rec + n) n :=
    Option.some.inj ((hC.symm).trans (grover_recordBand_is_recLoop dim n k s anc rec g))
  rw [hEq]
  exact readsProb_recLoop_superOf dim n (rec + n) s (Nat.le_add_left n rec) hfit hs α

/-- ⚠ NON-VACUITY ANCHOR: `recLoop 6 4 2` is LITERALLY the record-band subterm of
    `FormalRV.Examples.Grover.Spec.gN_lower` (`FormalRV/QParamSpec/Grover.lean`), by `rfl`.

    ⚠ **THE TERM CHANGED WITH THE CELL, AND IT WAS RE-READ OFF `gN_lower`, NOT GUESSED.**  Each
    cell was `meas q cskip cskip ⨾ meas q (CNOT q r ⨾ X q) cskip`; it is now
    `meas q (X r) cskip ⨾ meas r (X q) cskip`.  Two `Com.meas` per released qubit as before, but ONE
    `Com.embedU` where there were two — the Clifford `groverCost` lost. -/
theorem recLoop_matches_gN_lower :
    recLoop 6 4 2 =
      Com.useq
        (Com.useq Com.cskip
          (Com.useq (Com.meas 0 (Com.embedU (BaseUCom.X 4)) Com.cskip)
            (Com.meas 4 (Com.embedU (BaseUCom.X 0)) Com.cskip)))
        (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 5)) Com.cskip)
          (Com.meas 5 (Com.embedU (BaseUCom.X 1)) Com.cskip)) := rfl

#print axioms readsProb_recLoop_superOf
#print axioms readsProb_recLoop_superOf_normSq
#print axioms grover_recordBand_is_recLoop
#print axioms grover_readsProb_of_premeasurement
#print axioms recLoop_matches_gN_lower

#verify_clean FormalRV.Examples.Grover.Spec.Read.pair_read
#verify_clean FormalRV.Examples.Grover.Spec.Read.readsProb_recLoop_superOf
#verify_clean FormalRV.Examples.Grover.Spec.Read.readsProb_recLoop_superOf_normSq
#verify_clean FormalRV.Examples.Grover.Spec.Read.grover_recordBand_is_recLoop
#verify_clean FormalRV.Examples.Grover.Spec.Read.grover_readsProb_of_premeasurement

end FormalRV.Examples.Grover.Spec.Read
