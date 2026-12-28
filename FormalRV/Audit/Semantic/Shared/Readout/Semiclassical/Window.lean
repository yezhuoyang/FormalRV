import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Cell
import FormalRV.QParamSpec.Basis.Readout.AdaptiveReadout
import FormalRV.QParamSpec.Hoare.Frame.ResetFrame

/-!
# A window of semiclassical stages, on a superposition

`windowCells` runs `n` stages (`Cell.stageCell`) in order: stage `i` reads data qubit `q i` into
the fresh record `k i`, after rotations guarded by the records `wire i t`, `t < D i`.  On a
superposition whose labels agree, at each stage, on the guards that stage reads
(`hguard`: they read `guard i b t` on every label of outcome history `b`) and whose records are
fresh when written (`hfresh`), the window leaves one pure superposition per outcome word
`b < 2^n` (`windowCells_superOf`):

* the label is `windowOut n q k b`: record `k i := b_i` and `q i := 0`, stage after stage;
* the amplitude is multiplied by `∏_{i<n} stageFactor (D i) (angle i) (guard i b) b_i a_i`,
  `a_i` the data bit stage `i` reads.

The guards are those of the label at the stage's own time (`windowOut i`), so a guard may read a
record an earlier stage of the window wrote.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParamSpec.BasisAdaptiveReadout (sum_range_pow_succ_high)
open FormalRV.QParamSpec.Hoare (ComAvoids)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)

/-- `n` stages in sequence, stage `i` with its own wires and rotations. -/
noncomputable def windowCells (dim n : Nat) (q k D : Nat → Nat) (wire : Nat → Nat → Nat)
    (angle : Nat → Nat → ℝ) : BaseCom dim :=
  (List.range n).foldl (fun acc i ↦ Com.useq acc
    (stageCell dim (q i) (k i) (D i) (wire i) (angle i))) Com.cskip

/-- The label after the first `n` stages of the outcome word `b`. -/
def windowOut (q k : Nat → Nat) : Nat → Nat → (Nat → Bool) → Nat → Bool
  | 0, _, f => f
  | n + 1, b, f => stageOut (q n) (k n) (b.testBit n) (windowOut q k n b f)

/-- The first `n` stages read only the first `n` outcome bits. -/
theorem windowOut_low (q k : Nat → Nat) :
    ∀ (n b b' : Nat) (f : Nat → Bool), (∀ i < n, b.testBit i = b'.testBit i) →
      windowOut q k n b f = windowOut q k n b' f
  | 0, _, _, _, _ => rfl
  | n + 1, b, b', f, h => by
      simp only [windowOut]
      rw [h n (by omega), windowOut_low q k n b b' f (fun i hi ↦ h i (by omega))]

/-- The window's amplitude factor for the outcome word `b`, the data bit of stage `i` read from
`a i`. -/
noncomputable def windowFactor (n : Nat) (D : Nat → Nat) (angle : Nat → Nat → ℝ)
    (guard : Nat → Nat → Nat → Bool) (b : Nat) (a : Nat → Bool) : ℂ :=
  ∏ i ∈ Finset.range n, stageFactor (D i) (angle i) (guard i b) (b.testBit i) (a i)

theorem testBit_add_two_pow_lt (b n i : Nat) (hi : i < n) (β : Nat) :
    (b + 2 ^ n * β).testBit i = b.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  congr 2
  have h : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← pow_add]; congr 1; omega
  rw [h, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
  have hd : 2 ^ (n - i) * β = 2 * (2 ^ (n - i - 1) * β) := by
    rw [← mul_assoc, ← pow_succ']; congr 2; omega
  rw [hd, Nat.add_mul_mod_self_left]

theorem testBit_add_two_pow_top (b n : Nat) (hb : b < 2 ^ n) (β : Nat) (hβ : β < 2) :
    (b + 2 ^ n * β).testBit n = decide (β = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hb, zero_add,
    Nat.mod_eq_of_lt hβ]

/-- **The window on a superposition.** -/
theorem windowCells_superOf {ι : Type} (dim : Nat) (q k D : Nat → Nat)
    (wire : Nat → Nat → Nat) (angle : Nat → Nat → ℝ) (guard : Nat → Nat → Nat → Bool)
    (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    ∀ n, (∀ i < n, q i < dim) → (∀ i < n, k i < dim) → (∀ i < n, q i ≠ k i) →
    (∀ i < n, ∀ t < D i, wire i t < dim) →
    (∀ i < n, ∀ b, ∀ x ∈ S, windowOut q k i b (F x) (k i) = false) →
    (∀ i < n, ∀ b, ∀ x ∈ S, ∀ t < D i, windowOut q k i b (F x) (wire i t) = guard i b t) →
    (∀ i < n, ∀ b b', (∀ j < i, b.testBit j = b'.testBit j) → guard i b = guard i b') →
    c_eval (windowCells dim n q k D wire angle) (superOf dim S α F) =
      ∑ b ∈ Finset.range (2 ^ n), superOf dim S
        (fun x ↦ α x * windowFactor n D angle guard b
          (fun i ↦ windowOut q k i b (F x) (q i)))
        (fun x ↦ windowOut q k n b (F x)) := by
  intro n
  induction n with
  | zero =>
      intro _ _ _ _ _ _ _
      simp [windowCells, windowFactor, windowOut]
  | succ n ih =>
      intro hq hk hqk hw hfresh hguard hgl
      have IH := ih (fun i hi ↦ hq i (by omega)) (fun i hi ↦ hk i (by omega))
        (fun i hi ↦ hqk i (by omega)) (fun i hi ↦ hw i (by omega))
        (fun i hi ↦ hfresh i (by omega)) (fun i hi ↦ hguard i (by omega))
        (fun i hi ↦ hgl i (by omega))
      rw [windowCells, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        c_eval_useq, ← windowCells, IH, c_eval_finset_sum, sum_range_pow_succ_high]
      refine Finset.sum_congr rfl (fun b hb ↦ ?_)
      have hb' : b < 2 ^ n := Finset.mem_range.mp hb
      -- the outcome histories `b` and `2^n + b` agree below `n`
      have hlo : ∀ (β : Nat), β < 2 → ∀ i ≤ n, ∀ f : Nat → Bool,
          windowOut q k i (b + 2 ^ n * β) f = windowOut q k i b f := by
        intro β hβ i hi f
        exact windowOut_low q k i _ _ f (fun j hj ↦ testBit_add_two_pow_lt b n j (by omega) β)
      have hgl0 : ∀ (β : Nat), β < 2 → ∀ i ≤ n,
          guard i (b + 2 ^ n * β) = guard i b := by
        intro β hβ i hi
        exact hgl i (by omega) _ _ (fun j hj ↦ testBit_add_two_pow_lt b n j (by omega) β)
      rw [stageCell_superOf dim (q n) (k n) (D n) (wire n) (angle n) (hq n (by omega))
        (hk n (by omega)) (hqk n (by omega)) (hw n (by omega)) S _ _ (guard n b)
        (fun x hx t ht ↦ hguard n (by omega) b x hx t ht) (fun x hx ↦ hfresh n (by omega) b x hx)]
      have e0 : 2 ^ n + b = b + 2 ^ n * 1 := by ring
      have ebit0 : b.testBit n = false := Nat.testBit_eq_false_of_lt hb'
      have ebit1 : (2 ^ n + b).testBit n = true := by
        rw [e0, testBit_add_two_pow_top b n hb' 1 (by norm_num)]; rfl
      refine congrArg₂ (· + ·) ?_ ?_
      · -- outcome `0` at stage `n`
        unfold superOf
        refine Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦ ?_))
        simp only [windowOut, ebit0]
        congr 2
        · unfold windowFactor
          rw [Finset.prod_range_succ, ebit0]
          ring_nf
        · unfold windowFactor
          rw [Finset.prod_range_succ, ebit0]
          ring_nf
      · -- outcome `1` at stage `n`
        have hw1 : ∀ i ≤ n, ∀ f : Nat → Bool, windowOut q k i (2 ^ n + b) f = windowOut q k i b f :=
          fun i hi f ↦ by rw [e0]; exact hlo 1 (by norm_num) i hi f
        have hg1 : ∀ i ≤ n, guard i (2 ^ n + b) = guard i b :=
          fun i hi ↦ by rw [e0]; exact hgl0 1 (by norm_num) i hi
        have hbit : ∀ i < n, (2 ^ n + b).testBit i = b.testBit i := fun i hi ↦ by
          rw [e0]; exact testBit_add_two_pow_lt b n i hi 1
        unfold superOf
        refine Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦ ?_))
        simp only [windowOut, ebit1, hw1 n le_rfl]
        have hf : ∀ (z : ι), windowFactor (n + 1) D angle guard (2 ^ n + b)
            (fun i ↦ windowOut q k i (2 ^ n + b) (F z) (q i)) =
            windowFactor n D angle guard b (fun i ↦ windowOut q k i b (F z) (q i)) *
              stageFactor (D n) (angle n) (guard n b) true (windowOut q k n b (F z) (q n)) := by
          intro z
          unfold windowFactor
          simp only [Finset.prod_range_succ]
          rw [ebit1, hg1 n le_rfl, hw1 n le_rfl]
          congr 1
          refine Finset.prod_congr rfl (fun i hi ↦ ?_)
          have hi' := Finset.mem_range.mp hi
          rw [hbit i hi', hg1 i (by omega), hw1 i (by omega)]
        rw [hf x, hf y]
        ring_nf

/-! ## What the window touches -/

/-- A stage avoids every wire it neither reads, writes nor rotates. -/
theorem stageCell_avoids (dim q k D : Nat) (wire : Nat → Nat) (angle : Nat → ℝ) (w : Nat)
    (hq : w ≠ q) (hk : w ≠ k) (hw : ∀ t < D, wire t ≠ w) :
    ComAvoids w (stageCell dim q k D wire angle) := by
  have hrot : ∀ n, n ≤ D → ComAvoids w (rotCells dim q n wire angle) := by
    intro n
    induction n with
    | zero => intro _; exact ComAvoids.cskip
    | succ n ih =>
        intro hn
        have e : rotCells dim q (n + 1) wire angle = Com.useq (rotCells dim q n wire angle)
            (Com.meas (wire n) (Com.embedU (BaseUCom.Rz (angle n) q)) Com.cskip) := by
          simp only [rotCells, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [e]
        exact ComAvoids.useq (ih (by omega))
          (ComAvoids.meas _ (hw n (by omega)) (ComAvoids.embedU _ hq) ComAvoids.cskip)
  exact ComAvoids.useq (hrot D le_rfl) (ComAvoids.useq (ComAvoids.embedU _ hq)
    (ComAvoids.useq (ComAvoids.meas _ (Ne.symm hq) (ComAvoids.embedU _ hk) ComAvoids.cskip)
      (ComAvoids.meas _ (Ne.symm hk) (ComAvoids.embedU _ hq) ComAvoids.cskip)))

/-- **The window avoids every wire none of its stages names.** -/
theorem windowCells_avoids (dim n : Nat) (q k D : Nat → Nat) (wire : Nat → Nat → Nat)
    (angle : Nat → Nat → ℝ) (w : Nat)
    (h : ∀ i < n, w ≠ q i ∧ w ≠ k i ∧ ∀ t < D i, wire i t ≠ w) :
    ComAvoids w (windowCells dim n q k D wire angle) := by
  induction n with
  | zero => exact ComAvoids.cskip
  | succ n ih =>
      have e : windowCells dim (n + 1) q k D wire angle =
          Com.useq (windowCells dim n q k D wire angle)
            (stageCell dim (q n) (k n) (D n) (wire n) (angle n)) := by
        simp only [windowCells, List.range_succ, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
      rw [e]
      obtain ⟨h1, h2, h3⟩ := h n (by omega)
      exact ComAvoids.useq (ih (fun i hi ↦ h i (by omega)))
        (stageCell_avoids _ _ _ _ _ _ w h1 h2 h3)

/-- **On contiguous bands the window's label is closed-form**: the data band cleared, the
outcome word written on the record band. -/
theorem windowOut_contig (qb kb : Nat) (b : Nat) (f : Nat → Bool) (n : Nat)
    (hdis : qb + n ≤ kb ∨ kb + n ≤ qb) :
    windowOut (fun i ↦ qb + i) (fun i ↦ kb + i) n b f = fun w ↦
      if qb ≤ w ∧ w < qb + n then false
      else if kb ≤ w ∧ w < kb + n then b.testBit (w - kb) else f w := by
  induction n with
  | zero =>
      funext w
      simp only [windowOut]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ n ih =>
      funext w
      simp only [windowOut, stageOut]
      rw [ih (by omega)]
      simp only [update]
      split_ifs <;> first | rfl | omega | simp_all

#verify_clean windowOut_low
#verify_clean windowCells_superOf
#verify_clean windowCells_avoids
#verify_clean windowOut_contig

end FormalRV.Audit.Shared.Semiclassical
