import FormalRV.QParamSpec.Hoare.Measure.ExpMeasure
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairRail

/-!
# One stage of a recycled semiclassical readout, on a superposition

The stage that reads data qubit `q` into the fresh record `k`:

    for t < D: when c[wire t]: Rz(q, angle t)        -- the feedback rotations
    H(q)
    measure q ↦ c[k]
    when c[k]: X(q)                                   -- reset, so `q` can be reused

lowers to `stageCell` (`Circ.toBaseCom`: `cif r b ↦ Com.meas r b cskip`, `measure q c ↦
writeCell q c`).  On a superposition whose labels agree on every record the rotations read
(`F x (wire t) = c t`) and whose record `k` is clear, the stage is the sum of two pure
superpositions, one per outcome `b` (`stageCell_superOf`): the label goes to `stageOut q k b`
(record `k := b`, `q := 0`) and the amplitude is multiplied by

    (√2/2) · (if F x q then rotW · (−1)^b else 1),    rotW = ∏_{t<D, c t} e^{i·angle t}.

Coherence between the two outcomes is removed, as by the real channel; coherence between labels
inside one outcome is kept.  Pair channels: `rotCells_pair`, `stageCell_pair`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.Hoare (hadamard_mzInto_pair_channel)
open Matrix

/-- The feedback rotations: rotation `t` turns `q` by `angle t` when record `wire t` reads `1`. -/
noncomputable def rotCells (dim q D : Nat) (wire : Nat → Nat) (angle : Nat → ℝ) : BaseCom dim :=
  (List.range D).foldl (fun acc t ↦ Com.useq acc
    (Com.meas (wire t) (Com.embedU (BaseUCom.Rz (angle t) q)) Com.cskip)) Com.cskip

/-- The stage: the rotations, a Hadamard, the measurement into `k`, and the reset of `q`. -/
noncomputable def stageCell (dim q k D : Nat) (wire : Nat → Nat) (angle : Nat → ℝ) : BaseCom dim :=
  Com.useq (rotCells dim q D wire angle)
    (Com.useq (Com.embedU (BaseUCom.H q)) (Com.useq (writeCell dim q k) (writeCell dim k q)))

/-- The coefficient rotation `t` puts on a pair: its phase on both labels when the guard reads `1`
on both, `1` when it reads `0` on both, and `0` when the guards disagree. -/
noncomputable def rotKappa (q : Nat) (wire : Nat → Nat) (angle : Nat → ℝ) (t : Nat)
    (f g : Nat → Bool) : ℂ :=
  cifKappa (wire t) (fun f g ↦ rzPhase (angle t) (f q) * star (rzPhase (angle t) (g q))) f g

/-- ★ **The rotations' pair channel**: a scalar, the labels unchanged. -/
theorem rotCells_pair (dim q D : Nat) (wire : Nat → Nat) (angle : Nat → ℝ) (hq : q < dim)
    (hw : ∀ t < D, wire t < dim) (f g : Nat → Bool) :
    c_eval (rotCells dim q D wire angle) (outerOf dim f g) =
      (∏ t ∈ Finset.range D, rotKappa q wire angle t f g) • outerOf dim f g := by
  induction D with
  | zero => simp [rotCells]
  | succ D ih =>
      have ih' := ih (fun t ht ↦ hw t (by omega))
      rw [rotCells, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        c_eval_useq, ← rotCells, ih', c_eval_smul,
        cif_pair_channel dim (wire D) (hw D (by omega)) _ id _
          (fun f g ↦ by rw [embedU_Rz_pair dim q hq]; rfl) f g, Finset.prod_range_succ,
        smul_smul]
      simp [cifSem, rotKappa]

/-- The label after the stage: record `k` set to the outcome, `q` reset. -/
def stageOut (q k : Nat) (b : Bool) (f : Nat → Bool) : Nat → Bool :=
  update (update f k b) q false

/-- ★★ **The stage's pair channel**, on a fresh record `k`. -/
theorem stageCell_pair (dim q k D : Nat) (wire : Nat → Nat) (angle : Nat → ℝ) (hq : q < dim)
    (hk : k < dim) (hqk : q ≠ k) (hw : ∀ t < D, wire t < dim) (f g : Nat → Bool)
    (hf : f k = false) (hg : g k = false) :
    c_eval (stageCell dim q k D wire angle) (outerOf dim f g) =
      (∏ t ∈ Finset.range D, rotKappa q wire angle t f g) •
        (((1 : ℂ) / 2) • outerOf dim (stageOut q k false f) (stageOut q k false g) +
          ((if f q then (-1 : ℂ) else 1) * (if g q then (-1 : ℂ) else 1) * (1 / 2)) •
            outerOf dim (stageOut q k true f) (stageOut q k true g)) := by
  rw [stageCell, c_eval_useq, rotCells_pair dim q D wire angle hq hw, c_eval_smul]
  congr 1
  exact hadamard_mzInto_pair_channel dim q k hq hk hqk f g hf hg

/-- The rotations' phase on a set data bit, for fixed guards `c`. -/
noncomputable def rotW (D : Nat) (angle : Nat → ℝ) (c : Nat → Bool) : ℂ :=
  ∏ t ∈ Finset.range D, (if c t then Complex.exp ((angle t : ℂ) * Complex.I) else 1)

/-- The amplitude factor of outcome `b` on a label whose data bit is `a`. -/
noncomputable def stageFactor (D : Nat) (angle : Nat → ℝ) (c : Nat → Bool) (b a : Bool) : ℂ :=
  (Real.sqrt 2 / 2 : ℂ) * (if a then rotW D angle c * (if b then -1 else 1) else 1)

/-- The factor reads the guards below `D` only. -/
theorem stageFactor_congr (D : Nat) (angle : Nat → ℝ) (c c' : Nat → Bool) (b a : Bool)
    (h : ∀ t < D, c t = c' t) : stageFactor D angle c b a = stageFactor D angle c' b a := by
  unfold stageFactor rotW
  rw [Finset.prod_congr rfl (fun t ht ↦ by rw [h t (Finset.mem_range.mp ht)])]

/-- On labels whose guards read `c`, the rotations' coefficient is a product of phases. -/
theorem rotKappa_fixed (q : Nat) (wire : Nat → Nat) (angle : Nat → ℝ) (D : Nat)
    (c : Nat → Bool) (f g : Nat → Bool) (hf : ∀ t < D, f (wire t) = c t)
    (hg : ∀ t < D, g (wire t) = c t) :
    ∏ t ∈ Finset.range D, rotKappa q wire angle t f g =
      (if f q then rotW D angle c else 1) * star (if g q then rotW D angle c else 1) := by
  have hstep : ∀ t ∈ Finset.range D, rotKappa q wire angle t f g =
      (if c t then rzPhase (angle t) (f q) else 1) *
        star (if c t then rzPhase (angle t) (g q) else 1) := by
    intro t ht
    have ht' := Finset.mem_range.mp ht
    unfold rotKappa cifKappa
    rw [hf t ht', hg t ht', if_pos rfl]
    cases c t <;> simp
  rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib]
  have hrot : ∀ (h : Nat → Bool), ∏ t ∈ Finset.range D,
      (if c t then rzPhase (angle t) (h q) else 1) = if h q then rotW D angle c else 1 := by
    intro h
    cases hq : h q
    · simp [rzPhase]
    · simp [rzPhase, rotW]
  rw [hrot f, ← star_prod, hrot g]

/-- The density of a pure superposition, as a product of its vector and the vector's adjoint. -/
theorem superOf_eq_outer {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ)
    (F : ι → (Nat → Bool)) :
    superOf dim S α F = (∑ x ∈ S, α x • f_to_vec dim (F x)) *
      (∑ x ∈ S, α x • f_to_vec dim (F x))ᴴ := by
  unfold superOf outerOf
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- ★★★ **The stage on a superposition.**  When every label reads the same guards `c` and has a
clear record `k`, the stage leaves one pure superposition per outcome, each label sent to
`stageOut q k b` with the amplitude multiplied by `stageFactor … b (F x q)`. -/
theorem stageCell_superOf {ι : Type} (dim q k D : Nat) (wire : Nat → Nat) (angle : Nat → ℝ)
    (hq : q < dim) (hk : k < dim) (hqk : q ≠ k) (hw : ∀ t < D, wire t < dim)
    (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) (c : Nat → Bool)
    (hrec : ∀ x ∈ S, ∀ t < D, F x (wire t) = c t) (hk0 : ∀ x ∈ S, F x k = false) :
    c_eval (stageCell dim q k D wire angle) (superOf dim S α F) =
      superOf dim S (fun x ↦ α x * stageFactor D angle c false (F x q))
          (fun x ↦ stageOut q k false (F x)) +
        superOf dim S (fun x ↦ α x * stageFactor D angle c true (F x q))
          (fun x ↦ stageOut q k true (F x)) := by
  have hs : star ((Real.sqrt 2 / 2 : ℂ)) = (Real.sqrt 2 / 2 : ℂ) := by
    have e : ((Real.sqrt 2 / 2 : ℂ)) = (((Real.sqrt 2 / 2 : ℝ)) : ℂ) := by push_cast; ring
    rw [e, Complex.star_def, Complex.conj_ofReal]
  have hhalf : (Real.sqrt 2 / 2 : ℂ) * (Real.sqrt 2 / 2) = 1 / 2 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc (Real.sqrt 2 / 2 : ℂ) * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 4 := by ring
      _ = 1 / 2 := by rw [h2]; norm_num
  unfold superOf
  rw [c_eval_finset_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [c_eval_finset_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y hy ↦ ?_)
  rw [c_eval_smul, stageCell_pair dim q k D wire angle hq hk hqk hw _ _ (hk0 x hx) (hk0 y hy),
    rotKappa_fixed q wire angle D c _ _ (hrec x hx) (hrec y hy), smul_add, smul_smul, smul_smul,
    smul_add, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> unfold stageFactor <;> rw [star_mul', star_mul', hs, ← hhalf] <;>
    cases hfx : F x q <;> cases hfy : F y q <;>
    simp only [hfx, hfy, if_true, if_false, Bool.false_eq_true, star_one, star_mul', star_neg] <;>
    ring_nf

#verify_clean rotCells_pair
#verify_clean stageCell_pair
#verify_clean rotKappa_fixed
#verify_clean stageFactor_congr
#verify_clean superOf_eq_outer
#verify_clean stageCell_superOf

end FormalRV.Audit.Shared.Semiclassical
