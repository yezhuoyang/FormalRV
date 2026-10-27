import FormalRV.Descent.Passes.Observable.ObsError
import FormalRV.QParamSpecPPM.Regions.ApproximateRegionComposition
import FormalRV.QParamSpecPPM.ScopedPackets.SourceSequenceAssociation

/-!
# Observable capsules

`OCapsule` is the region contract of the pass chain.  The target command `Cp` implements an ideal
map `I` on the data up to an error `ε` that every observable on the data (`DObs`: norm at most
one, trivial on every wire from `D` on) can see:

    ‖tr (O · (Cp ρ − I ρ))‖ ≤ ε · tr ρ      for positive ρ clean on the region's pool.

The ideal is the source channel, or for a synthesised rotation the rotation itself.  The target's
resources — ancillas, records, the parity workspace — live at wires from `D` on, so their junk is
invisible to these observables and does not appear in the contract.

What the contract keeps is what composition needs: the pool bounds, the target's preservation
of future clean resources, positivity and trace for the target, cleanliness and a dual on data
observables for the ideal.  Then:

* `seq` adds the two errors — the dual of a channel maps data observables to data observables;
* `cond` restricts a body's contract to the branch a retained record selects, with no condition
  on the rest of the program, because nothing of the branch survives outside the data;
* an exact capsule whose junk is invisible to data observables is one with error zero
  (`of_exact`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK c_eval_trace_preserving c_eval_psd_preserving)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool pool_sub mem_pool pool_bounds)
open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt)
open FormalRV.QParamPPM.MeasureResetCore (SuppAt suppAt_conj)
open FormalRV.QParamSpecPPM.SourceSequenceAssociation (Related)
open Matrix
open scoped ComplexOrder

variable {dim D M : Nat}

/-! ## Operators trivial on a wire -/

theorem commutesAt_one (w : Nat) : CommutesAt (1 : Square dim) w := fun V ↦ by simp

theorem commutesAt_high {N : Square dim} {w : Nat} (hw : dim ≤ w) : CommutesAt N w := fun V ↦ by
  rw [pad_u_ill_typed _ hw]; simp

theorem commutesAt_mul {A B : Square dim} {w : Nat} (hA : CommutesAt A w) (hB : CommutesAt B w) :
    CommutesAt (A * B) w := fun V ↦ by
  rw [Matrix.mul_assoc, hB V, ← Matrix.mul_assoc, hA V, Matrix.mul_assoc]

theorem commutesAt_add {A B : Square dim} {w : Nat} (hA : CommutesAt A w) (hB : CommutesAt B w) :
    CommutesAt (A + B) w := fun V ↦ by rw [Matrix.add_mul, Matrix.mul_add, hA V, hB V]

theorem commutesAt_proj {r w : Nat} (b : Bool) (hrw : r ≠ w) :
    CommutesAt (BaseUCom.proj r dim b) w := fun V ↦ by
  by_cases hw : w < dim
  · exact proj_comm_pad dim w r b V hw (Ne.symm hrw)
  · exact commutesAt_high (Nat.le_of_not_lt hw) V

theorem commutesAt_dualC' {w : Nat} (C : BaseCom dim) (hC : ComFresh w C) {N : Square dim}
    (hN : CommutesAt N w) : CommutesAt (dualC C N) w := by
  by_cases hw : w < dim
  · exact commutesAt_dualC hw C hC hN
  · exact commutesAt_high (Nat.le_of_not_lt hw)

/-- The dual of a well-formed source command, fresh from `D` on, maps data observables to data
observables. -/
theorem dObs_dualC {C : BaseCom dim} (hC : ComOK C) (hf : ∀ w, D ≤ w → ComFresh w C)
    {O : Square dim} (hO : DObs D O) : DObs D (dualC C O) :=
  ⟨obs_dualC hC hO.1, fun w hw ↦ commutesAt_dualC' C (hf w hw) (hO.2 w hw)⟩

/-! ## Clean wires under a record projection -/

theorem suppAt_proj {w r : Nat} (hwr : w ≠ r) (b : Bool) {ρ : DensityMat dim}
    (h : SuppAt dim w false ρ) :
    SuppAt dim w false (BaseUCom.proj r dim b * ρ * BaseUCom.proj r dim b) := by
  have := suppAt_conj (b := false) (BaseUCom.proj r dim b)
    (commutesAt_proj b (Ne.symm hwr) proj0) h
  rwa [BaseUCom.proj_conjTranspose] at this

theorem cleanOn_proj {W : List Nat} {r : Nat} (hr : r ∉ W) (b : Bool) {ρ : DensityMat dim}
    (h : CleanOn dim W ρ) :
    CleanOn dim W (BaseUCom.proj r dim b * ρ * BaseUCom.proj r dim b) :=
  fun w hw ↦ suppAt_proj (fun e ↦ hr (by rw [← e]; exact hw)) b (h w hw)

theorem cleanOn_add {W : List Nat} {ρ σ : DensityMat dim} (h1 : CleanOn dim W ρ)
    (h2 : CleanOn dim W σ) : CleanOn dim W (ρ + σ) := fun w hw ↦ by
  show BaseUCom.proj w dim false * (ρ + σ) * BaseUCom.proj w dim false = ρ + σ
  rw [Matrix.mul_add, Matrix.add_mul, h1 w hw, h2 w hw]

theorem not_mem_pool {r a b : Nat} (hra : r < a) (hrM : r < M) : r ∉ pool M a b := by
  rw [mem_pool]; omega

/-! ## The capsule -/

/-- A map with a dual on data observables, for inputs clean on `W`. -/
def DualOn (dim D : Nat) (W : List Nat) (I : DensityMat dim → DensityMat dim) : Prop :=
  ∀ O : Square dim, DObs D O → ∃ O', DObs D O' ∧
    ∀ X, CleanOn dim W X → (O * I X).trace = (O' * X).trace

/-- ★ **An observable capsule** against an ideal map `I` on the data. -/
structure OCapsule (dim D M lo hi : Nat) (Cp : BaseCom dim) (I : DensityMat dim → DensityMat dim)
    (ε : ℝ) : Prop where
  ordered : lo ≤ hi
  record_after : D ≤ lo
  record_before : hi ≤ M
  syndrome_lt : M < dim
  lowering : ∀ ρ, CleanOn dim (pool M lo hi) ρ → ρ.PosSemidef → ∀ O : Square dim, DObs D O →
    ‖(O * (c_eval Cp ρ - I ρ)).trace‖ ≤ ε * ρ.trace.re
  ideal_clean : ∀ a b, D ≤ a → b ≤ M → ∀ ρ,
    CleanOn dim (pool M a b) ρ → CleanOn dim (pool M a b) (I ρ)
  command_preserves : ∀ a b, hi ≤ a → b ≤ M → ∀ ρ,
    CleanOn dim (pool M lo hi) ρ → CleanOn dim (pool M a b) ρ →
      CleanOn dim (pool M a b) (c_eval Cp ρ)
  target_psd : ∀ ρ, CleanOn dim (pool M lo hi) ρ → ρ.PosSemidef → (c_eval Cp ρ).PosSemidef
  target_trace : ∀ ρ, CleanOn dim (pool M lo hi) ρ → ρ.PosSemidef →
    (c_eval Cp ρ).trace.re ≤ ρ.trace.re
  ideal : DualOn dim D (pool M lo hi) I
  error_nonneg : 0 ≤ ε

/-- ★★ **Sequence: the errors add.** -/
theorem OCapsule.seq {a b c : Nat} {P1 P2 : BaseCom dim} {I1 I2 : DensityMat dim → DensityMat dim}
    {e1 e2 : ℝ} (h1 : OCapsule dim D M a b P1 I1 e1) (h2 : OCapsule dim D M b c P2 I2 e2) :
    OCapsule dim D M a c (Com.useq P1 P2) (I2 ∘ I1) (e1 + e2) := by
  have sub1 : ∀ ρ : DensityMat dim, CleanOn dim (pool M a c) ρ → CleanOn dim (pool M a b) ρ :=
    fun _ h ↦ cleanOn_mono (pool_sub M a c a b le_rfl h2.ordered) h
  have sub2 : ∀ ρ : DensityMat dim, CleanOn dim (pool M a c) ρ → CleanOn dim (pool M b c) ρ :=
    fun _ h ↦ cleanOn_mono (pool_sub M a c b c h1.ordered le_rfl) h
  have mid : ∀ ρ, CleanOn dim (pool M a c) ρ → CleanOn dim (pool M b c) (c_eval P1 ρ) :=
    fun ρ h ↦ h1.command_preserves b c le_rfl h2.record_before ρ (sub1 ρ h) (sub2 ρ h)
  have imid : ∀ ρ, CleanOn dim (pool M a c) ρ → CleanOn dim (pool M b c) (I1 ρ) :=
    fun ρ h ↦ h1.ideal_clean b c (h1.record_after.trans h1.ordered) h2.record_before ρ (sub2 ρ h)
  refine {
    ordered := h1.ordered.trans h2.ordered
    record_after := h1.record_after
    record_before := h2.record_before
    syndrome_lt := h1.syndrome_lt
    lowering := ?_
    ideal_clean := fun x y hx hy ρ hρ ↦ h2.ideal_clean x y hx hy _ (h1.ideal_clean x y hx hy ρ hρ)
    command_preserves := fun x y hx hy ρ hρ hV ↦ by
      simp only [c_eval_useq]
      exact h2.command_preserves x y hx hy _ (mid ρ hρ)
        (h1.command_preserves x y (h2.ordered.trans hx) hy ρ (sub1 ρ hρ) hV)
    target_psd := fun ρ hρ hp ↦ by
      simp only [c_eval_useq]
      exact h2.target_psd _ (mid ρ hρ) (h1.target_psd ρ (sub1 ρ hρ) hp)
    target_trace := fun ρ hρ hp ↦ by
      simp only [c_eval_useq]
      exact (h2.target_trace _ (mid ρ hρ) (h1.target_psd ρ (sub1 ρ hρ) hp)).trans
        (h1.target_trace ρ (sub1 ρ hρ) hp)
    ideal := ?_
    error_nonneg := add_nonneg h1.error_nonneg h2.error_nonneg }
  · intro ρ hρ hp O hO
    obtain ⟨O', hO', e'⟩ := h2.ideal O hO
    set σ := c_eval P1 ρ
    set τ := I1 ρ
    have hσ := mid ρ hρ
    have hτ := imid ρ hρ
    have split : (O * (c_eval (Com.useq P1 P2) ρ - (I2 ∘ I1) ρ)).trace =
        (O * (c_eval P2 σ - I2 σ)).trace + (O' * (σ - τ)).trace := by
      simp only [c_eval_useq, Function.comp_apply]
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
        e' σ hσ, e' τ hτ]
      ring
    rw [split]
    have b2 := h2.lowering σ hσ (h1.target_psd ρ (sub1 ρ hρ) hp) O hO
    have b1 := h1.lowering ρ (sub1 ρ hρ) hp O' hO'
    have tr := h1.target_trace ρ (sub1 ρ hρ) hp
    calc _ ≤ ‖(O * (c_eval P2 σ - I2 σ)).trace‖ + ‖(O' * (σ - τ)).trace‖ := norm_add_le _ _
      _ ≤ e2 * σ.trace.re + e1 * ρ.trace.re := add_le_add b2 b1
      _ ≤ e2 * ρ.trace.re + e1 * ρ.trace.re :=
          add_le_add (mul_le_mul_of_nonneg_left tr h2.error_nonneg) le_rfl
      _ = (e1 + e2) * ρ.trace.re := by ring
  · intro O hO
    obtain ⟨O2, h2O, e2'⟩ := h2.ideal O hO
    obtain ⟨O1, h1O, e1'⟩ := h1.ideal O2 h2O
    exact ⟨O1, h1O, fun X hX ↦ by
      simp only [Function.comp_apply]
      rw [e2' _ (imid X hX), e1' X (sub1 X hX)]⟩

/-- `skip`. -/
theorem OCapsule.skip (r : Nat) (hr : D ≤ r) (hb : r ≤ M) (hM : M < dim) :
    OCapsule dim D M r r Com.cskip (c_eval Com.cskip) 0 := by
  have hx := FormalRV.QParamSpecPPM.RegionComposition.exact_operation dim D M r hr hb hM Com.cskip
    (fun _ _ ↦ trivial)
  exact {
    ordered := le_rfl, record_after := hr, record_before := hb, syndrome_lt := hM
    lowering := fun ρ _ _ O _ ↦ by simp [c_eval]
    ideal_clean := fun _ _ _ _ ρ hρ ↦ hρ
    command_preserves := fun a b ha hb' ρ hρ hV ↦ hx.command_preserves a b ha hb' ρ hρ hV
    target_psd := fun ρ _ hp ↦ hp, target_trace := fun ρ _ _ ↦ le_rfl
    ideal := fun O hO ↦ ⟨O, hO, fun X _ ↦ rfl⟩
    error_nonneg := le_rfl }

/-- A map invisible to data observables: it acts on resources only, and keeps trace there. -/
def Invis (D : Nat) (J : DensityMat dim → DensityMat dim) : Prop :=
  ∀ O : Square dim, (∀ w, D ≤ w → CommutesAt O w) → ∀ X, (O * J X).trace = (O * X).trace

/-- ★ **An exact capsule is an observable capsule with error zero**, when its junk is invisible to
data observables and its source is a well-formed command. -/
theorem OCapsule.of_exact {lo hi : Nat} {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim}
    (h : FormalRV.QParamSpecPPM.RegionComposition.Capsule dim D M lo hi Cp Cs J)
    (hJ : Invis D J) (hCs : ComOK Cs) : OCapsule dim D M lo hi Cp (c_eval Cs) 0 := by
  refine {
    ordered := h.ordered, record_after := h.record_after, record_before := h.record_before
    syndrome_lt := h.syndrome_lt
    lowering := fun ρ hρ _ O hO ↦ by
      rw [h.lowering ρ hρ, Matrix.mul_sub, trace_sub, hJ O hO.2, sub_self]; simp
    ideal_clean := fun a b ha hb ρ hρ ↦ cleanOn_c_eval_of_fresh
      (pool_bounds dim M a b hb h.syndrome_lt) Cs
      (fun w hw ↦ h.source_fresh w (by
        have := h.record_after; have := h.ordered; have := h.record_before
        rw [mem_pool] at hw; omega)) hρ
    command_preserves := fun a b ha hb ρ hρ hV ↦ h.command_preserves a b ha hb ρ hρ hV
    target_psd := fun ρ _ hp ↦ c_eval_psd_preserving Cp ρ hp
    target_trace := fun ρ hρ _ ↦ le_of_eq ?_
    ideal := fun O hO ↦ ⟨dualC Cs O, dObs_dualC hCs h.source_fresh hO,
      fun X _ ↦ trace_dualC Cs O X⟩
    error_nonneg := le_rfl }
  rw [h.lowering ρ hρ]
  have := hJ 1 (fun w _ ↦ commutesAt_one w) (c_eval Cs ρ)
  rw [Matrix.one_mul, Matrix.one_mul] at this
  rw [this, c_eval_trace_preserving hCs ρ]

/-- The ideal map may be replaced by an equal one. -/
theorem OCapsule.ideal_congr {lo hi : Nat} {Cp : BaseCom dim}
    {I I' : DensityMat dim → DensityMat dim} {ε : ℝ}
    (h : OCapsule dim D M lo hi Cp I ε) (e : ∀ ρ, I' ρ = I ρ) :
    OCapsule dim D M lo hi Cp I' ε := by
  have : I' = I := funext e
  exact this ▸ h

/-- A target with the same channel may replace the capsule's target. -/
theorem OCapsule.target_congr {lo hi : Nat} {Cp Cp' : BaseCom dim}
    {I : DensityMat dim → DensityMat dim} {ε : ℝ}
    (h : OCapsule dim D M lo hi Cp I ε) (e : ∀ ρ, c_eval Cp' ρ = c_eval Cp ρ) :
    OCapsule dim D M lo hi Cp' I ε :=
  { h with
    lowering := fun ρ hρ hp O hO ↦ by rw [e]; exact h.lowering ρ hρ hp O hO
    command_preserves := fun a b ha hb ρ hρ hV ↦ by
      rw [e]; exact h.command_preserves a b ha hb ρ hρ hV
    target_psd := fun ρ hρ hp ↦ by rw [e]; exact h.target_psd ρ hρ hp
    target_trace := fun ρ hρ hp ↦ by rw [e]; exact h.target_trace ρ hρ hp }

/-- A source related to the capsule's source (same channel) may replace it. -/
theorem OCapsule.source_congr {lo hi : Nat} {Cp Cs Cs' : BaseCom dim} {ε : ℝ}
    (h : OCapsule dim D M lo hi Cp (c_eval Cs) ε) (hr : Related Cs Cs') :
    OCapsule dim D M lo hi Cp (c_eval Cs') ε :=
  h.ideal_congr (fun ρ ↦ by rw [← hr.1])

/-! ## A retained-record branch -/

/-- ★★ **The branch rule.**  A body's capsule, run only when the retained record `r` (a data wire)
reads one, is a capsule for the branch with the same error.  The unselected branch is the same
on both sides, so only the body's error remains, on the selected part of the state. -/
theorem OCapsule.cond {lo hi r : Nat} {Bp Bs : BaseCom dim} {ε : ℝ}
    (h : OCapsule dim D M lo hi Bp (c_eval Bs) ε) (hr : r < D) :
    OCapsule dim D M lo hi (Com.meas r Bp Com.cskip) (c_eval (Com.meas r Bs Com.cskip)) ε := by
  have hrd : r < dim := by
    have := h.record_after; have := h.ordered; have := h.record_before; have := h.syndrome_lt
    omega
  set P := BaseUCom.proj r dim true
  set Q := BaseUCom.proj r dim false
  have hPh : Pᴴ = P := BaseUCom.proj_conjTranspose r dim true
  have hQh : Qᴴ = Q := BaseUCom.proj_conjTranspose r dim false
  have hev : ∀ (C : BaseCom dim) (ρ : DensityMat dim),
      c_eval (Com.meas r C Com.cskip) ρ = c_eval C (P * ρ * P) + Q * ρ * Q := fun C ρ ↦ by
    show c_eval C (P * ρ * Pᴴ) + (Q * ρ * Qᴴ) = _
    rw [hPh, hQh]
  have hnot : ∀ a b, D ≤ a → r ∉ pool M a b := fun a b ha ↦ not_mem_pool (by omega) (by
    have := h.record_after; have := h.ordered; have := h.record_before; omega)
  have hsplit : ∀ ρ : DensityMat dim, (P * ρ * P).trace + (Q * ρ * Q).trace = ρ.trace := by
    intro ρ
    rw [trace_mul_comm (P * ρ), ← Matrix.mul_assoc, BaseUCom.proj_mul_proj,
      trace_mul_comm (Q * ρ), ← Matrix.mul_assoc, BaseUCom.proj_mul_proj, ← trace_add,
      ← Matrix.add_mul, BaseUCom.proj_true_add_proj_false r dim hrd, Matrix.one_mul]
  have psdP : ∀ ρ : DensityMat dim, ρ.PosSemidef → (P * ρ * P).PosSemidef := fun ρ hρ ↦ by
    simpa [hPh] using hρ.conjTranspose_mul_mul_same P
  have psdQ : ∀ ρ : DensityMat dim, ρ.PosSemidef → (Q * ρ * Q).PosSemidef := fun ρ hρ ↦ by
    simpa [hQh] using hρ.conjTranspose_mul_mul_same Q
  refine {
    ordered := h.ordered, record_after := h.record_after, record_before := h.record_before
    syndrome_lt := h.syndrome_lt
    lowering := fun ρ hρ hp O hO ↦ ?_
    ideal_clean := fun a b ha hb ρ hρ ↦ by
      rw [hev]
      exact cleanOn_add (h.ideal_clean a b ha hb _ (cleanOn_proj (hnot a b ha) true hρ))
        (cleanOn_proj (hnot a b ha) false hρ)
    command_preserves := fun a b ha hb ρ hρ hV ↦ by
      rw [hev]
      have hDa : D ≤ a := h.record_after.trans (h.ordered.trans ha)
      exact cleanOn_add (h.command_preserves a b ha hb _
        (cleanOn_proj (hnot _ _ h.record_after) true hρ) (cleanOn_proj (hnot a b hDa) true hV))
        (cleanOn_proj (hnot a b hDa) false hV)
    target_psd := fun ρ _ hp ↦ c_eval_psd_preserving _ ρ hp
    target_trace := fun ρ hρ hp ↦ by
      rw [hev, trace_add, Complex.add_re]
      have t1 := h.target_trace _ (cleanOn_proj (hnot _ _ h.record_after) true hρ) (psdP ρ hp)
      have e := congrArg Complex.re (hsplit ρ)
      rw [Complex.add_re] at e
      linarith
    ideal := fun O hO ↦ ?_
    error_nonneg := h.error_nonneg }
  · rw [hev, hev, add_sub_add_right_eq_sub]
    have hσ := cleanOn_proj (hnot _ _ h.record_after) true hρ
    have b := h.lowering _ hσ (psdP ρ hp) O hO
    have e := congrArg Complex.re (hsplit ρ)
    rw [Complex.add_re] at e
    have q0 := re_trace_nonneg (psdQ ρ hp)
    calc _ ≤ ε * (P * ρ * P).trace.re := b
      _ ≤ ε * ρ.trace.re := mul_le_mul_of_nonneg_left (by linarith) h.error_nonneg
  · obtain ⟨O1, h1, e1⟩ := h.ideal O hO
    refine ⟨Pᴴ * O1 * P + Qᴴ * O * Q, ⟨obs_pinch h1.1 hO.1 P Q (by
        rw [hPh, hQh, BaseUCom.proj_mul_proj, BaseUCom.proj_mul_proj,
          BaseUCom.proj_true_add_proj_false r dim hrd]), fun w hw ↦ ?_⟩, fun X hX ↦ ?_⟩
    · have hrw : r ≠ w := by omega
      rw [hPh, hQh]
      exact commutesAt_add
        (commutesAt_mul (commutesAt_mul (commutesAt_proj true hrw) (h1.2 w hw))
          (commutesAt_proj true hrw))
        (commutesAt_mul (commutesAt_mul (commutesAt_proj false hrw) (hO.2 w hw))
          (commutesAt_proj false hrw))
    · have t1 : (O1 * (P * X * P)).trace = (P * O1 * P * X).trace := by
        have := trace_mul_conj O1 P X; rwa [hPh] at this
      have t2 : (O * (Q * X * Q)).trace = (Q * O * Q * X).trace := by
        have := trace_mul_conj O Q X; rwa [hQh] at this
      rw [hev, Matrix.mul_add, trace_add, e1 _ (cleanOn_proj (hnot _ _ h.record_after) true hX),
        hPh, hQh, Matrix.add_mul, trace_add, t1, t2]

#verify_clean OCapsule.seq
#verify_clean OCapsule.skip
#verify_clean OCapsule.of_exact
#verify_clean OCapsule.cond
#verify_clean OCapsule.source_congr

end FormalRV.Descent.Passes
