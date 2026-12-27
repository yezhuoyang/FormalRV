import FormalRV.QParamSpecPPM.Regions.ApproximateRegionComposition
import FormalRV.QParamSpecPPM.Regions.ConditionalApproximation

/-!
# Fresh-resource regions with retained classical guards

This module composes fresh-resource regions with retained classical guards. It defines `ClassicalOn`,
`ReadsOnly`, `GuardCommutes` and the guarded `Capsule`; coherent capsules embed unchanged (`of_plain`). A
guard may be read repeatedly, and `Capsule.seq` rejects writes to a guard on which the prefix resource map
depends; `Capsule.cif` handles conditionals. Frames preserve the complete retained marginal, with
correlations, on states classical at the listed guards. No all-input frame claim is made for those
guards.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedRegionComposition

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamSpecPPM.ClassicalRead FormalRV.QParamSpecPPM.RetainedConditionalFrame
open FormalRV.QParamSpecPPM.ConditionalCapsule FormalRV.QParamSpecPPM.ConditionalFrameClosure
open FormalRV.QParamSpecPPM.RegionComposition (pool pool_sub pool_bounds mem_pool)
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.TResourceComposition
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.JunkForget
open FormalRV.QParamSpec.QParamSpec.Meaning
open scoped Matrix.Norms.L2Operator

def ClassicalOn (dim : Nat) (guards : List Nat) (ρ : DensityMat dim) : Prop :=
  ∀ r ∈ guards, ClassicalAt dim r ρ

def ReadsOnly {dim : Nat} (guards : List Nat) (C : BaseCom dim) : Prop :=
  ∀ r ∈ guards, ReadOnly r C

def GuardCommutes {dim : Nat} (guards : List Nat) (U : Square dim) : Prop :=
  ∀ r ∈ guards, ∀ b, U * BaseUCom.proj r dim b = BaseUCom.proj r dim b * U

structure Capsule (dim D M lo hi : Nat) (guards : List Nat) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) (ε K L B : ℝ) : Prop where
  ordered : lo ≤ hi
  record_after : D ≤ lo
  record_before : hi ≤ M
  syndrome_lt : M < dim
  guards_lt : ∀ r ∈ guards, r < D
  lowering : ApproxLowersUpToJunkOn (pool M lo hi) Cp Cs J ε
  source_fresh : ∀ w, D ≤ w → ComFresh w Cs
  commutes : ∀ C : BaseCom dim, (∀ w, D ≤ w → ComFresh w C) →
    ReadsOnly guards C → JunkCommutesWith J C
  preserves_future : ∀ a b, hi ≤ a → b ≤ M → ∀ ρ,
    CleanOn dim (pool M a b) ρ → CleanOn dim (pool M a b) (J ρ)
  command_preserves : ∀ a b, hi ≤ a → b ≤ M → ∀ ρ,
    CleanOn dim (pool M lo hi) ρ → CleanOn dim (pool M a b) ρ →
      CleanOn dim (pool M a b) (c_eval Cp ρ)
  classical_preserves : ∀ r, r < D → ∀ ρ, ClassicalAt dim r ρ → ClassicalAt dim r (J ρ)
  frame : ∀ data : List Nat, (∀ w ∈ data, w < D) → ∀ ρ,
    CleanOn dim (pool M lo hi) ρ → ClassicalOn dim guards ρ →
    forgetRest dim (restWires dim data) (J ρ) = forgetRest dim (restWires dim data) ρ
  resource_local : ∀ U : Square dim, (∀ w, D ≤ w → CommutesAt U w) →
    GuardCommutes guards U → ResourceLocal U J
  error_nonneg : 0 ≤ ε
  target_amp_nonneg : 0 ≤ K
  ideal_amp_nonneg : 0 ≤ L
  junk_amp_nonneg : 0 ≤ B
  target_bound : ∀ ρ, CleanOn dim (pool M lo hi) ρ → ‖c_eval Cp ρ‖ ≤ K * ‖ρ‖
  ideal_lipschitz : ∀ σ τ,
    ‖J (c_eval Cs σ) - J (c_eval Cs τ)‖ ≤ L * ‖σ - τ‖
  junk_lipschitz : ∀ σ τ, ‖J σ - J τ‖ ≤ B * ‖σ - τ‖

variable {dim D M a b c : Nat} {G G1 G2 : List Nat}
variable {P1 P2 S1 S2 : BaseCom dim} {J1 J2 : DensityMat dim → DensityMat dim}
variable {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ}

/-- Reuse every existing coherent interval capsule; there are no new quantum premises. -/
theorem of_plain
    (h : ApproximateRegionComposition.Capsule dim D M a b P1 S1 J1 e1 K1 L1 B1) :
    Capsule dim D M a b [] P1 S1 J1 e1 K1 L1 B1 := by
  refine {
    ordered := h.ordered, record_after := h.record_after, record_before := h.record_before,
    syndrome_lt := h.syndrome_lt, guards_lt := by simp,
    lowering := h.lowering, source_fresh := h.source_fresh,
    commutes := fun C hf _ ↦ h.commutes C hf,
    preserves_future := h.preserves_future, command_preserves := h.command_preserves,
    classical_preserves := ?_, frame := fun data hd ρ hρ _ ↦ h.frame data hd ρ hρ,
    resource_local := fun U hU _ ↦ h.resource_local U hU,
    error_nonneg := h.error_nonneg, target_amp_nonneg := h.target_amp_nonneg,
    ideal_amp_nonneg := h.ideal_amp_nonneg, junk_amp_nonneg := h.junk_amp_nonneg,
    target_bound := h.target_bound, ideal_lipschitz := h.ideal_lipschitz,
    junk_lipschitz := h.junk_lipschitz }
  intro r hr ρ hc
  have he := h.commutes (Com.meas r Com.cskip Com.cskip)
    (fun w hw ↦ ⟨by omega, trivial, trivial⟩) ρ
  exact he.trans (congrArg J1 hc)

theorem Capsule.dimension (h : Capsule dim D M a b G P1 S1 J1 e1 K1 L1 B1) : D < dim :=
  lt_of_le_of_lt (h.record_after.trans (h.ordered.trans h.record_before)) h.syndrome_lt

theorem Capsule.pool_excludes (h : Capsule dim D M a b G P1 S1 J1 e1 K1 L1 B1)
    {r x y : Nat} (hr : r < D) (hx : D ≤ x) : r ∉ pool M x y := by
  have hD := h.record_after.trans (h.ordered.trans h.record_before)
  simp only [mem_pool]
  omega

/-- A source command preserves the private pool independently of its approximation. -/
theorem Capsule.source_preserves (h : Capsule dim D M a b G P1 S1 J1 e1 K1 L1 B1)
    (x y : Nat) (hx : D ≤ x) (hy : y ≤ M) (ρ : DensityMat dim)
    (hρ : CleanOn dim (pool M x y) ρ) : CleanOn dim (pool M x y) (c_eval S1 ρ) := by
  apply cleanOn_c_eval_of_fresh (pool_bounds dim M x y hy h.syndrome_lt) S1 ?_ hρ
  intro w hw
  rw [mem_pool] at hw
  have hD := h.record_after.trans (h.ordered.trans h.record_before)
  exact h.source_fresh w (by omega)

/-- The sole new sequence obligation is syntactic: the suffix may read earlier controls but
cannot write them. Error, clean intervals, frame, and all amplification bounds are derived. -/
theorem Capsule.seq
    (h1 : Capsule dim D M a b G1 P1 S1 J1 e1 K1 L1 B1)
    (h2 : Capsule dim D M b c G2 P2 S2 J2 e2 K2 L2 B2)
    (hr : ReadsOnly G1 S2) :
    Capsule dim D M a c (G1 ++ G2) (Com.useq P1 P2) (Com.useq S1 S2) (J2 ∘ J1)
      (L2 * e1 + e2 * K1) (K2 * K1) (L2 * L1) (B2 * B1) := by
  have narrow1 : ∀ ρ, CleanOn dim (pool M a c) ρ → CleanOn dim (pool M a b) ρ :=
    fun _ hρ ↦ cleanOn_mono (pool_sub M a c a b (le_refl a) h2.ordered) hρ
  have narrow2 : ∀ ρ, CleanOn dim (pool M a c) ρ → CleanOn dim (pool M b c) ρ :=
    fun _ hρ ↦ cleanOn_mono (pool_sub M a c b c h1.ordered (le_refl c)) hρ
  have deliver : ∀ ρ, CleanOn dim (pool M a c) ρ →
      CleanOn dim (pool M b c) (c_eval P1 ρ) :=
    fun ρ hρ ↦ h1.command_preserves b c (le_refl b) h2.record_before ρ
      (narrow1 ρ hρ) (narrow2 ρ hρ)
  have comm := h1.commutes S2 h2.source_fresh hr
  refine {
    ordered := h1.ordered.trans h2.ordered, record_after := h1.record_after,
    record_before := h2.record_before, syndrome_lt := h1.syndrome_lt,
    guards_lt := fun r hr ↦ (List.mem_append.mp hr).elim (h1.guards_lt r) (h2.guards_lt r),
    lowering := approxLowersUpToJunkOn_useq h1.lowering h2.lowering comm narrow1 deliver
      h2.error_nonneg h2.ideal_amp_nonneg (fun ρ hρ ↦ h1.target_bound ρ (narrow1 ρ hρ))
      h2.ideal_lipschitz,
    source_fresh := fun w hw ↦ ⟨h1.source_fresh w hw, h2.source_fresh w hw⟩,
    commutes := fun C hf hg ↦ junkCommutesWith_comp
      (h1.commutes C hf (fun r hr ↦ hg r (List.mem_append_left G2 hr)))
      (h2.commutes C hf (fun r hr ↦ hg r (List.mem_append_right G1 hr))),
    preserves_future := fun x y hx hy ρ hρ ↦ h2.preserves_future x y hx hy _
      (h1.preserves_future x y (h2.ordered.trans hx) hy ρ hρ),
    command_preserves := fun x y hx hy ρ hρ hV ↦
      h2.command_preserves x y hx hy _ (deliver ρ hρ)
        (h1.command_preserves x y (h2.ordered.trans hx) hy ρ (narrow1 ρ hρ) hV),
    classical_preserves := fun r hr ρ hc ↦
      h2.classical_preserves r hr _ (h1.classical_preserves r hr ρ hc),
    frame := ?_,
    resource_local := fun U hu hg ↦ resourceLocal_comp U J1 J2
      (h1.resource_local U hu (fun r hr ↦ hg r (List.mem_append_left G2 hr)))
      (h2.resource_local U hu (fun r hr ↦ hg r (List.mem_append_right G1 hr))),
    error_nonneg := add_nonneg (mul_nonneg h2.ideal_amp_nonneg h1.error_nonneg)
      (mul_nonneg h2.error_nonneg h1.target_amp_nonneg),
    target_amp_nonneg := mul_nonneg h2.target_amp_nonneg h1.target_amp_nonneg,
    ideal_amp_nonneg := mul_nonneg h2.ideal_amp_nonneg h1.ideal_amp_nonneg,
    junk_amp_nonneg := mul_nonneg h2.junk_amp_nonneg h1.junk_amp_nonneg,
    target_bound := ?_, ideal_lipschitz := ?_, junk_lipschitz := ?_ }
  · intro data hd ρ hρ hc
    change forgetRest dim (restWires dim data) (J2 (J1 ρ)) = _
    rw [h2.frame data hd _
      (h1.preserves_future b c (le_refl b) h2.record_before ρ (narrow2 ρ hρ))
      (fun r hr ↦ h1.classical_preserves r (h2.guards_lt r hr) ρ
        (hc r (List.mem_append_right G1 hr)))]
    exact h1.frame data hd ρ (narrow1 ρ hρ)
      (fun r hr ↦ hc r (List.mem_append_left G2 hr))
  · intro ρ hρ
    exact (h2.target_bound _ (deliver ρ hρ)).trans (by simpa only [mul_assoc] using!
      (mul_le_mul_of_nonneg_left (h1.target_bound ρ (narrow1 ρ hρ)) h2.target_amp_nonneg))
  · intro σ τ
    have he (ρ : DensityMat dim) :
        (J2 ∘ J1) (c_eval (Com.useq S1 S2) ρ) = J2 (c_eval S2 (J1 (c_eval S1 ρ))) := by
      simp only [Function.comp_apply, c_eval_useq]
      rw [comm]
    rw [he σ, he τ]
    exact (h2.ideal_lipschitz _ _).trans (by simpa only [mul_assoc] using!
      (mul_le_mul_of_nonneg_left (h1.ideal_lipschitz σ τ) h2.ideal_amp_nonneg))
  · intro σ τ
    exact (h2.junk_lipschitz _ _).trans (by simpa only [Function.comp_apply, mul_assoc] using!
      (mul_le_mul_of_nonneg_left (h1.junk_lipschitz σ τ) h2.junk_amp_nonneg))

/-- A runtime conditional retains its control and wraps the actual branch-dependent junk.
The source child is checked read-only at that control; no parent lowering is assumed. -/
theorem Capsule.cif (h : Capsule dim D M a b G P1 S1 J1 e1 K1 L1 B1)
    (r : Nat) (hr : r < D) (hread : ReadOnly r S1) :
    Capsule dim D M a b (r :: G) (Com.meas r P1 Com.cskip) (Com.meas r S1 Com.cskip)
      (conditionalJ r J1) e1
      (ExactChannelBounds.factor (Com.meas r P1 Com.cskip))
      ((B1 + 1) * ExactChannelBounds.factor (Com.meas r S1 Com.cskip)) (B1 + 1) := by
  have hrd := hr.trans h.dimension
  have hp := h.pool_excludes (y := b) hr h.record_after
  have hB : 0 ≤ B1 + 1 := add_nonneg h.junk_amp_nonneg zero_le_one
  have lip := ConditionalApproximation.conditional_lipschitz (r := r)
    h.junk_amp_nonneg h.junk_lipschitz
  refine {
    ordered := h.ordered, record_after := h.record_after, record_before := h.record_before,
    syndrome_lt := h.syndrome_lt,
    guards_lt := fun q hq ↦ (List.mem_cons.mp hq).elim (fun he ↦ he ▸ hr) (h.guards_lt q),
    lowering := ConditionalApproximation.approximate_on h.lowering h.error_nonneg
      (fun _ hρ ↦ projected_clean hp true hρ) (hread.local hrd true),
    source_fresh := fun w hw ↦ ⟨by omega, h.source_fresh w hw, trivial⟩,
    commutes := fun C hf hg ↦ conditional_commutes hrd
      (h.commutes C hf (fun q hq ↦ hg q (List.mem_cons_of_mem r hq))) (hg r (by simp)),
    preserves_future := ?_, command_preserves := ?_,
    classical_preserves := fun q hq _ hc ↦ conditional_preserves_classical
      (hq.trans h.dimension) (h.classical_preserves q hq) hc,
    frame := ?_,
    resource_local := fun U hu hg ↦ ConditionalCapsule.resourceLocal U J1
      (h.resource_local U hu (fun q hq ↦ hg q (List.mem_cons_of_mem r hq)))
      (hg r (by simp) true) (hg r (by simp) false),
    error_nonneg := h.error_nonneg,
    target_amp_nonneg := ExactChannelBounds.factor_nonneg _,
    ideal_amp_nonneg := mul_nonneg hB (ExactChannelBounds.factor_nonneg _),
    junk_amp_nonneg := hB,
    target_bound := fun ρ _ ↦ ExactChannelBounds.channel_bound _ ρ,
    ideal_lipschitz := ?_, junk_lipschitz := lip }
  · intro x y hx hy ρ hρ
    exact preserves_clean (h.preserves_future x y hx hy)
      (h.pool_excludes hr (h.record_after.trans (h.ordered.trans hx))) hρ
  · intro x y hx hy ρ hρ hV
    have hv := h.pool_excludes (y := y) hr (h.record_after.trans (h.ordered.trans hx))
    have ht := h.command_preserves x y hx hy _ (projected_clean hp true hρ)
      (projected_clean hv true hV)
    have hf := projected_clean hv false hV
    intro w hw
    simpa only [c_eval, BaseUCom.proj_conjTranspose] using! suppAt_add (ht w hw) (hf w hw)
  · intro data hd ρ hρ hc
    change forgetRest dim (restWires dim data)
      (J1 (BaseUCom.proj r dim true * ρ * BaseUCom.proj r dim true) +
        BaseUCom.proj r dim false * ρ * BaseUCom.proj r dim false) = _
    rw [forgetRest_add, h.frame data hd _ (projected_clean hp true hρ)
      (fun q hq ↦ projected_classical ((h.guards_lt q hq).trans h.dimension) true
        (hc q (List.mem_cons_of_mem r hq))), ← forgetRest_add]
    exact congrArg (forgetRest dim (restWires dim data))
      (by simpa only [ClassicalAt, dephaseOn, BaseUCom.proj_conjTranspose] using! hc r (by simp))
  · intro σ τ
    exact (lip _ _).trans (by simpa only [mul_assoc] using!
      (mul_le_mul_of_nonneg_left (ExactChannelBounds.channel_lipschitz _ σ τ) hB))

#verify_clean of_plain
#verify_clean Capsule.dimension
#verify_clean Capsule.pool_excludes
#verify_clean Capsule.source_preserves
#verify_clean Capsule.seq
#verify_clean Capsule.cif

end FormalRV.QParamSpecPPM.GuardedRegionComposition
