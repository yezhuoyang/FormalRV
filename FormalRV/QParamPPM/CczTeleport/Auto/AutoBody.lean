import FormalRV.QParamPPM.CczTeleport.Auto.AutoKraus
import FormalRV.QParamPPM.CczTeleport.Fresh

/-!
# The `|AutoCCZ>` template after its reset

`autoBody` is the template's commands after the reset of its sites, in the order of OCaml
`Ppmc.auto_ccx`: the preparation, the three surgeries and three readouts, the readout frames, the
routing pairs `(b, c)`, `(a, c)`, `(a, b)` (each a `when m:` `Z` block and a `when !m:` `X` block)
and the three doubly guarded frames.  `auto_body`: on a state clean on its sites and records, it is
the sum over the branches of `autoK` with the branch's records written.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamPPM.PauliMeasurementChannel FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliProductResources
open FormalRV.Compile.Passes.Fusion
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)

variable {dim : Nat}


/-- The outcomes of the whole template: the six of `Idx`, then each pair's two readings. -/
abbrev AIdx := ((((((Idx × Bool) × Bool) × Bool) × Bool) × Bool) × Bool)

abbrev AIdx.base (i : AIdx) : Idx := i.1.1.1.1.1.1
abbrev AIdx.s1 (i : AIdx) : Bool := i.1.1.1.1.1.2
abbrev AIdx.s2 (i : AIdx) : Bool := i.1.1.1.1.2
abbrev AIdx.t1 (i : AIdx) : Bool := i.1.1.1.2
abbrev AIdx.t2 (i : AIdx) : Bool := i.1.1.2
abbrev AIdx.w1 (i : AIdx) : Bool := i.1.2
abbrev AIdx.w2 (i : AIdx) : Bool := i.2

/-- Every record of a branch written. -/
noncomputable def allRecs (m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat)
    (i : AIdx) (τ : DensityMat dim) : DensityMat dim :=
  pairT zc₁ zc₂ xc₁ xc₂ i.base.mc i.w1 i.w2 (pairT zb₁ zb₂ xb₁ xb₂ i.base.mb i.t1 i.t2
    (pairT za₁ za₂ xa₁ xa₂ i.base.ma i.s1 i.s2 (recs m₁ m₂ m₃ s₁ s₂ s₃ i.base τ)))

/-- A branch's operator. -/
noncomputable def autoKI (a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim) (i : AIdx) : Square dim :=
  autoK a b c x y z p1 q1 p2 q2 p3 q3 i.base.ma i.base.mb i.base.mc i.base.sx i.base.sy i.base.sz
    i.s1 i.s2 i.t1 i.t2 i.w1 i.w2

theorem within_ifD {S : List Nat} {D : Square dim} (h : Within S D) (s : Bool) :
    Within S (ifD s D) := by
  unfold ifD; split
  · exact h
  · exact Within.one

theorem within_measKG {S : List Nat} {a b c x y z : Fin dim} {K0 : Square dim}
    (hin : ∀ q : Fin dim, q ∈ [a, b, c, x, y, z] → (q : Nat) ∈ S) (hK0 : Within S K0) (p : Idx) :
    Within S (measKG a b c x y z K0 p) := by
  have q2 : ∀ (u v : Fin dim), u ∈ [a, b, c, x, y, z] → v ∈ [a, b, c, x, y, z] →
      ∀ f ∈ ([⟨u, .z⟩, ⟨v, .z⟩] : PauliProduct), f.qubit ∈ S := by
    intro u v hu hv f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hin u hu
    · rw [List.mem_singleton] at hf; subst hf; exact hin v hv
  have q1 : ∀ (u : Fin dim), u ∈ [a, b, c, x, y, z] →
      ∀ f ∈ ([⟨u, .x⟩] : PauliProduct), f.qubit ∈ S := by
    intro u hu f hf
    rw [List.mem_singleton] at hf; subst hf; exact hin u hu
  unfold measKG
  exact (Within.projHalf' (within_paulis _ (q1 z (by simp))) _).mul
    ((Within.projHalf' (within_paulis _ (q1 y (by simp))) _).mul
    ((Within.projHalf' (within_paulis _ (q1 x (by simp))) _).mul
    ((Within.projHalf' (within_paulis _ (q2 c z (by simp) (by simp))) _).mul
    ((Within.projHalf' (within_paulis _ (q2 b y (by simp) (by simp))) _).mul
    ((Within.projHalf' (within_paulis _ (q2 a x (by simp) (by simp))) _).mul hK0)))))

theorem within_pairK {S : List Nat} {p q : Fin dim} {Du Dv K : Square dim}
    (hp : (p : Nat) ∈ S) (hq : (q : Nat) ∈ S) (hDu : Within S Du) (hDv : Within S Dv)
    (hK : Within S K) (c s1 s2 su sv : Bool) : Within S (pairK p q Du Dv c s1 s2 su sv K) := by
  have z1 : ∀ w : Fin dim, (w : Nat) ∈ S → ∀ k : PKind, ∀ f ∈ ([⟨w, k⟩] : PauliProduct), f.qubit ∈ S :=
    fun w hw k f hf ↦ by rw [List.mem_singleton] at hf; subst hf; exact hw
  unfold pairK; split
  · exact (within_ifD hDv _).mul ((within_ifD hDv _).mul ((within_ifD hDu _).mul
      ((within_ifD hDu _).mul ((Within.projHalf' (within_paulis _ (z1 q hq .z)) _).mul
        ((Within.projHalf' (within_paulis _ (z1 p hp .z)) _).mul hK)))))
  · exact (within_ifD hDv _).mul ((within_ifD hDu _).mul
      ((Within.projHalf' (within_paulis _ (z1 q hq .x)) _).mul
        ((Within.projHalf' (within_paulis _ (z1 p hp .x)) _).mul hK)))

theorem pairT_supp_other {z1 z2 x1 x2 w : Nat} (h1 : z1 ≠ w) (h2 : z2 ≠ w) (h3 : x1 ≠ w)
    (h4 : x2 ≠ w) (c s1 s2 b : Bool) {T : DensityMat dim} (hT : SuppAt dim w b T) :
    SuppAt dim w b (pairT z1 z2 x1 x2 c s1 s2 T) := by
  unfold pairT; split
  · exact flip_supp_other h2 _ _ (flip_supp_other h1 _ _ hT)
  · exact flip_supp_other h4 _ _ (flip_supp_other h3 _ _ hT)

/-- `frame1`-style form of `nested_step`, with no junk. -/
theorem nested1 {ι : Type*} [Fintype ι] (r₁ r₂ : Nat) (F : BaseCom dim) (D : Square dim)
    (hF : ∀ σ, c_eval F σ = conjBy D σ) (K : ι → Square dim) (hK₁ : ∀ i, CommutesAt (K i) r₁)
    (hK₂ : ∀ i, CommutesAt (K i) r₂) (T : ι → DensityMat dim) (sel₁ sel₂ : ι → Bool)
    (hT₁ : ∀ i, SuppAt dim r₁ (sel₁ i) (T i)) (hT₂ : ∀ i, SuppAt dim r₂ (sel₂ i) (T i)) :
    c_eval (Com.meas r₁ (Com.meas r₂ F Com.cskip) Com.cskip) (∑ i, conjBy (K i) (T i)) =
      ∑ i, conjBy (ifD (sel₁ i && sel₂ i) D * K i) (T i) :=
  nested_step r₁ r₂ F D hF [] (fun _ h ↦ by simp at h) (fun _ ↦ id) (fun _ ↦ LocalJ.id [])
    (by simp) (by simp) K hK₁ hK₂ T sel₁ sel₂ hT₁ hT₂

/-- The template's routing pairs and doubly guarded frames. -/
noncomputable def pairsCom (a b c p1 q1 p2 q2 p3 q3 : Fin dim) (M m₁ m₂ m₃ : Nat)
    (za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat) (Fa Fb Fc : BaseCom dim) : BaseCom dim :=
  Com.useq (pairCom M m₁ p1 q1 za₁ za₂ xa₁ xa₂ m₂ m₃ Fb Fc)
    (Com.useq (pairCom M m₂ p2 q2 zb₁ zb₂ xb₁ xb₂ m₁ m₃ Fa Fc)
      (Com.useq (pairCom M m₃ p3 q3 zc₁ zc₂ xc₁ xc₂ m₁ m₂ Fa Fb)
        (Com.useq (Com.meas m₁ (Com.meas m₂ Fc Com.cskip) Com.cskip)
          (Com.useq (Com.meas m₁ (Com.meas m₃ Fb Com.cskip) Com.cskip)
            (Com.meas m₂ (Com.meas m₃ Fa Com.cskip) Com.cskip)))))

/-- The branch operator after the pairs and the guarded frames, from `K` on the base outcomes. -/
noncomputable def pairsK (a b c p1 q1 p2 q2 p3 q3 : Fin dim) (K : Idx → Square dim) (i : AIdx) :
    Square dim :=
  ifD (i.base.mb && i.base.mc) (pad_u dim a σz) * (ifD (i.base.ma && i.base.mc) (pad_u dim b σz) *
    (ifD (i.base.ma && i.base.mb) (pad_u dim c σz) *
      (pairK p3 q3 (pad_u dim a σz) (pad_u dim b σz) i.base.mc i.w1 i.w2 i.base.ma i.base.mb
        (pairK p2 q2 (pad_u dim a σz) (pad_u dim c σz) i.base.mb i.t1 i.t2 i.base.ma i.base.mc
          (pairK p1 q1 (pad_u dim b σz) (pad_u dim c σz) i.base.ma i.s1 i.s2 i.base.mb i.base.mc
            (K i.base))))))

/-- The records after the pairs, from `T` on the base outcomes. -/
noncomputable def pairsT (za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat)
    (T : Idx → DensityMat dim) (i : AIdx) : DensityMat dim :=
  pairT zc₁ zc₂ xc₁ xc₂ i.base.mc i.w1 i.w2 (pairT zb₁ zb₂ xb₁ xb₂ i.base.mb i.t1 i.t2
    (pairT za₁ za₂ xa₁ xa₂ i.base.ma i.s1 i.s2 (T i.base)))

set_option maxHeartbeats 0 in
/-- **The routing pairs and the guarded frames on a branch sum** over the base outcomes. -/
theorem auto_pairs (a b c p1 q1 p2 q2 p3 q3 : Fin dim) (M m₁ m₂ m₃ : Nat)
    (za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat) (Fa Fb Fc : BaseCom dim)
    (D12 : List Nat) (hin : ∀ q : Fin dim, q ∈ [a, b, c, p1, q1, p2, q2, p3, q3] → (q : Nat) ∈ D12)
    (hRD : ∀ r ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], r ∉ D12)
    (hR : [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂].Nodup)
    (hRlt : ∀ r ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], r < dim)
    (hFa : ∀ σ, c_eval Fa σ = conjBy (pad_u dim a σz) σ)
    (hFb : ∀ σ, c_eval Fb σ = conjBy (pad_u dim b σz) σ)
    (hFc : ∀ σ, c_eval Fc σ = conjBy (pad_u dim c σz) σ)
    (hFfresh : ∀ m ∈ [m₁, m₂, m₃], ComFresh m Fa ∧ ComFresh m Fb ∧ ComFresh m Fc)
    (K : Idx → Square dim) (T : Idx → DensityMat dim) (hKW : ∀ p, Within D12 (K p))
    (hTc : ∀ p, ∀ w ∈ [M, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂],
      SuppAt dim w false (T p))
    (hTm : ∀ p, SuppAt dim m₁ p.ma (T p) ∧ SuppAt dim m₂ p.mb (T p) ∧ SuppAt dim m₃ p.mc (T p)) :
    c_eval (pairsCom a b c p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂
        Fa Fb Fc) (∑ p, conjBy (K p) (T p)) =
      ∑ i : AIdx, conjBy (pairsK a b c p1 q1 p2 q2 p3 q3 K i)
        (pairsT za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ T i) := by
  unfold pairsCom
  have hR' := hR
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hR'
  obtain ⟨⟨hr0_r1, hr0_r2, hr0_r3, hr0_r4, hr0_r5, hr0_r6, hr0_r7, hr0_r8, hr0_r9, hr0_r10, hr0_r11, hr0_r12, hr0_r13, hr0_r14, hr0_r15⟩, ⟨hr1_r2, hr1_r3, hr1_r4, hr1_r5, hr1_r6, hr1_r7, hr1_r8, hr1_r9, hr1_r10, hr1_r11, hr1_r12, hr1_r13, hr1_r14, hr1_r15⟩, ⟨hr2_r3, hr2_r4, hr2_r5, hr2_r6, hr2_r7, hr2_r8, hr2_r9, hr2_r10, hr2_r11, hr2_r12, hr2_r13, hr2_r14, hr2_r15⟩, ⟨hr3_r4, hr3_r5, hr3_r6, hr3_r7, hr3_r8, hr3_r9, hr3_r10, hr3_r11, hr3_r12, hr3_r13, hr3_r14, hr3_r15⟩, ⟨hr4_r5, hr4_r6, hr4_r7, hr4_r8, hr4_r9, hr4_r10, hr4_r11, hr4_r12, hr4_r13, hr4_r14, hr4_r15⟩, ⟨hr5_r6, hr5_r7, hr5_r8, hr5_r9, hr5_r10, hr5_r11, hr5_r12, hr5_r13, hr5_r14, hr5_r15⟩, ⟨hr6_r7, hr6_r8, hr6_r9, hr6_r10, hr6_r11, hr6_r12, hr6_r13, hr6_r14, hr6_r15⟩, ⟨hr7_r8, hr7_r9, hr7_r10, hr7_r11, hr7_r12, hr7_r13, hr7_r14, hr7_r15⟩, ⟨hr8_r9, hr8_r10, hr8_r11, hr8_r12, hr8_r13, hr8_r14, hr8_r15⟩, ⟨hr9_r10, hr9_r11, hr9_r12, hr9_r13, hr9_r14, hr9_r15⟩, ⟨hr10_r11, hr10_r12, hr10_r13, hr10_r14, hr10_r15⟩, ⟨hr11_r12, hr11_r13, hr11_r14, hr11_r15⟩, ⟨hr12_r13, hr12_r14, hr12_r15⟩, ⟨hr13_r14, hr13_r15⟩, hr14_r15, -⟩ := hR'
  have wr : ∀ (w : Fin dim) (r : Nat), w ∈ [a, b, c, p1, q1, p2, q2, p3, q3] → r ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] →
      (w : Nat) ≠ r := fun w r hw hr e ↦ hRD r hr (e ▸ hin w hw)
  have cm : ∀ {K : Square dim}, Within D12 K → ∀ r ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], CommutesAt K r :=
    fun hK r hr ↦ hK r (hRD r hr)
  have WDa : Within D12 (pad_u dim a σz) := Within.pad (hin a (by simp)) _
  have WDb : Within D12 (pad_u dim b σz) := Within.pad (hin b (by simp)) _
  have WDc : Within D12 (pad_u dim c σz) := Within.pad (hin c (by simp)) _
  simp only [c_eval_useq]
  -- routing pair 1
  rw [pair_step (ι := Idx) M m₁ p1 q1 za₁ za₂ xa₁ xa₂ m₂ m₃ Fb Fc (pad_u dim b σz) (pad_u dim c σz) hFb hFc
    (hRlt M (by simp)) (hRlt m₁ (by simp)) (hRlt za₁ (by simp)) (hRlt za₂ (by simp)) (hRlt xa₁ (by simp)) (hRlt xa₂ (by simp))
    (wr p1 M (by simp) (by simp)) (wr q1 M (by simp) (by simp)) (wr p1 za₁ (by simp) (by simp)) (wr q1 za₂ (by simp) (by simp)) (wr p1 xa₁ (by simp) (by simp)) (wr q1 xa₂ (by simp) (by simp))
    (Ne.symm hr0_r4) (Ne.symm hr0_r5) hr4_r5 (Ne.symm hr0_r6) (Ne.symm hr0_r7) hr6_r7 (Ne.symm hr1_r4) (Ne.symm hr1_r5)
    hr2_r4 hr2_r5 hr3_r4 hr3_r5
    (fun w hw ↦ cm WDb w ((show ∀ w ∈ [za₁, za₂, xa₁, xa₂, m₂, m₃, m₁], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw)) (fun w hw ↦ cm WDc w ((show ∀ w ∈ [za₁, za₂, xa₁, xa₂, m₂, m₃, m₁], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw))
    ⟨fresh_measurementCom m₁ M xa₁ [⟨p1, .x⟩] (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; intro h; exact (wr p1 m₁ (by simp) (by simp)) (by first | simpa using! h | simpa using! h.symm)) (Ne.symm hr0_r1) hr1_r6,
     fresh_measurementCom m₁ M xa₂ [⟨q1, .x⟩] (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; intro h; exact (wr q1 m₁ (by simp) (by simp)) (by first | simpa using! h | simpa using! h.symm)) (Ne.symm hr0_r1) hr1_r7,
     ⟨hr1_r6, (hFfresh m₁ (by simp)).2.1, trivial⟩, ⟨hr1_r7, (hFfresh m₁ (by simp)).2.2, trivial⟩⟩
    (fun v ↦ K v) (fun v ↦ T v) (fun v ↦ v.ma) (fun v ↦ v.mb) (fun v ↦ v.mc)
    (fun v ↦ hTc v M (by simp))
    (fun v ↦ hTc v za₁ (by simp))
    (fun v ↦ hTc v za₂ (by simp))
    (fun v ↦ hTc v xa₁ (by simp))
    (fun v ↦ hTc v xa₂ (by simp))
    (fun v ↦ (hTm v).1)
    (fun v ↦ (hTm v).2.1)
    (fun v ↦ (hTm v).2.2)
    (fun v w hw ↦ cm (hKW v) w ((show ∀ w ∈ [M, za₁, za₂, xa₁, xa₂, m₂, m₃, m₁], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw))
    (fun w hw ↦ cm (within_paulis _ (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; exact hin p1 (by simp))) w ((show ∀ w ∈ [M, za₁, za₂, m₂, m₃, m₁], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw))
    (fun w hw ↦ cm (within_paulis _ (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; exact hin q1 (by simp))) w ((show ∀ w ∈ [M, za₁, za₂, m₂, m₃, m₁], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw))
    (fun w hw ↦ cm (within_paulis _ (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; exact hin p1 (by simp))) w ((show ∀ w ∈ [M, xa₁, xa₂], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> simp) w hw))
    (fun w hw ↦ cm (within_paulis _ (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; exact hin q1 (by simp))) w ((show ∀ w ∈ [M, xa₁, xa₂], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> simp) w hw))
    ]
  beta_reduce
  -- routing pair 2
  rw [pair_step (ι := ((Idx × Bool) × Bool)) M m₂ p2 q2 zb₁ zb₂ xb₁ xb₂ m₁ m₃ Fa Fc (pad_u dim a σz) (pad_u dim c σz) hFa hFc
    (hRlt M (by simp)) (hRlt m₂ (by simp)) (hRlt zb₁ (by simp)) (hRlt zb₂ (by simp)) (hRlt xb₁ (by simp)) (hRlt xb₂ (by simp))
    (wr p2 M (by simp) (by simp)) (wr q2 M (by simp) (by simp)) (wr p2 zb₁ (by simp) (by simp)) (wr q2 zb₂ (by simp) (by simp)) (wr p2 xb₁ (by simp) (by simp)) (wr q2 xb₂ (by simp) (by simp))
    (Ne.symm hr0_r8) (Ne.symm hr0_r9) hr8_r9 (Ne.symm hr0_r10) (Ne.symm hr0_r11) hr10_r11 (Ne.symm hr2_r8) (Ne.symm hr2_r9)
    hr1_r8 hr1_r9 hr3_r8 hr3_r9
    (fun w hw ↦ cm WDa w ((show ∀ w ∈ [zb₁, zb₂, xb₁, xb₂, m₁, m₃, m₂], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw)) (fun w hw ↦ cm WDc w ((show ∀ w ∈ [zb₁, zb₂, xb₁, xb₂, m₁, m₃, m₂], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw))
    ⟨fresh_measurementCom m₂ M xb₁ [⟨p2, .x⟩] (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; intro h; exact (wr p2 m₂ (by simp) (by simp)) (by first | simpa using! h | simpa using! h.symm)) (Ne.symm hr0_r2) hr2_r10,
     fresh_measurementCom m₂ M xb₂ [⟨q2, .x⟩] (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; intro h; exact (wr q2 m₂ (by simp) (by simp)) (by first | simpa using! h | simpa using! h.symm)) (Ne.symm hr0_r2) hr2_r11,
     ⟨hr2_r10, (hFfresh m₂ (by simp)).1, trivial⟩, ⟨hr2_r11, (hFfresh m₂ (by simp)).2.2, trivial⟩⟩
    (fun v ↦ pairK p1 q1 (pad_u dim b σz) (pad_u dim c σz) v.1.1.ma v.1.2 v.2 v.1.1.mb v.1.1.mc (K v.1.1)) (fun v ↦ pairT za₁ za₂ xa₁ xa₂ v.1.1.ma v.1.2 v.2 (T v.1.1)) (fun v ↦ v.1.1.mb) (fun v ↦ v.1.1.ma) (fun v ↦ v.1.1.mc)
    (fun v ↦ pairT_supp_other (Ne.symm hr0_r4) (Ne.symm hr0_r5) (Ne.symm hr0_r6) (Ne.symm hr0_r7) _ _ _ _ (hTc v.1.1 M (by simp)))
    (fun v ↦ pairT_supp_other hr4_r8 hr5_r8 hr6_r8 hr7_r8 _ _ _ _ (hTc v.1.1 zb₁ (by simp)))
    (fun v ↦ pairT_supp_other hr4_r9 hr5_r9 hr6_r9 hr7_r9 _ _ _ _ (hTc v.1.1 zb₂ (by simp)))
    (fun v ↦ pairT_supp_other hr4_r10 hr5_r10 hr6_r10 hr7_r10 _ _ _ _ (hTc v.1.1 xb₁ (by simp)))
    (fun v ↦ pairT_supp_other hr4_r11 hr5_r11 hr6_r11 hr7_r11 _ _ _ _ (hTc v.1.1 xb₂ (by simp)))
    (fun v ↦ pairT_supp_other (Ne.symm hr2_r4) (Ne.symm hr2_r5) (Ne.symm hr2_r6) (Ne.symm hr2_r7) _ _ _ _ ((hTm v.1.1).2.1))
    (fun v ↦ pairT_supp_other (Ne.symm hr1_r4) (Ne.symm hr1_r5) (Ne.symm hr1_r6) (Ne.symm hr1_r7) _ _ _ _ ((hTm v.1.1).1))
    (fun v ↦ pairT_supp_other (Ne.symm hr3_r4) (Ne.symm hr3_r5) (Ne.symm hr3_r6) (Ne.symm hr3_r7) _ _ _ _ ((hTm v.1.1).2.2))
    (fun v w hw ↦ cm (within_pairK (hin p1 (by simp)) (hin q1 (by simp)) WDb WDc (hKW v.1.1) _ _ _ _ _) w ((show ∀ w ∈ [M, zb₁, zb₂, xb₁, xb₂, m₁, m₃, m₂], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw))
    (fun w hw ↦ cm (within_paulis _ (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; exact hin p2 (by simp))) w ((show ∀ w ∈ [M, zb₁, zb₂, m₁, m₃, m₂], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw))
    (fun w hw ↦ cm (within_paulis _ (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; exact hin q2 (by simp))) w ((show ∀ w ∈ [M, zb₁, zb₂, m₁, m₃, m₂], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw))
    (fun w hw ↦ cm (within_paulis _ (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; exact hin p2 (by simp))) w ((show ∀ w ∈ [M, xb₁, xb₂], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> simp) w hw))
    (fun w hw ↦ cm (within_paulis _ (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; exact hin q2 (by simp))) w ((show ∀ w ∈ [M, xb₁, xb₂], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> simp) w hw))
    ]
  beta_reduce
  -- routing pair 3
  rw [pair_step (ι := ((((Idx × Bool) × Bool) × Bool) × Bool)) M m₃ p3 q3 zc₁ zc₂ xc₁ xc₂ m₁ m₂ Fa Fb (pad_u dim a σz) (pad_u dim b σz) hFa hFb
    (hRlt M (by simp)) (hRlt m₃ (by simp)) (hRlt zc₁ (by simp)) (hRlt zc₂ (by simp)) (hRlt xc₁ (by simp)) (hRlt xc₂ (by simp))
    (wr p3 M (by simp) (by simp)) (wr q3 M (by simp) (by simp)) (wr p3 zc₁ (by simp) (by simp)) (wr q3 zc₂ (by simp) (by simp)) (wr p3 xc₁ (by simp) (by simp)) (wr q3 xc₂ (by simp) (by simp))
    (Ne.symm hr0_r12) (Ne.symm hr0_r13) hr12_r13 (Ne.symm hr0_r14) (Ne.symm hr0_r15) hr14_r15 (Ne.symm hr3_r12) (Ne.symm hr3_r13)
    hr1_r12 hr1_r13 hr2_r12 hr2_r13
    (fun w hw ↦ cm WDa w ((show ∀ w ∈ [zc₁, zc₂, xc₁, xc₂, m₁, m₂, m₃], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw)) (fun w hw ↦ cm WDb w ((show ∀ w ∈ [zc₁, zc₂, xc₁, xc₂, m₁, m₂, m₃], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw))
    ⟨fresh_measurementCom m₃ M xc₁ [⟨p3, .x⟩] (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; intro h; exact (wr p3 m₃ (by simp) (by simp)) (by first | simpa using! h | simpa using! h.symm)) (Ne.symm hr0_r3) hr3_r14,
     fresh_measurementCom m₃ M xc₂ [⟨q3, .x⟩] (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; intro h; exact (wr q3 m₃ (by simp) (by simp)) (by first | simpa using! h | simpa using! h.symm)) (Ne.symm hr0_r3) hr3_r15,
     ⟨hr3_r14, (hFfresh m₃ (by simp)).1, trivial⟩, ⟨hr3_r15, (hFfresh m₃ (by simp)).2.1, trivial⟩⟩
    (fun v ↦ pairK p2 q2 (pad_u dim a σz) (pad_u dim c σz) v.1.1.1.1.mb v.1.2 v.2 v.1.1.1.1.ma v.1.1.1.1.mc (pairK p1 q1 (pad_u dim b σz) (pad_u dim c σz) v.1.1.1.1.ma v.1.1.1.2 v.1.1.2 v.1.1.1.1.mb v.1.1.1.1.mc (K v.1.1.1.1))) (fun v ↦ pairT zb₁ zb₂ xb₁ xb₂ v.1.1.1.1.mb v.1.2 v.2 (pairT za₁ za₂ xa₁ xa₂ v.1.1.1.1.ma v.1.1.1.2 v.1.1.2 (T v.1.1.1.1))) (fun v ↦ v.1.1.1.1.mc) (fun v ↦ v.1.1.1.1.ma) (fun v ↦ v.1.1.1.1.mb)
    (fun v ↦ pairT_supp_other (Ne.symm hr0_r8) (Ne.symm hr0_r9) (Ne.symm hr0_r10) (Ne.symm hr0_r11) _ _ _ _ (pairT_supp_other (Ne.symm hr0_r4) (Ne.symm hr0_r5) (Ne.symm hr0_r6) (Ne.symm hr0_r7) _ _ _ _ (hTc v.1.1.1.1 M (by simp))))
    (fun v ↦ pairT_supp_other hr8_r12 hr9_r12 hr10_r12 hr11_r12 _ _ _ _ (pairT_supp_other hr4_r12 hr5_r12 hr6_r12 hr7_r12 _ _ _ _ (hTc v.1.1.1.1 zc₁ (by simp))))
    (fun v ↦ pairT_supp_other hr8_r13 hr9_r13 hr10_r13 hr11_r13 _ _ _ _ (pairT_supp_other hr4_r13 hr5_r13 hr6_r13 hr7_r13 _ _ _ _ (hTc v.1.1.1.1 zc₂ (by simp))))
    (fun v ↦ pairT_supp_other hr8_r14 hr9_r14 hr10_r14 hr11_r14 _ _ _ _ (pairT_supp_other hr4_r14 hr5_r14 hr6_r14 hr7_r14 _ _ _ _ (hTc v.1.1.1.1 xc₁ (by simp))))
    (fun v ↦ pairT_supp_other hr8_r15 hr9_r15 hr10_r15 hr11_r15 _ _ _ _ (pairT_supp_other hr4_r15 hr5_r15 hr6_r15 hr7_r15 _ _ _ _ (hTc v.1.1.1.1 xc₂ (by simp))))
    (fun v ↦ pairT_supp_other (Ne.symm hr3_r8) (Ne.symm hr3_r9) (Ne.symm hr3_r10) (Ne.symm hr3_r11) _ _ _ _ (pairT_supp_other (Ne.symm hr3_r4) (Ne.symm hr3_r5) (Ne.symm hr3_r6) (Ne.symm hr3_r7) _ _ _ _ ((hTm v.1.1.1.1).2.2)))
    (fun v ↦ pairT_supp_other (Ne.symm hr1_r8) (Ne.symm hr1_r9) (Ne.symm hr1_r10) (Ne.symm hr1_r11) _ _ _ _ (pairT_supp_other (Ne.symm hr1_r4) (Ne.symm hr1_r5) (Ne.symm hr1_r6) (Ne.symm hr1_r7) _ _ _ _ ((hTm v.1.1.1.1).1)))
    (fun v ↦ pairT_supp_other (Ne.symm hr2_r8) (Ne.symm hr2_r9) (Ne.symm hr2_r10) (Ne.symm hr2_r11) _ _ _ _ (pairT_supp_other (Ne.symm hr2_r4) (Ne.symm hr2_r5) (Ne.symm hr2_r6) (Ne.symm hr2_r7) _ _ _ _ ((hTm v.1.1.1.1).2.1)))
    (fun v w hw ↦ cm (within_pairK (hin p2 (by simp)) (hin q2 (by simp)) WDa WDc (within_pairK (hin p1 (by simp)) (hin q1 (by simp)) WDb WDc (hKW v.1.1.1.1) _ _ _ _ _) _ _ _ _ _) w ((show ∀ w ∈ [M, zc₁, zc₂, xc₁, xc₂, m₁, m₂, m₃], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw))
    (fun w hw ↦ cm (within_paulis _ (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; exact hin p3 (by simp))) w ((show ∀ w ∈ [M, zc₁, zc₂, m₁, m₂, m₃], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw))
    (fun w hw ↦ cm (within_paulis _ (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; exact hin q3 (by simp))) w ((show ∀ w ∈ [M, zc₁, zc₂, m₁, m₂, m₃], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw))
    (fun w hw ↦ cm (within_paulis _ (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; exact hin p3 (by simp))) w ((show ∀ w ∈ [M, xc₁, xc₂], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> simp) w hw))
    (fun w hw ↦ cm (within_paulis _ (fun f hf ↦ by rw [List.mem_singleton] at hf; subst hf; exact hin q3 (by simp))) w ((show ∀ w ∈ [M, xc₁, xc₂], w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> simp) w hw))
    ]
  beta_reduce
  -- the doubly guarded frames
  rw [nested1 (ι := AIdx) m₁ m₂ Fc (pad_u dim c σz) hFc (fun v ↦ pairK p3 q3 (pad_u dim a σz) (pad_u dim b σz) v.1.1.1.1.1.1.mc v.1.2 v.2 v.1.1.1.1.1.1.ma v.1.1.1.1.1.1.mb (pairK p2 q2 (pad_u dim a σz) (pad_u dim c σz) v.1.1.1.1.1.1.mb v.1.1.1.2 v.1.1.2 v.1.1.1.1.1.1.ma v.1.1.1.1.1.1.mc (pairK p1 q1 (pad_u dim b σz) (pad_u dim c σz) v.1.1.1.1.1.1.ma v.1.1.1.1.1.2 v.1.1.1.1.2 v.1.1.1.1.1.1.mb v.1.1.1.1.1.1.mc (K v.1.1.1.1.1.1)))) (fun v ↦ cm (within_pairK (hin p3 (by simp)) (hin q3 (by simp)) WDa WDb (within_pairK (hin p2 (by simp)) (hin q2 (by simp)) WDa WDc (within_pairK (hin p1 (by simp)) (hin q1 (by simp)) WDb WDc (hKW v.1.1.1.1.1.1) _ _ _ _ _) _ _ _ _ _) _ _ _ _ _) m₁ (by simp))
    (fun v ↦ cm (within_pairK (hin p3 (by simp)) (hin q3 (by simp)) WDa WDb (within_pairK (hin p2 (by simp)) (hin q2 (by simp)) WDa WDc (within_pairK (hin p1 (by simp)) (hin q1 (by simp)) WDb WDc (hKW v.1.1.1.1.1.1) _ _ _ _ _) _ _ _ _ _) _ _ _ _ _) m₂ (by simp)) (fun v ↦ pairT zc₁ zc₂ xc₁ xc₂ v.1.1.1.1.1.1.mc v.1.2 v.2 (pairT zb₁ zb₂ xb₁ xb₂ v.1.1.1.1.1.1.mb v.1.1.1.2 v.1.1.2 (pairT za₁ za₂ xa₁ xa₂ v.1.1.1.1.1.1.ma v.1.1.1.1.1.2 v.1.1.1.1.2 (T v.1.1.1.1.1.1)))) (fun v ↦ v.1.1.1.1.1.1.ma) (fun v ↦ v.1.1.1.1.1.1.mb)
    (fun v ↦ pairT_supp_other (Ne.symm hr1_r12) (Ne.symm hr1_r13) (Ne.symm hr1_r14) (Ne.symm hr1_r15) _ _ _ _ (pairT_supp_other (Ne.symm hr1_r8) (Ne.symm hr1_r9) (Ne.symm hr1_r10) (Ne.symm hr1_r11) _ _ _ _ (pairT_supp_other (Ne.symm hr1_r4) (Ne.symm hr1_r5) (Ne.symm hr1_r6) (Ne.symm hr1_r7) _ _ _ _ ((hTm v.1.1.1.1.1.1).1)))) (fun v ↦ pairT_supp_other (Ne.symm hr2_r12) (Ne.symm hr2_r13) (Ne.symm hr2_r14) (Ne.symm hr2_r15) _ _ _ _ (pairT_supp_other (Ne.symm hr2_r8) (Ne.symm hr2_r9) (Ne.symm hr2_r10) (Ne.symm hr2_r11) _ _ _ _ (pairT_supp_other (Ne.symm hr2_r4) (Ne.symm hr2_r5) (Ne.symm hr2_r6) (Ne.symm hr2_r7) _ _ _ _ ((hTm v.1.1.1.1.1.1).2.1))))]
  beta_reduce
  rw [nested1 (ι := AIdx) m₁ m₃ Fb (pad_u dim b σz) hFb (fun v ↦ ifD (v.1.1.1.1.1.1.ma && v.1.1.1.1.1.1.mb) (pad_u dim c σz) * (pairK p3 q3 (pad_u dim a σz) (pad_u dim b σz) v.1.1.1.1.1.1.mc v.1.2 v.2 v.1.1.1.1.1.1.ma v.1.1.1.1.1.1.mb (pairK p2 q2 (pad_u dim a σz) (pad_u dim c σz) v.1.1.1.1.1.1.mb v.1.1.1.2 v.1.1.2 v.1.1.1.1.1.1.ma v.1.1.1.1.1.1.mc (pairK p1 q1 (pad_u dim b σz) (pad_u dim c σz) v.1.1.1.1.1.1.ma v.1.1.1.1.1.2 v.1.1.1.1.2 v.1.1.1.1.1.1.mb v.1.1.1.1.1.1.mc (K v.1.1.1.1.1.1))))) (fun v ↦ cm ((within_ifD WDc _).mul (within_pairK (hin p3 (by simp)) (hin q3 (by simp)) WDa WDb (within_pairK (hin p2 (by simp)) (hin q2 (by simp)) WDa WDc (within_pairK (hin p1 (by simp)) (hin q1 (by simp)) WDb WDc (hKW v.1.1.1.1.1.1) _ _ _ _ _) _ _ _ _ _) _ _ _ _ _)) m₁ (by simp))
    (fun v ↦ cm ((within_ifD WDc _).mul (within_pairK (hin p3 (by simp)) (hin q3 (by simp)) WDa WDb (within_pairK (hin p2 (by simp)) (hin q2 (by simp)) WDa WDc (within_pairK (hin p1 (by simp)) (hin q1 (by simp)) WDb WDc (hKW v.1.1.1.1.1.1) _ _ _ _ _) _ _ _ _ _) _ _ _ _ _)) m₃ (by simp)) (fun v ↦ pairT zc₁ zc₂ xc₁ xc₂ v.1.1.1.1.1.1.mc v.1.2 v.2 (pairT zb₁ zb₂ xb₁ xb₂ v.1.1.1.1.1.1.mb v.1.1.1.2 v.1.1.2 (pairT za₁ za₂ xa₁ xa₂ v.1.1.1.1.1.1.ma v.1.1.1.1.1.2 v.1.1.1.1.2 (T v.1.1.1.1.1.1)))) (fun v ↦ v.1.1.1.1.1.1.ma) (fun v ↦ v.1.1.1.1.1.1.mc)
    (fun v ↦ pairT_supp_other (Ne.symm hr1_r12) (Ne.symm hr1_r13) (Ne.symm hr1_r14) (Ne.symm hr1_r15) _ _ _ _ (pairT_supp_other (Ne.symm hr1_r8) (Ne.symm hr1_r9) (Ne.symm hr1_r10) (Ne.symm hr1_r11) _ _ _ _ (pairT_supp_other (Ne.symm hr1_r4) (Ne.symm hr1_r5) (Ne.symm hr1_r6) (Ne.symm hr1_r7) _ _ _ _ ((hTm v.1.1.1.1.1.1).1)))) (fun v ↦ pairT_supp_other (Ne.symm hr3_r12) (Ne.symm hr3_r13) (Ne.symm hr3_r14) (Ne.symm hr3_r15) _ _ _ _ (pairT_supp_other (Ne.symm hr3_r8) (Ne.symm hr3_r9) (Ne.symm hr3_r10) (Ne.symm hr3_r11) _ _ _ _ (pairT_supp_other (Ne.symm hr3_r4) (Ne.symm hr3_r5) (Ne.symm hr3_r6) (Ne.symm hr3_r7) _ _ _ _ ((hTm v.1.1.1.1.1.1).2.2))))]
  beta_reduce
  rw [nested1 (ι := AIdx) m₂ m₃ Fa (pad_u dim a σz) hFa (fun v ↦ ifD (v.1.1.1.1.1.1.ma && v.1.1.1.1.1.1.mc) (pad_u dim b σz) * (ifD (v.1.1.1.1.1.1.ma && v.1.1.1.1.1.1.mb) (pad_u dim c σz) * (pairK p3 q3 (pad_u dim a σz) (pad_u dim b σz) v.1.1.1.1.1.1.mc v.1.2 v.2 v.1.1.1.1.1.1.ma v.1.1.1.1.1.1.mb (pairK p2 q2 (pad_u dim a σz) (pad_u dim c σz) v.1.1.1.1.1.1.mb v.1.1.1.2 v.1.1.2 v.1.1.1.1.1.1.ma v.1.1.1.1.1.1.mc (pairK p1 q1 (pad_u dim b σz) (pad_u dim c σz) v.1.1.1.1.1.1.ma v.1.1.1.1.1.2 v.1.1.1.1.2 v.1.1.1.1.1.1.mb v.1.1.1.1.1.1.mc (K v.1.1.1.1.1.1)))))) (fun v ↦ cm ((within_ifD WDb _).mul ((within_ifD WDc _).mul (within_pairK (hin p3 (by simp)) (hin q3 (by simp)) WDa WDb (within_pairK (hin p2 (by simp)) (hin q2 (by simp)) WDa WDc (within_pairK (hin p1 (by simp)) (hin q1 (by simp)) WDb WDc (hKW v.1.1.1.1.1.1) _ _ _ _ _) _ _ _ _ _) _ _ _ _ _))) m₂ (by simp))
    (fun v ↦ cm ((within_ifD WDb _).mul ((within_ifD WDc _).mul (within_pairK (hin p3 (by simp)) (hin q3 (by simp)) WDa WDb (within_pairK (hin p2 (by simp)) (hin q2 (by simp)) WDa WDc (within_pairK (hin p1 (by simp)) (hin q1 (by simp)) WDb WDc (hKW v.1.1.1.1.1.1) _ _ _ _ _) _ _ _ _ _) _ _ _ _ _))) m₃ (by simp)) (fun v ↦ pairT zc₁ zc₂ xc₁ xc₂ v.1.1.1.1.1.1.mc v.1.2 v.2 (pairT zb₁ zb₂ xb₁ xb₂ v.1.1.1.1.1.1.mb v.1.1.1.2 v.1.1.2 (pairT za₁ za₂ xa₁ xa₂ v.1.1.1.1.1.1.ma v.1.1.1.1.1.2 v.1.1.1.1.2 (T v.1.1.1.1.1.1)))) (fun v ↦ v.1.1.1.1.1.1.mb) (fun v ↦ v.1.1.1.1.1.1.mc)
    (fun v ↦ pairT_supp_other (Ne.symm hr2_r12) (Ne.symm hr2_r13) (Ne.symm hr2_r14) (Ne.symm hr2_r15) _ _ _ _ (pairT_supp_other (Ne.symm hr2_r8) (Ne.symm hr2_r9) (Ne.symm hr2_r10) (Ne.symm hr2_r11) _ _ _ _ (pairT_supp_other (Ne.symm hr2_r4) (Ne.symm hr2_r5) (Ne.symm hr2_r6) (Ne.symm hr2_r7) _ _ _ _ ((hTm v.1.1.1.1.1.1).2.1)))) (fun v ↦ pairT_supp_other (Ne.symm hr3_r12) (Ne.symm hr3_r13) (Ne.symm hr3_r14) (Ne.symm hr3_r15) _ _ _ _ (pairT_supp_other (Ne.symm hr3_r8) (Ne.symm hr3_r9) (Ne.symm hr3_r10) (Ne.symm hr3_r11) _ _ _ _ (pairT_supp_other (Ne.symm hr3_r4) (Ne.symm hr3_r5) (Ne.symm hr3_r6) (Ne.symm hr3_r7) _ _ _ _ ((hTm v.1.1.1.1.1.1).2.2))))]
  beta_reduce
  rfl

/-! ## The readout frames commute with the routing pairs -/

theorem comm_ifD_pad (s t : Bool) (u v : Nat) :
    Commute (ifD s (pad_u dim u σz)) (ifD t (pad_u dim v σz)) := by
  have h : Commute (pad_u dim u σz) (pad_u dim v σz) := by
    by_cases huv : u = v
    · subst huv; exact Commute.refl _
    · exact pad_u_disjoint_comm' dim u v σz σz huv
  cases s <;> cases t <;> simp [ifD, h]

theorem comm_ifD_pad1 (s : Bool) (u v : Nat) :
    Commute (ifD s (pad_u dim u σz)) (pad_u dim v σz) := comm_ifD_pad s true u v

theorem comm_ifD_proj {u : Nat} {p : Fin dim} (h : u ≠ (p : Nat)) (s : Bool) (k : PKind) (b : Bool) :
    Commute (ifD s (pad_u dim u σz)) (projHalf (paulis dim [⟨p, k⟩]) b) := by
  have hc : CommutesAt (projHalf (paulis dim [⟨p, k⟩]) b) u :=
    cProj (within_paulis (S := [(p : Nat)]) _ (fun f hf ↦ by
      rw [List.mem_singleton] at hf; subst hf; exact List.mem_singleton_self _) u
      (by simpa using! h)) b
  cases s
  · exact Commute.one_left _
  · exact (hc σz).symm

/-- A factor that commutes with a pair's frames and readouts passes through the pair. -/
theorem pairK_pull {p q : Fin dim} {Du Dv K D : Square dim} (hu : Commute D Du)
    (hv : Commute D Dv) (hp : ∀ k b, Commute D (projHalf (paulis dim [⟨p, k⟩]) b))
    (hq : ∀ k b, Commute D (projHalf (paulis dim [⟨q, k⟩]) b)) (c s1 s2 su sv : Bool) :
    pairK p q Du Dv c s1 s2 su sv (D * K) = D * pairK p q Du Dv c s1 s2 su sv K := by
  have cI : ∀ (s : Bool) {E : Square dim}, Commute D E → Commute D (ifD s E) := by
    intro s E h; cases s
    · exact Commute.one_right _
    · exact h
  unfold pairK; split
  · rw [(hp .z s1).symm.left_comm, (hq .z s2).symm.left_comm, (cI s2 hu).symm.left_comm,
      (cI sv hu).symm.left_comm, (cI s1 hv).symm.left_comm, (cI su hv).symm.left_comm]
  · rw [(hp .x s1).symm.left_comm, (hq .x s2).symm.left_comm, (cI s1 hu).symm.left_comm,
      (cI s2 hv).symm.left_comm]

theorem within_pairsK {S : List Nat} {a b c p1 q1 p2 q2 p3 q3 : Fin dim} {K : Idx → Square dim}
    (hin : ∀ q : Fin dim, q ∈ [a, b, c, p1, q1, p2, q2, p3, q3] → (q : Nat) ∈ S)
    (hK : ∀ p, Within S (K p)) (i : AIdx) : Within S (pairsK a b c p1 q1 p2 q2 p3 q3 K i) := by
  have W : ∀ q : Fin dim, q ∈ [a, b, c, p1, q1, p2, q2, p3, q3] → Within S (pad_u dim q σz) :=
    fun q hq ↦ Within.pad (hin q hq) σz
  unfold pairsK
  exact (within_ifD (W a (by simp)) _).mul ((within_ifD (W b (by simp)) _).mul
    ((within_ifD (W c (by simp)) _).mul
      (within_pairK (hin p3 (by simp)) (hin q3 (by simp)) (W a (by simp)) (W b (by simp))
        (within_pairK (hin p2 (by simp)) (hin q2 (by simp)) (W a (by simp)) (W c (by simp))
          (within_pairK (hin p1 (by simp)) (hin q1 (by simp)) (W b (by simp)) (W c (by simp))
            (hK _) _ _ _ _ _) _ _ _ _ _) _ _ _ _ _)))

set_option maxHeartbeats 1000000 in
/-- **The readout frames last**: the branch operator with the three readout frames after the
pairs and the doubly guarded frames is `autoKI`. -/
theorem autoKI_heads {a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim}
    (hD : [a, b, c, x, y, z, p1, q1, p2, q2, p3, q3].Nodup) (i : AIdx) :
    autoKI a b c x y z p1 q1 p2 q2 p3 q3 i =
      ifD i.base.sz (pad_u dim c σz) * (ifD i.base.sy (pad_u dim b σz) *
        (ifD i.base.sx (pad_u dim a σz) *
          pairsK a b c p1 q1 p2 q2 p3 q3
            (fun p ↦ measKG a b c x y z (autoPrepP x y z p1 q1 p2 q2 p3 q3) p) i)) := by
  have nd : ∀ u ∈ [a, b, c], ∀ w ∈ [p1, q1, p2, q2, p3, q3], (u : Nat) ≠ (w : Nat) := by
    intro u hu w hw e
    have hdis := List.disjoint_of_nodup_append
      (show ([a, b, c, x, y, z] ++ [p1, q1, p2, q2, p3, q3]).Nodup from hD)
    have hu6 : u ∈ [a, b, c, x, y, z] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
      rcases hu with h | h | h <;> simp [h]
    exact hdis hu6 (by rw [Fin.ext e]; exact hw)
  have J : ∀ (s : Bool) (u w : Fin dim), u ∈ [a, b, c] → w ∈ [p1, q1, p2, q2, p3, q3] →
      ∀ k bb, Commute (ifD s (pad_u dim u σz)) (projHalf (paulis dim [⟨w, k⟩]) bb) :=
    fun s u w hu hw ↦ comm_ifD_proj (nd u hu w hw) s
  unfold autoKI autoK pairsK
  -- `Z_c` on the readout record sz
  rw [pairK_pull (comm_ifD_pad1 _ _ _) (comm_ifD_pad1 _ _ _) (J _ c p1 (by simp) (by simp))
      (J _ c q1 (by simp) (by simp)),
    pairK_pull (comm_ifD_pad1 _ _ _) (comm_ifD_pad1 _ _ _) (J _ c p2 (by simp) (by simp))
      (J _ c q2 (by simp) (by simp)),
    pairK_pull (comm_ifD_pad1 _ _ _) (comm_ifD_pad1 _ _ _) (J _ c p3 (by simp) (by simp))
      (J _ c q3 (by simp) (by simp)),
    (comm_ifD_pad i.base.sz _ c c).symm.left_comm, (comm_ifD_pad i.base.sz _ c b).symm.left_comm,
    (comm_ifD_pad i.base.sz _ c a).symm.left_comm]
  -- `Z_b` on sy
  rw [pairK_pull (comm_ifD_pad1 _ _ _) (comm_ifD_pad1 _ _ _) (J _ b p1 (by simp) (by simp))
      (J _ b q1 (by simp) (by simp)),
    pairK_pull (comm_ifD_pad1 _ _ _) (comm_ifD_pad1 _ _ _) (J _ b p2 (by simp) (by simp))
      (J _ b q2 (by simp) (by simp)),
    pairK_pull (comm_ifD_pad1 _ _ _) (comm_ifD_pad1 _ _ _) (J _ b p3 (by simp) (by simp))
      (J _ b q3 (by simp) (by simp)),
    (comm_ifD_pad i.base.sy _ b c).symm.left_comm, (comm_ifD_pad i.base.sy _ b b).symm.left_comm,
    (comm_ifD_pad i.base.sy _ b a).symm.left_comm]
  -- `Z_a` on sx
  rw [pairK_pull (comm_ifD_pad1 _ _ _) (comm_ifD_pad1 _ _ _) (J _ a p1 (by simp) (by simp))
      (J _ a q1 (by simp) (by simp)),
    pairK_pull (comm_ifD_pad1 _ _ _) (comm_ifD_pad1 _ _ _) (J _ a p2 (by simp) (by simp))
      (J _ a q2 (by simp) (by simp)),
    pairK_pull (comm_ifD_pad1 _ _ _) (comm_ifD_pad1 _ _ _) (J _ a p3 (by simp) (by simp))
      (J _ a q3 (by simp) (by simp)),
    (comm_ifD_pad i.base.sx _ a c).symm.left_comm, (comm_ifD_pad i.base.sx _ a b).symm.left_comm,
    (comm_ifD_pad i.base.sx _ a a).symm.left_comm]

/-- The template after its reset. -/
noncomputable def autoBody (a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim) (M m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat) (Fa Fb Fc : BaseCom dim) : BaseCom dim :=
  Com.useq (autoPrepCom x y z p1 q1 p2 q2 p3 q3)
    (Com.useq (measCom a b c x y z M m₁ m₂ m₃ s₁ s₂ s₃)
      (Com.useq
        (pairsCom a b c p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂
          Fa Fb Fc)
        (Com.useq (Com.meas s₁ Fa Com.cskip) (Com.useq (Com.meas s₂ Fb Com.cskip)
          (Com.meas s₃ Fc Com.cskip)))))

set_option maxHeartbeats 0 in
/-- **The template after its reset is the branch sum of `autoK`.** -/
theorem auto_body (a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim) (M m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat) (Fa Fb Fc : BaseCom dim)
    (hD : [a, b, c, x, y, z, p1, q1, p2, q2, p3, q3].Nodup)
    (hR : [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂].Nodup)
    (hRlt : ∀ r ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁,
      xc₂], r < dim)
    (hRD : ∀ r ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁,
      xc₂], r ∉ [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3])
    (hFa : ∀ σ, c_eval Fa σ = conjBy (pad_u dim a σz) σ)
    (hFb : ∀ σ, c_eval Fb σ = conjBy (pad_u dim b σz) σ)
    (hFc : ∀ σ, c_eval Fc σ = conjBy (pad_u dim c σz) σ)
    (hFfresh : ∀ m ∈ [m₁, m₂, m₃], ComFresh m Fa ∧ ComFresh m Fb ∧ ComFresh m Fc)
    (τ : DensityMat dim)
    (hτS : ∀ w : Fin dim, w ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → SuppAt dim w false τ)
    (hτR : CleanOn dim [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂,
      xc₁, xc₂] τ) :
    c_eval (autoBody a b c x y z p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ s₁ s₂ s₃
        za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc) τ =
      ∑ i : AIdx, conjBy (autoKI a b c x y z p1 q1 p2 q2 p3 q3 i)
        (allRecs m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ i τ) := by
  -- distinctness
  have hD' := hD
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hD'
  obtain ⟨⟨hw0_w1, hw0_w2, hw0_w3, hw0_w4, hw0_w5, hw0_w6, hw0_w7, hw0_w8, hw0_w9, hw0_w10, hw0_w11⟩, ⟨hw1_w2, hw1_w3, hw1_w4, hw1_w5, hw1_w6, hw1_w7, hw1_w8, hw1_w9, hw1_w10, hw1_w11⟩, ⟨hw2_w3, hw2_w4, hw2_w5, hw2_w6, hw2_w7, hw2_w8, hw2_w9, hw2_w10, hw2_w11⟩, ⟨hw3_w4, hw3_w5, hw3_w6, hw3_w7, hw3_w8, hw3_w9, hw3_w10, hw3_w11⟩, ⟨hw4_w5, hw4_w6, hw4_w7, hw4_w8, hw4_w9, hw4_w10, hw4_w11⟩, ⟨hw5_w6, hw5_w7, hw5_w8, hw5_w9, hw5_w10, hw5_w11⟩, ⟨hw6_w7, hw6_w8, hw6_w9, hw6_w10, hw6_w11⟩, ⟨hw7_w8, hw7_w9, hw7_w10, hw7_w11⟩, ⟨hw8_w9, hw8_w10, hw8_w11⟩, ⟨hw9_w10, hw9_w11⟩, hw10_w11, -⟩ := hD'
  have hR' := hR
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hR'
  obtain ⟨⟨hr0_r1, hr0_r2, hr0_r3, hr0_r4, hr0_r5, hr0_r6, hr0_r7, hr0_r8, hr0_r9, hr0_r10, hr0_r11, hr0_r12, hr0_r13, hr0_r14, hr0_r15, hr0_r16, hr0_r17, hr0_r18⟩, ⟨hr1_r2, hr1_r3, hr1_r4, hr1_r5, hr1_r6, hr1_r7, hr1_r8, hr1_r9, hr1_r10, hr1_r11, hr1_r12, hr1_r13, hr1_r14, hr1_r15, hr1_r16, hr1_r17, hr1_r18⟩, ⟨hr2_r3, hr2_r4, hr2_r5, hr2_r6, hr2_r7, hr2_r8, hr2_r9, hr2_r10, hr2_r11, hr2_r12, hr2_r13, hr2_r14, hr2_r15, hr2_r16, hr2_r17, hr2_r18⟩, ⟨hr3_r4, hr3_r5, hr3_r6, hr3_r7, hr3_r8, hr3_r9, hr3_r10, hr3_r11, hr3_r12, hr3_r13, hr3_r14, hr3_r15, hr3_r16, hr3_r17, hr3_r18⟩, ⟨hr4_r5, hr4_r6, hr4_r7, hr4_r8, hr4_r9, hr4_r10, hr4_r11, hr4_r12, hr4_r13, hr4_r14, hr4_r15, hr4_r16, hr4_r17, hr4_r18⟩, ⟨hr5_r6, hr5_r7, hr5_r8, hr5_r9, hr5_r10, hr5_r11, hr5_r12, hr5_r13, hr5_r14, hr5_r15, hr5_r16, hr5_r17, hr5_r18⟩, ⟨hr6_r7, hr6_r8, hr6_r9, hr6_r10, hr6_r11, hr6_r12, hr6_r13, hr6_r14, hr6_r15, hr6_r16, hr6_r17, hr6_r18⟩, ⟨hr7_r8, hr7_r9, hr7_r10, hr7_r11, hr7_r12, hr7_r13, hr7_r14, hr7_r15, hr7_r16, hr7_r17, hr7_r18⟩, ⟨hr8_r9, hr8_r10, hr8_r11, hr8_r12, hr8_r13, hr8_r14, hr8_r15, hr8_r16, hr8_r17, hr8_r18⟩, ⟨hr9_r10, hr9_r11, hr9_r12, hr9_r13, hr9_r14, hr9_r15, hr9_r16, hr9_r17, hr9_r18⟩, ⟨hr10_r11, hr10_r12, hr10_r13, hr10_r14, hr10_r15, hr10_r16, hr10_r17, hr10_r18⟩, ⟨hr11_r12, hr11_r13, hr11_r14, hr11_r15, hr11_r16, hr11_r17, hr11_r18⟩, ⟨hr12_r13, hr12_r14, hr12_r15, hr12_r16, hr12_r17, hr12_r18⟩, ⟨hr13_r14, hr13_r15, hr13_r16, hr13_r17, hr13_r18⟩, ⟨hr14_r15, hr14_r16, hr14_r17, hr14_r18⟩, ⟨hr15_r16, hr15_r17, hr15_r18⟩, ⟨hr16_r17, hr16_r18⟩, hr17_r18, -⟩ := hR'
  have nx : ∀ {u v : Fin dim}, u ≠ v → (u : Nat) ≠ v := fun h e ↦ h (Fin.ext e)
  have inD : ∀ q : Fin dim, q ∈ [a, b, c, x, y, z, p1, q1, p2, q2, p3, q3] → (q : Nat) ∈ [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3] := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have wr : ∀ (w : Fin dim) (r : Nat), w ∈ [a, b, c, x, y, z, p1, q1, p2, q2, p3, q3] → r ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] →
      (w : Nat) ≠ r := fun w r hw hr e ↦ hRD r hr (e ▸ inD w hw)
  have cm : ∀ {K : Square dim}, Within [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3] K → ∀ r ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], CommutesAt K r :=
    fun hK r hr ↦ hK r (hRD r hr)
  have hd9 : [(x : Nat), y, z, p1, q1, p2, q2, p3, q3].Nodup := by
    have := (List.drop_sublist 3 _).nodup hD
    exact (List.Nodup.map_on (fun u _ v _ h ↦ Fin.ext h) this : _)
  have W0 : Within [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3] (autoPrepP x y z p1 q1 p2 q2 p3 q3) :=
    within_autoPrepP (fun w hw ↦ inD w (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      hw3_w4 hw3_w5 hw4_w5
  have WM : ∀ p, Within [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3] (measKG a b c x y z (autoPrepP x y z p1 q1 p2 q2 p3 q3) p) :=
    within_measKG (fun q hq ↦ inD q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)) W0
  have WDa : Within [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3] (pad_u dim a σz) := Within.pad (inD a (by simp)) _
  have WDb : Within [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3] (pad_u dim b σz) := Within.pad (inD b (by simp)) _
  have WDc : Within [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3] (pad_u dim c σz) := Within.pad (inD c (by simp)) _
  simp only [autoBody, c_eval_useq]
  rw [autoPrepCom_eval hd9 τ hτS]
  have hR6 : [m₁, m₂, m₃, s₁, s₂, s₃].Nodup := (hR.sublist ((List.take_sublist 6 _).trans (List.drop_sublist 1 _)) : _)
  have lt6 : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃], r < dim := fun r hr ↦ hRlt r ((show ∀ w ∈ [m₁, m₂, m₃, s₁, s₂, s₃], w ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) r hr)
  have cl6 : CleanOn dim [m₁, m₂, m₃, s₁, s₂, s₃] τ := fun w hw ↦ hτR w ((show ∀ w ∈ [m₁, m₂, m₃, s₁, s₂, s₃], w ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) w hw)
  have RS := fun p ↦ recs_supp hR6 lt6 p cl6
  have hRM : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃], r ≠ M := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(Ne.symm hr0_r1), (Ne.symm hr0_r2), (Ne.symm hr0_r3), (Ne.symm hr0_r4), (Ne.symm hr0_r5), (Ne.symm hr0_r6)]
  rw [after_meas_gen a b c x y z M m₁ m₂ m₃ s₁ s₂ s₃ _ [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3]
    (fun q hq ↦ inD q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    W0 hw0_w3 hw1_w4 hw2_w5 (hRlt M (by simp)) (fun r hr ↦ hRD r ((show ∀ w ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃], w ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) r hr)) hRM τ (hτR M (by simp))]
  have hR13 : [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂].Nodup := hR.sublist
    ((((((((List.Sublist.refl [za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂]).cons s₃).cons s₂).cons s₁).cons_cons m₃).cons_cons m₂).cons_cons m₁).cons_cons M)
  rw [auto_pairs a b c p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂
    Fa Fb Fc [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3]
    (fun q hq ↦ inD q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    (fun r hr ↦ hRD r ((show ∀ w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], w ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) r hr)) hR13 (fun r hr ↦ hRlt r ((show ∀ w ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], w ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) r hr)) hFa hFb hFc hFfresh
    (fun p ↦ measKG a b c x y z (autoPrepP x y z p1 q1 p2 q2 p3 q3) p)
    (fun p ↦ recs m₁ m₂ m₃ s₁ s₂ s₃ p τ)
    (fun p ↦ WM p)
    (fun p w hw ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h]; exact recs_other (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr0_r1, hr0_r2, hr0_r3, hr0_r4, hr0_r5, hr0_r6⟩) p false (hτR M (by simp))
      · rw [h]; exact recs_other (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm hr1_r7), (Ne.symm hr2_r7), (Ne.symm hr3_r7), (Ne.symm hr4_r7), (Ne.symm hr5_r7), (Ne.symm hr6_r7)⟩) p false (hτR za₁ (by simp))
      · rw [h]; exact recs_other (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm hr1_r8), (Ne.symm hr2_r8), (Ne.symm hr3_r8), (Ne.symm hr4_r8), (Ne.symm hr5_r8), (Ne.symm hr6_r8)⟩) p false (hτR za₂ (by simp))
      · rw [h]; exact recs_other (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm hr1_r9), (Ne.symm hr2_r9), (Ne.symm hr3_r9), (Ne.symm hr4_r9), (Ne.symm hr5_r9), (Ne.symm hr6_r9)⟩) p false (hτR xa₁ (by simp))
      · rw [h]; exact recs_other (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm hr1_r10), (Ne.symm hr2_r10), (Ne.symm hr3_r10), (Ne.symm hr4_r10), (Ne.symm hr5_r10), (Ne.symm hr6_r10)⟩) p false (hτR xa₂ (by simp))
      · rw [h]; exact recs_other (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm hr1_r11), (Ne.symm hr2_r11), (Ne.symm hr3_r11), (Ne.symm hr4_r11), (Ne.symm hr5_r11), (Ne.symm hr6_r11)⟩) p false (hτR zb₁ (by simp))
      · rw [h]; exact recs_other (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm hr1_r12), (Ne.symm hr2_r12), (Ne.symm hr3_r12), (Ne.symm hr4_r12), (Ne.symm hr5_r12), (Ne.symm hr6_r12)⟩) p false (hτR zb₂ (by simp))
      · rw [h]; exact recs_other (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm hr1_r13), (Ne.symm hr2_r13), (Ne.symm hr3_r13), (Ne.symm hr4_r13), (Ne.symm hr5_r13), (Ne.symm hr6_r13)⟩) p false (hτR xb₁ (by simp))
      · rw [h]; exact recs_other (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm hr1_r14), (Ne.symm hr2_r14), (Ne.symm hr3_r14), (Ne.symm hr4_r14), (Ne.symm hr5_r14), (Ne.symm hr6_r14)⟩) p false (hτR xb₂ (by simp))
      · rw [h]; exact recs_other (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm hr1_r15), (Ne.symm hr2_r15), (Ne.symm hr3_r15), (Ne.symm hr4_r15), (Ne.symm hr5_r15), (Ne.symm hr6_r15)⟩) p false (hτR zc₁ (by simp))
      · rw [h]; exact recs_other (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm hr1_r16), (Ne.symm hr2_r16), (Ne.symm hr3_r16), (Ne.symm hr4_r16), (Ne.symm hr5_r16), (Ne.symm hr6_r16)⟩) p false (hτR zc₂ (by simp))
      · rw [h]; exact recs_other (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm hr1_r17), (Ne.symm hr2_r17), (Ne.symm hr3_r17), (Ne.symm hr4_r17), (Ne.symm hr5_r17), (Ne.symm hr6_r17)⟩) p false (hτR xc₁ (by simp))
      · rw [h]; exact recs_other (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm hr1_r18), (Ne.symm hr2_r18), (Ne.symm hr3_r18), (Ne.symm hr4_r18), (Ne.symm hr5_r18), (Ne.symm hr6_r18)⟩) p false (hτR xc₂ (by simp))
      )
    (fun p ↦ ⟨(RS p).1, (RS p).2.1, (RS p).2.2.1⟩)]
  -- the readout frames, after the pairs
  have WP : ∀ i : AIdx, Within [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3] (pairsK a b c p1 q1 p2 q2 p3 q3 (fun p ↦ measKG a b c x y z (autoPrepP x y z p1 q1 p2 q2 p3 q3) p) i) := fun i ↦
    within_pairsK (fun q hq ↦ inD q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)) WM i
  have S1 : ∀ i : AIdx, SuppAt dim s₁ i.base.sx (pairsT za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ (fun p ↦ recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) i) := fun i ↦ by
    unfold pairsT; exact (pairT_supp_other (Ne.symm hr4_r15) (Ne.symm hr4_r16) (Ne.symm hr4_r17) (Ne.symm hr4_r18) _ _ _ _ (pairT_supp_other (Ne.symm hr4_r11) (Ne.symm hr4_r12) (Ne.symm hr4_r13) (Ne.symm hr4_r14) _ _ _ _ (pairT_supp_other (Ne.symm hr4_r7) (Ne.symm hr4_r8) (Ne.symm hr4_r9) (Ne.symm hr4_r10) _ _ _ _ ((RS i.base).2.2.2.1))))
  have S2 : ∀ i : AIdx, SuppAt dim s₂ i.base.sy (pairsT za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ (fun p ↦ recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) i) := fun i ↦ by
    unfold pairsT; exact (pairT_supp_other (Ne.symm hr5_r15) (Ne.symm hr5_r16) (Ne.symm hr5_r17) (Ne.symm hr5_r18) _ _ _ _ (pairT_supp_other (Ne.symm hr5_r11) (Ne.symm hr5_r12) (Ne.symm hr5_r13) (Ne.symm hr5_r14) _ _ _ _ (pairT_supp_other (Ne.symm hr5_r7) (Ne.symm hr5_r8) (Ne.symm hr5_r9) (Ne.symm hr5_r10) _ _ _ _ ((RS i.base).2.2.2.2.1))))
  have S3 : ∀ i : AIdx, SuppAt dim s₃ i.base.sz (pairsT za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ (fun p ↦ recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) i) := fun i ↦ by
    unfold pairsT; exact (pairT_supp_other (Ne.symm hr6_r15) (Ne.symm hr6_r16) (Ne.symm hr6_r17) (Ne.symm hr6_r18) _ _ _ _ (pairT_supp_other (Ne.symm hr6_r11) (Ne.symm hr6_r12) (Ne.symm hr6_r13) (Ne.symm hr6_r14) _ _ _ _ (pairT_supp_other (Ne.symm hr6_r7) (Ne.symm hr6_r8) (Ne.symm hr6_r9) (Ne.symm hr6_r10) _ _ _ _ ((RS i.base).2.2.2.2.2))))
  rw [frame1 (ι := AIdx) s₁ Fa (pad_u dim a σz) hFa _ (fun i ↦ cm (WP i) s₁ (by simp)) _
    (fun i ↦ i.base.sx) S1]
  rw [frame1 (ι := AIdx) s₂ Fb (pad_u dim b σz) hFb _
    (fun i ↦ cm ((within_ifD WDa _).mul (WP i)) s₂ (by simp)) _ (fun i ↦ i.base.sy) S2]
  rw [frame1 (ι := AIdx) s₃ Fc (pad_u dim c σz) hFc _
    (fun i ↦ cm ((within_ifD WDb _).mul ((within_ifD WDa _).mul (WP i))) s₃ (by simp)) _
    (fun i ↦ i.base.sz) S3]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [autoKI_heads hD i]
  rfl

end FormalRV.QParamPPM.CczTeleport
