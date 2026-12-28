import FormalRV.QParamPPM.CczTeleport.Auto.AutoJunk
import FormalRV.QParamPPM.CczTeleport.Invis

/-!
# The `|AutoCCZ>` template's junk is invisible to data observables

`autoJunk` acts on the nine sites and the twenty-seven records only, and keeps trace there
(`invis_autoJunk`).  Each of the 4096 branches weighs `1/4096`: the `|CCZ>` part as in
`invis_cczJunk`, and each routing pair `|kPair|² · (its readout norms) = 1` (`Z`: `1 · 1`,
`X`: `1/4 · 4`).
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.Compile.Passes.Fusion FormalRV.Compile.Passes.WireView
open FormalRV.Descent.Passes (Invis invis_c_eval invis_id)
open FormalRV.Descent.Passes.Invis (comp)

variable {dim : Nat}

/-! ## One readout state against an observable -/

theorem col_sq_gen (a b : ℂ) :
    (FormalRV.Compile.Passes.Fusion.col a b)ᴴ * FormalRV.Compile.Passes.Fusion.col a b =
    (star a * a + star b * b) • proj0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FormalRV.Compile.Passes.Fusion.col, proj0, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply]

theorem proj0_keep {q : Nat} {V : DensityMat dim} (hV : SuppAt dim q false V) :
    pad_u dim q proj0 * V = V := by
  conv_lhs => rw [← suppAt_keep hV]
  show BaseUCom.proj q dim false * (BaseUCom.proj q dim false * V * BaseUCom.proj q dim false) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, BaseUCom.proj_mul_proj, suppAt_keep hV]

/-- A wire left in `FormalRV.Compile.Passes.Fusion.col a b` and clean underneath weighs `|a|² + |b|²`. -/
theorem trace_conj_clean {O : Square dim} {w : Nat} (hO : CommutesAt O w) (a b : ℂ)
    {V : DensityMat dim} (hV : SuppAt dim w false V) :
    (O * conjBy (pad_u dim w (FormalRV.Compile.Passes.Fusion.col a b)) V).trace =
    (star a * a + star b * b) * (O * V).trace := by
  set P := pad_u dim w (FormalRV.Compile.Passes.Fusion.col a b)
  have hPP : Pᴴ * P = (star a * a + star b * b) • pad_u dim w proj0 := by
    rw [pad_u_conjTranspose, pad_u_mul_pad_u, col_sq_gen, pad_u_smul]
  show (O * (P * V * Pᴴ)).trace = _
  rw [show O * (P * V * Pᴴ) = O * P * V * Pᴴ by simp only [Matrix.mul_assoc],
    trace_mul_comm (O * P * V) Pᴴ, show Pᴴ * (O * P * V) = Pᴴ * O * P * V by
      simp only [Matrix.mul_assoc]]
  have hc : Pᴴ * O = O * Pᴴ := by
    rw [pad_u_conjTranspose]; exact (hO _).symm
  rw [hc, Matrix.mul_assoc O Pᴴ P, hPP, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Matrix.mul_assoc, proj0_keep hV]

theorem supp_conj_pad {q w : Nat} (hqw : q ≠ w) (U : Matrix (Fin 2) (Fin 2) ℂ)
    {V : DensityMat dim} (hV : SuppAt dim w false V) :
    SuppAt dim w false (conjBy (pad_u dim q U) V) :=
  suppAt_conjBy _ ((pad_commutesAt hqw U).proj false) hV

/-! ## One routing pair's readout -/

theorem rv_junkP (p q : Fin dim) (c s1 s2 : Bool) :
    rv dim (junkP p q c s1 s2) =
      if c then pad_u dim q (FormalRV.Compile.Passes.Fusion.col (if s2 then 0 else 1)
      (if s2 then 1 else 0)) *
          pad_u dim p (FormalRV.Compile.Passes.Fusion.col (if s1 then 0 else 1)
          (if s1 then 1 else 0))
      else pad_u dim q (FormalRV.Compile.Passes.Fusion.col 1 (if s2 then -1 else 1)) *
      pad_u dim p (FormalRV.Compile.Passes.Fusion.col 1 (if s1 then -1 else 1)) := by
  unfold junkP
  cases c
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, rv_mul, rv_xD, rv_xD]
  · rw [ite_eq_left rfl, ite_eq_left rfl, rv_mul, zD, zD, rv_wireOp, rv_wireOp]

/-- The readout norm of a pair: `1` read in `Z`, `4` read in `X`. -/
noncomputable def pn (c : Bool) : ℂ := if c then 1 else 4

theorem trace_pair {O : Square dim} {p q : Fin dim} (hOp : CommutesAt O p) (hOq : CommutesAt O q)
    (hpq : (p : Nat) ≠ q) (c s1 s2 : Bool) {V : DensityMat dim} (hVp : SuppAt dim p false V)
    (hVq : SuppAt dim q false V) :
    (O * conjBy (rv dim (junkP p q c s1 s2)) V).trace = pn c * (O * V).trace := by
  rw [rv_junkP]
  cases c
  · rw [ite_eq_right Bool.false_ne_true, conjBy_mul,
      trace_conj_clean hOq _ _ (supp_conj_pad hpq _ hVq), trace_conj_clean hOp _ _ hVp]
    cases s1 <;> cases s2 <;> simp [pn] <;> ring
  · rw [ite_eq_left rfl, conjBy_mul, trace_conj_clean hOq _ _ (supp_conj_pad hpq _ hVq),
      trace_conj_clean hOp _ _ hVp]
    cases s1 <;> cases s2 <;> simp [pn]

theorem supp_pair {p q : Fin dim} {w : Nat} (hp : (p : Nat) ≠ w) (hq : (q : Nat) ≠ w)
    (c s1 s2 : Bool) {V : DensityMat dim} (hV : SuppAt dim w false V) :
    SuppAt dim w false (conjBy (rv dim (junkP p q c s1 s2)) V) := by
  rw [rv_junkP]
  cases c
  · rw [ite_eq_right Bool.false_ne_true, conjBy_mul]
    exact supp_conj_pad hq _ (supp_conj_pad hp _ hV)
  · rw [ite_eq_left rfl, conjBy_mul]; exact supp_conj_pad hq _ (supp_conj_pad hp _ hV)

/-! ## The weights -/

theorem nsq_kPair (c s1 s2 pu pv : Bool) :
    Complex.normSq (kPair c s1 s2 pu pv) = if c then 1 else 1 / 4 := by
  cases c <;> cases s1 <;> cases s2 <;> cases pu <;> cases pv <;>
    simp [kPair, sgn, Complex.normSq_apply] <;> norm_num

theorem nsq_kap (s m : Bool) : Complex.normSq (kap s m) = 1 / 4 := by
  cases s <;> cases m <;> simp [kap, Complex.normSq_apply] <;> norm_num

theorem nsq_sgn (b : Bool) : Complex.normSq (sgn b) = 1 := by
  cases b <;> simp [sgn]

theorem autoW_sq (ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 : Bool) :
    autoW ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 * star (autoW ma mb mc sx sy sz s1 s2 t1 t2 w1 w2) *
      (8 * (pn ma * pn mb * pn mc)) = 1 / 4096 := by
  rw [Complex.star_def, Complex.mul_conj]
  have h8 : Complex.normSq (((Real.sqrt 8 : ℝ) : ℂ))⁻¹ = 1 / 8 := by
    rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [autoW, kAuto, map_mul, nsq_kPair, nsq_kap, nsq_sgn, h8]
  cases ma <;> cases mb <;> cases mc <;> simp [pn] <;> norm_num

/-! ## Records against an observable -/

theorem trace_pairT {O : Square dim} {z1 z2 x1 x2 : Nat}
    (hlt : ∀ r ∈ [z1, z2, x1, x2], r < dim) (hO : ∀ r ∈ [z1, z2, x1, x2], CommutesAt O r)
    (c s1 s2 : Bool) (Z : DensityMat dim) :
    (O * pairT z1 z2 x1 x2 c s1 s2 Z).trace = (O * Z).trace := by
  unfold pairT; split
  · rw [trace_flip (hlt z2 (by simp)) (hO z2 (by simp)),
      trace_flip (hlt z1 (by simp)) (hO z1 (by simp))]
  · rw [trace_flip (hlt x2 (by simp)) (hO x2 (by simp)),
      trace_flip (hlt x1 (by simp)) (hO x1 (by simp))]

theorem allRecs_other {m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ w : Nat}
    (hw : w ∉ [m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂])
    (i : AIdx) (b : Bool) {τ : DensityMat dim} (h : SuppAt dim w b τ) :
    SuppAt dim w b (allRecs m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ i
    τ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
  obtain ⟨wm₁, wm₂, wm₃, ws₁, ws₂, ws₃, wza₁, wza₂, wxa₁, wxa₂, wzb₁, wzb₂, wxb₁, wxb₂, wzc₁, wzc₂,
    wxc₁, wxc₂⟩ := hw
  unfold allRecs
  exact pairT_supp_other (Ne.symm wzc₁) (Ne.symm wzc₂) (Ne.symm wxc₁) (Ne.symm wxc₂) _ _ _ _
    (pairT_supp_other (Ne.symm wzb₁) (Ne.symm wzb₂) (Ne.symm wxb₁) (Ne.symm wxb₂) _ _ _ _
      (pairT_supp_other (Ne.symm wza₁) (Ne.symm wza₂) (Ne.symm wxa₁) (Ne.symm wxa₂) _ _ _ _
        (recs_other (by simp [wm₁, wm₂, wm₃, ws₁, ws₂, ws₃]) _ b h)))

theorem trace_allRecs {O : Square dim}
    {m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat}
    (hlt : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂,
    xc₁, xc₂], r < dim)
    (hO : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂,
    xc₁, xc₂], CommutesAt O r) (i : AIdx) (Z : DensityMat dim) :
    (O * allRecs m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ i Z).trace =
      (O * Z).trace := by
  have sb : ∀ {l : List Nat}, (∀ r ∈ l, r ∈ [m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂,
      xb₁, xb₂, zc₁, zc₂, xc₁, xc₂]) → (∀ r ∈ l, r < dim) ∧ (∀ r ∈ l, CommutesAt O r) :=
    fun hl ↦ ⟨fun r hr ↦ hlt r (hl r hr), fun r hr ↦ hO r (hl r hr)⟩
  have hc := sb (l := [zc₁, zc₂, xc₁, xc₂]) (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h <;> simp [h])
  have hb := sb (l := [zb₁, zb₂, xb₁, xb₂]) (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h <;> simp [h])
  have ha := sb (l := [za₁, za₂, xa₁, xa₂]) (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h <;> simp [h])
  have hr := sb (l := [m₁, m₂, m₃, s₁, s₂, s₃]) (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> simp [h])
  unfold allRecs
  rw [trace_pairT hc.1 hc.2, trace_pairT hb.1 hb.2, trace_pairT ha.1 ha.2, trace_recs hr.1 hr.2]

/-- **The nine readout states weigh `8 · pn ma · pn mb · pn mc`** against an observable that
commutes on the sites, on a state clean there. -/
theorem trace_autoAnc (x y z p1 q1 p2 q2 p3 q3 : Fin dim)
    (hd : [x, y, z, p1, q1, p2, q2, p3, q3].Nodup)
    {O : Square dim} (hO : ∀ q : Fin dim, q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → CommutesAt O q)
    (ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 : Bool) {W : DensityMat dim}
    (hW : ∀ q : Fin dim, q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → SuppAt dim q false W) :
    (O * conjBy (autoAnc x y z p1 q1 p2 q2 p3 q3 ma mb mc sx sy sz s1 s2 t1 t2 w1 w2) W).trace =
      8 * (pn ma * pn mb * pn mc) * (O * W).trace := by
  have hd' := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd'
  obtain ⟨⟨hw0_w1, hw0_w2, hw0_w3, hw0_w4, hw0_w5, hw0_w6, hw0_w7, hw0_w8⟩,
    ⟨hw1_w2, hw1_w3, hw1_w4, hw1_w5, hw1_w6, hw1_w7, hw1_w8⟩,
    ⟨hw2_w3, hw2_w4, hw2_w5, hw2_w6, hw2_w7, hw2_w8⟩, ⟨hw3_w4, hw3_w5, hw3_w6, hw3_w7, hw3_w8⟩,
    ⟨hw4_w5, hw4_w6, hw4_w7, hw4_w8⟩, ⟨hw5_w6, hw5_w7, hw5_w8⟩, ⟨hw6_w7, hw6_w8⟩, hw7_w8, -⟩ := hd'
  have nx : ∀ {u v : Fin dim}, u ≠ v → (u : Nat) ≠ v := fun h e ↦ h (Fin.ext e)
  unfold autoAnc
  simp only [rv_mul, rv_xD, conjBy_mul]
  rw [trace_conj_clean (hO x (by simp)) _ _
    (supp_conj_pad (nx (Ne.symm hw0_w1)) _
    (supp_conj_pad (nx (Ne.symm hw0_w2)) _
    (supp_pair (nx (Ne.symm hw0_w7)) (nx (Ne.symm hw0_w8)) _ _ _
    (supp_pair (nx (Ne.symm hw0_w5)) (nx (Ne.symm hw0_w6)) _ _ _
    (supp_pair (nx (Ne.symm hw0_w3)) (nx (Ne.symm hw0_w4)) _ _ _ (hW x (by simp))))))),
    trace_conj_clean (hO y (by simp)) _ _
    (supp_conj_pad (nx (Ne.symm hw1_w2)) _
    (supp_pair (nx (Ne.symm hw1_w7)) (nx (Ne.symm hw1_w8)) _ _ _
    (supp_pair (nx (Ne.symm hw1_w5)) (nx (Ne.symm hw1_w6)) _ _ _
    (supp_pair (nx (Ne.symm hw1_w3)) (nx (Ne.symm hw1_w4)) _ _ _ (hW y (by simp)))))),
    trace_conj_clean (hO z (by simp)) _ _
      (supp_pair (nx (Ne.symm hw2_w7)) (nx (Ne.symm hw2_w8)) _ _ _
      (supp_pair (nx (Ne.symm hw2_w5)) (nx (Ne.symm hw2_w6)) _ _ _
      (supp_pair (nx (Ne.symm hw2_w3)) (nx (Ne.symm hw2_w4)) _ _ _ (hW z (by simp))))),
    trace_pair (hO p3 (by simp)) (hO q3 (by simp)) (nx hw7_w8) _ _ _
      (supp_pair (nx hw5_w7) (nx hw6_w7) _ _ _
      (supp_pair (nx hw3_w7) (nx hw4_w7) _ _ _ (hW p3 (by simp))))
      (supp_pair (nx hw5_w8) (nx hw6_w8) _ _ _
      (supp_pair (nx hw3_w8) (nx hw4_w8) _ _ _ (hW q3 (by simp)))),
    trace_pair (hO p2 (by simp)) (hO q2 (by simp)) (nx hw5_w6) _ _ _
      (supp_pair (nx hw3_w5) (nx hw4_w5) _ _ _ (hW p2 (by simp)))
      (supp_pair (nx hw3_w6) (nx hw4_w6) _ _ _ (hW q2 (by simp))),
    trace_pair (hO p1 (by simp)) (hO q1 (by simp)) (nx hw3_w4) _ _ _ (hW p1 (by simp))
      (hW q1 (by simp))]
  have h2 : ∀ s : Bool, star (1 : ℂ) * 1 + star (if s then (-1 : ℂ) else 1) *
    (if s then -1 else 1) = 2 := by
    intro s; cases s <;> norm_num
  rw [h2, h2, h2]; ring

theorem autoClean_lands (rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ : Nat)
    (hR : [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈].Nodup)
    (hlt : ∀ r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈], r < dim) (σ : DensityMat dim) :
    ∀ r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈],
    SuppAt dim r false (c_eval (autoCleanCom rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) σ) := by
  have hR' := hR
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hR'
  obtain ⟨⟨hr0_r1, hr0_r2, hr0_r3, hr0_r4, hr0_r5, hr0_r6, hr0_r7, hr0_r8⟩,
    ⟨hr1_r2, hr1_r3, hr1_r4, hr1_r5, hr1_r6, hr1_r7, hr1_r8⟩,
    ⟨hr2_r3, hr2_r4, hr2_r5, hr2_r6, hr2_r7, hr2_r8⟩, ⟨hr3_r4, hr3_r5, hr3_r6, hr3_r7, hr3_r8⟩,
    ⟨hr4_r5, hr4_r6, hr4_r7, hr4_r8⟩, ⟨hr5_r6, hr5_r7, hr5_r8⟩, ⟨hr6_r7, hr6_r8⟩, hr7_r8, -⟩ := hR'
  have e : c_eval (autoCleanCom rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) σ = c_eval (cleanCom r₆ r₇ r₈)
      (c_eval (cleanCom r₃ r₄ r₅) (c_eval (cleanCom rx ry rz) σ)) := by
    simp only [autoCleanCom, c_eval_useq]
  have L0 := cleanCom_lands (hlt rx (by simp)) (hlt ry (by simp)) (hlt rz (by simp)) hr0_r1 hr0_r2
    hr1_r2 σ
  have L1 := cleanCom_lands (hlt r₃ (by simp)) (hlt r₄ (by simp)) (hlt r₅ (by simp)) hr3_r4 hr3_r5
    hr4_r5 (c_eval (cleanCom rx ry rz) σ)
  have L2 := cleanCom_lands (hlt r₆ (by simp)) (hlt r₇ (by simp)) (hlt r₈ (by simp)) hr6_r7 hr6_r8
    hr7_r8 (c_eval (cleanCom r₃ r₄ r₅) (c_eval (cleanCom rx ry rz) σ))
  intro r hr; rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h
  · rw [h]; exact (suppAt_c_eval_of_fresh (hlt rx (by simp)) _ (fresh_clean hr0_r6 hr0_r7 hr0_r8)
      (suppAt_c_eval_of_fresh (hlt rx (by simp)) _ (fresh_clean hr0_r3 hr0_r4 hr0_r5) L0.1))
  · rw [h]; exact (suppAt_c_eval_of_fresh (hlt ry (by simp)) _ (fresh_clean hr1_r6 hr1_r7 hr1_r8)
      (suppAt_c_eval_of_fresh (hlt ry (by simp)) _ (fresh_clean hr1_r3 hr1_r4 hr1_r5) L0.2.1))
  · rw [h]; exact (suppAt_c_eval_of_fresh (hlt rz (by simp)) _ (fresh_clean hr2_r6 hr2_r7 hr2_r8)
      (suppAt_c_eval_of_fresh (hlt rz (by simp)) _ (fresh_clean hr2_r3 hr2_r4 hr2_r5) L0.2.2))
  · rw [h]; exact (suppAt_c_eval_of_fresh (hlt r₃ (by simp)) _ (fresh_clean hr3_r6 hr3_r7 hr3_r8)
      L1.1)
  · rw [h]; exact (suppAt_c_eval_of_fresh (hlt r₄ (by simp)) _ (fresh_clean hr4_r6 hr4_r7 hr4_r8)
      L1.2.1)
  · rw [h]; exact (suppAt_c_eval_of_fresh (hlt r₅ (by simp)) _ (fresh_clean hr5_r6 hr5_r7 hr5_r8)
      L1.2.2)
  · rw [h]; exact L2.1
  · rw [h]; exact L2.2.1
  · rw [h]; exact L2.2.2

/-- **The reset lands the nine sites in `|0⟩`** on every input clean on the reset records. -/
theorem autoReset_sites (x y z p1 q1 p2 q2 p3 q3 : Fin dim) (rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ : Nat)
    (hd : [x, y, z, p1, q1, p2, q2, p3, q3].Nodup) (hR : [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈].Nodup)
    (hRS : ∀ r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈],
    r ∉ [(x : Nat), y, z, p1, q1, p2, q2, p3, q3]) (hlt :
    ∀ r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈], r < dim)
    (σ : DensityMat dim) (hσ : ∀ r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈], SuppAt dim r false σ) :
    ∀ q : Fin dim, q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] →
    SuppAt dim q false (c_eval (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈)
    σ) := by
  have hd' := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd'
  obtain ⟨⟨hw0_w1, hw0_w2, hw0_w3, hw0_w4, hw0_w5, hw0_w6, hw0_w7, hw0_w8⟩,
    ⟨hw1_w2, hw1_w3, hw1_w4, hw1_w5, hw1_w6, hw1_w7, hw1_w8⟩,
    ⟨hw2_w3, hw2_w4, hw2_w5, hw2_w6, hw2_w7, hw2_w8⟩, ⟨hw3_w4, hw3_w5, hw3_w6, hw3_w7, hw3_w8⟩,
    ⟨hw4_w5, hw4_w6, hw4_w7, hw4_w8⟩, ⟨hw5_w6, hw5_w7, hw5_w8⟩, ⟨hw6_w7, hw6_w8⟩, hw7_w8, -⟩ := hd'
  have nx : ∀ {u v : Fin dim}, u ≠ v → (u : Nat) ≠ v := fun h e ↦ h (Fin.ext e)
  have hR' := hR
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hR'
  obtain ⟨⟨hr0_r1, hr0_r2, hr0_r3, hr0_r4, hr0_r5, hr0_r6, hr0_r7, hr0_r8⟩,
    ⟨hr1_r2, hr1_r3, hr1_r4, hr1_r5, hr1_r6, hr1_r7, hr1_r8⟩,
    ⟨hr2_r3, hr2_r4, hr2_r5, hr2_r6, hr2_r7, hr2_r8⟩, ⟨hr3_r4, hr3_r5, hr3_r6, hr3_r7, hr3_r8⟩,
    ⟨hr4_r5, hr4_r6, hr4_r7, hr4_r8⟩, ⟨hr5_r6, hr5_r7, hr5_r8⟩, ⟨hr6_r7, hr6_r8⟩, hr7_r8, -⟩ := hR'
  have inS : ∀ q : Fin dim, q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] →
    (q : Nat) ∈ [(x : Nat), y, z, p1, q1, p2, q2, p3, q3] := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have wr : ∀ (w : Fin dim) (r : Nat), w ∈ [x, y, z, p1, q1, p2, q2, p3, q3] →
    r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈] →
      (w : Nat) ≠ r := fun w r hw hr e ↦ hRS r hr (e ▸ inS w hw)
  have e : c_eval (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) σ =
      c_eval (resetCom q2 p3 q3 r₆ r₇ r₈) (c_eval (resetCom p1 q1 p2 r₃ r₄ r₅)
        (c_eval (resetCom x y z rx ry rz) σ)) := by
    simp only [autoResetCom, c_eval_useq]
  obtain ⟨A1, A2, A3, A4⟩ := reset3 (u := x) (v := y) (w := z) (nx hw0_w1) (nx hw0_w2) (nx hw1_w2)
    (hlt rx (by simp)) (hlt ry (by simp)) (hlt rz (by simp)) hr0_r1 hr0_r2 hr1_r2
    (Ne.symm (wr x rx (by simp) (by simp))) (Ne.symm (wr y rx (by simp) (by simp)))
      (Ne.symm (wr z rx (by simp) (by simp))) (Ne.symm (wr x ry (by simp) (by simp)))
      (Ne.symm (wr y ry (by simp) (by simp))) (Ne.symm (wr z ry (by simp) (by simp)))
      (Ne.symm (wr x rz (by simp) (by simp))) (Ne.symm (wr y rz (by simp) (by simp)))
      (Ne.symm (wr z rz (by simp) (by simp)))
    σ
    (hσ rx (by simp))
    (hσ ry (by simp))
    (hσ rz (by simp))
  obtain ⟨B1, B2, B3, B4⟩ :=
    reset3 (u := p1) (v := q1) (w := p2) (nx hw3_w4) (nx hw3_w5) (nx hw4_w5)
    (hlt r₃ (by simp)) (hlt r₄ (by simp)) (hlt r₅ (by simp)) hr3_r4 hr3_r5 hr4_r5
    (Ne.symm (wr p1 r₃ (by simp) (by simp))) (Ne.symm (wr q1 r₃ (by simp) (by simp)))
      (Ne.symm (wr p2 r₃ (by simp) (by simp))) (Ne.symm (wr p1 r₄ (by simp) (by simp)))
      (Ne.symm (wr q1 r₄ (by simp) (by simp))) (Ne.symm (wr p2 r₄ (by simp) (by simp)))
      (Ne.symm (wr p1 r₅ (by simp) (by simp))) (Ne.symm (wr q1 r₅ (by simp) (by simp)))
      (Ne.symm (wr p2 r₅ (by simp) (by simp)))
    (c_eval (resetCom x y z rx ry rz) σ)
    (A4 r₃ (hlt r₃ (by simp)) (Ne.symm (wr x r₃ (by simp) (by simp)))
      (Ne.symm (wr y r₃ (by simp) (by simp))) (Ne.symm (wr z r₃ (by simp) (by simp)))
      (Ne.symm hr0_r3) (Ne.symm hr1_r3) (Ne.symm hr2_r3) (hσ r₃ (by simp)))
    (A4 r₄ (hlt r₄ (by simp)) (Ne.symm (wr x r₄ (by simp) (by simp)))
      (Ne.symm (wr y r₄ (by simp) (by simp))) (Ne.symm (wr z r₄ (by simp) (by simp)))
      (Ne.symm hr0_r4) (Ne.symm hr1_r4) (Ne.symm hr2_r4) (hσ r₄ (by simp)))
    (A4 r₅ (hlt r₅ (by simp)) (Ne.symm (wr x r₅ (by simp) (by simp)))
      (Ne.symm (wr y r₅ (by simp) (by simp))) (Ne.symm (wr z r₅ (by simp) (by simp)))
      (Ne.symm hr0_r5) (Ne.symm hr1_r5) (Ne.symm hr2_r5) (hσ r₅ (by simp)))
  obtain ⟨C1, C2, C3, C4⟩ :=
    reset3 (u := q2) (v := p3) (w := q3) (nx hw6_w7) (nx hw6_w8) (nx hw7_w8)
    (hlt r₆ (by simp)) (hlt r₇ (by simp)) (hlt r₈ (by simp)) hr6_r7 hr6_r8 hr7_r8
    (Ne.symm (wr q2 r₆ (by simp) (by simp))) (Ne.symm (wr p3 r₆ (by simp) (by simp)))
      (Ne.symm (wr q3 r₆ (by simp) (by simp))) (Ne.symm (wr q2 r₇ (by simp) (by simp)))
      (Ne.symm (wr p3 r₇ (by simp) (by simp))) (Ne.symm (wr q3 r₇ (by simp) (by simp)))
      (Ne.symm (wr q2 r₈ (by simp) (by simp))) (Ne.symm (wr p3 r₈ (by simp) (by simp)))
      (Ne.symm (wr q3 r₈ (by simp) (by simp)))
    (c_eval (resetCom p1 q1 p2 r₃ r₄ r₅) (c_eval (resetCom x y z rx ry rz) σ))
    (B4 r₆ (hlt r₆ (by simp)) (Ne.symm (wr p1 r₆ (by simp) (by simp)))
      (Ne.symm (wr q1 r₆ (by simp) (by simp))) (Ne.symm (wr p2 r₆ (by simp) (by simp)))
      (Ne.symm hr3_r6) (Ne.symm hr4_r6) (Ne.symm hr5_r6)
      (A4 r₆ (hlt r₆ (by simp)) (Ne.symm (wr x r₆ (by simp) (by simp)))
      (Ne.symm (wr y r₆ (by simp) (by simp))) (Ne.symm (wr z r₆ (by simp) (by simp)))
      (Ne.symm hr0_r6) (Ne.symm hr1_r6) (Ne.symm hr2_r6) (hσ r₆ (by simp))))
    (B4 r₇ (hlt r₇ (by simp)) (Ne.symm (wr p1 r₇ (by simp) (by simp)))
      (Ne.symm (wr q1 r₇ (by simp) (by simp))) (Ne.symm (wr p2 r₇ (by simp) (by simp)))
      (Ne.symm hr3_r7) (Ne.symm hr4_r7) (Ne.symm hr5_r7)
      (A4 r₇ (hlt r₇ (by simp)) (Ne.symm (wr x r₇ (by simp) (by simp)))
      (Ne.symm (wr y r₇ (by simp) (by simp))) (Ne.symm (wr z r₇ (by simp) (by simp)))
      (Ne.symm hr0_r7) (Ne.symm hr1_r7) (Ne.symm hr2_r7) (hσ r₇ (by simp))))
    (B4 r₈ (hlt r₈ (by simp)) (Ne.symm (wr p1 r₈ (by simp) (by simp)))
      (Ne.symm (wr q1 r₈ (by simp) (by simp))) (Ne.symm (wr p2 r₈ (by simp) (by simp)))
      (Ne.symm hr3_r8) (Ne.symm hr4_r8) (Ne.symm hr5_r8)
      (A4 r₈ (hlt r₈ (by simp)) (Ne.symm (wr x r₈ (by simp) (by simp)))
      (Ne.symm (wr y r₈ (by simp) (by simp))) (Ne.symm (wr z r₈ (by simp) (by simp)))
      (Ne.symm hr0_r8) (Ne.symm hr1_r8) (Ne.symm hr2_r8) (hσ r₈ (by simp))))
  intro q hq; rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h
  · rw [h]; exact (C4 (x : Nat) x.isLt (nx hw0_w6) (nx hw0_w7) (nx hw0_w8)
      (wr x r₆ (by simp) (by simp)) (wr x r₇ (by simp) (by simp)) (wr x r₈ (by simp) (by simp))
      (B4 (x : Nat) x.isLt (nx hw0_w3) (nx hw0_w4) (nx hw0_w5) (wr x r₃ (by simp) (by simp))
      (wr x r₄ (by simp) (by simp)) (wr x r₅ (by simp) (by simp)) A1))
  · rw [h]; exact (C4 (y : Nat) y.isLt (nx hw1_w6) (nx hw1_w7) (nx hw1_w8)
      (wr y r₆ (by simp) (by simp)) (wr y r₇ (by simp) (by simp)) (wr y r₈ (by simp) (by simp))
      (B4 (y : Nat) y.isLt (nx hw1_w3) (nx hw1_w4) (nx hw1_w5) (wr y r₃ (by simp) (by simp))
      (wr y r₄ (by simp) (by simp)) (wr y r₅ (by simp) (by simp)) A2))
  · rw [h]; exact (C4 (z : Nat) z.isLt (nx hw2_w6) (nx hw2_w7) (nx hw2_w8)
      (wr z r₆ (by simp) (by simp)) (wr z r₇ (by simp) (by simp)) (wr z r₈ (by simp) (by simp))
      (B4 (z : Nat) z.isLt (nx hw2_w3) (nx hw2_w4) (nx hw2_w5) (wr z r₃ (by simp) (by simp))
      (wr z r₄ (by simp) (by simp)) (wr z r₅ (by simp) (by simp)) A3))
  · rw [h]; exact (C4 (p1 : Nat) p1.isLt (nx hw3_w6) (nx hw3_w7) (nx hw3_w8)
      (wr p1 r₆ (by simp) (by simp)) (wr p1 r₇ (by simp) (by simp))
      (wr p1 r₈ (by simp) (by simp)) B1)
  · rw [h]; exact (C4 (q1 : Nat) q1.isLt (nx hw4_w6) (nx hw4_w7) (nx hw4_w8)
      (wr q1 r₆ (by simp) (by simp)) (wr q1 r₇ (by simp) (by simp))
      (wr q1 r₈ (by simp) (by simp)) B2)
  · rw [h]; exact (C4 (p2 : Nat) p2.isLt (nx hw5_w6) (nx hw5_w7) (nx hw5_w8)
      (wr p2 r₆ (by simp) (by simp)) (wr p2 r₇ (by simp) (by simp))
      (wr p2 r₈ (by simp) (by simp)) B3)
  · rw [h]; exact C1
  · rw [h]; exact C2
  · rw [h]; exact C3

/-- **The `|AutoCCZ>` template's junk is invisible to data observables.** -/
theorem invis_autoJunk {D : Nat} (x y z p1 q1 p2 q2 p3 q3 : Fin dim) (rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ : Nat)
    (m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat)
    (hd : [x, y, z, p1, q1, p2, q2, p3, q3].Nodup) (hR : [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂].Nodup)
    (hRS : ∀ r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], r ∉ [(x : Nat), y, z, p1, q1, p2, q2, p3, q3])
    (hlt : ∀ r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], r < dim)
    (hDs : ∀ q : Fin dim, q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → D ≤ q) (hDr : ∀ r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], D ≤ r) :
    Invis D (autoJunk x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂) := by
  intro O hO X
  have hR9 : [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈].Nodup := hR.sublist (List.sublist_append_left [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈] [m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂])
  set Y := c_eval (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) (c_eval (autoCleanCom rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) X) with hYdef
  have hY : (O * Y).trace = (O * X).trace := by
    have hf : ∀ w, w < D → ComFresh w (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ : BaseCom dim) ∧
        ComFresh w (autoCleanCom rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ : BaseCom dim) := by
      intro w hw
      have a0 := hDs x (by simp)
      have a1 := hDs y (by simp)
      have a2 := hDs z (by simp)
      have a3 := hDs p1 (by simp)
      have a4 := hDs q1 (by simp)
      have a5 := hDs p2 (by simp)
      have a6 := hDs q2 (by simp)
      have a7 := hDs p3 (by simp)
      have a8 := hDs q3 (by simp)
      have b0 := hDr rx (by simp)
      have b1 := hDr ry (by simp)
      have b2 := hDr rz (by simp)
      have b3 := hDr r₃ (by simp)
      have b4 := hDr r₄ (by simp)
      have b5 := hDr r₅ (by simp)
      have b6 := hDr r₆ (by simp)
      have b7 := hDr r₇ (by simp)
      have b8 := hDr r₈ (by simp)
      simp only [autoResetCom, resetCom, autoCleanCom, cleanCom, mzIntoComC, ComFresh, BaseUCom.X,
        BaseUCom.is_fresh, and_true]
      omega
    have i1 : Invis D (c_eval (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) : DensityMat dim → DensityMat dim) :=
      invis_c_eval (.useq (.useq (comOK_mzInto x.isLt (hlt rx (by simp))) (.useq (comOK_mzInto y.isLt (hlt ry (by simp))) (comOK_mzInto z.isLt (hlt rz (by simp))))) (.useq (.useq (comOK_mzInto p1.isLt (hlt r₃ (by simp))) (.useq (comOK_mzInto q1.isLt (hlt r₄ (by simp))) (comOK_mzInto p2.isLt (hlt r₅ (by simp))))) (.useq (comOK_mzInto q2.isLt (hlt r₆ (by simp))) (.useq (comOK_mzInto p3.isLt (hlt r₇ (by simp))) (comOK_mzInto q3.isLt (hlt r₈ (by simp))))))) (fun w hw ↦ (hf w hw).1)
    have i2 : Invis D (c_eval (autoCleanCom rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) : DensityMat dim → DensityMat dim) :=
      invis_c_eval (.useq (.useq (comOK_clean1 (hlt rx (by simp))) (.useq (comOK_clean1 (hlt ry (by simp))) (comOK_clean1 (hlt rz (by simp))))) (.useq (.useq (comOK_clean1 (hlt r₃ (by simp))) (.useq (comOK_clean1 (hlt r₄ (by simp))) (comOK_clean1 (hlt r₅ (by simp))))) (.useq (comOK_clean1 (hlt r₆ (by simp))) (.useq (comOK_clean1 (hlt r₇ (by simp))) (comOK_clean1 (hlt r₈ (by simp))))))) (fun w hw ↦ (hf w hw).2)
    exact (i1.comp i2) O hO X
  have hYS := autoReset_sites x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ hd hR9 (fun r hr ↦ hRS r ((show ∀ w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈], w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) r hr))
    (fun r hr ↦ hlt r ((show ∀ w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈], w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) r hr)) _
    (autoClean_lands rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ hR9 (fun r hr ↦ hlt r ((show ∀ w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈], w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) r hr)) X)
  have inS : ∀ q : Fin dim, q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → (q : Nat) ∈ [(x : Nat), y, z, p1, q1, p2, q2, p3, q3] := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hWs : ∀ i : AIdx, ∀ q : Fin dim, q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] →
      SuppAt dim q false (allRecs m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ i Y) :=
    fun i q hq ↦ allRecs_other (fun h ↦ hRS q ((show ∀ w ∈ [m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) q h) (inS q hq)) i false (hYS q hq)
  have one : ∀ i : AIdx, (O * ((autoW i.base.ma i.base.mb i.base.mc i.base.sx i.base.sy i.base.sz
      i.s1 i.s2 i.t1 i.t2 i.w1 i.w2 * star (autoW i.base.ma i.base.mb i.base.mc i.base.sx i.base.sy
      i.base.sz i.s1 i.s2 i.t1 i.t2 i.w1 i.w2)) • conjBy (autoAnc x y z p1 q1 p2 q2 p3 q3 i.base.ma
      i.base.mb i.base.mc i.base.sx i.base.sy i.base.sz i.s1 i.s2 i.t1 i.t2 i.w1 i.w2)
      (allRecs m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ i Y))).trace =
      (1 / 4096 : ℂ) * (O * X).trace := by
    intro i
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul,
      trace_autoAnc x y z p1 q1 p2 q2 p3 q3 hd (fun q hq ↦ hO q (hDs q hq)) _ _ _ _ _ _ _ _ _ _ _ _ (hWs i),
      trace_allRecs (fun r hr ↦ hlt r ((show ∀ w ∈ [m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) r hr))
        (fun r hr ↦ hO r (hDr r ((show ∀ w ∈ [m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) r hr))) i Y, hY, ← mul_assoc, autoW_sq]
  unfold autoJunk
  rw [Matrix.mul_sum, Matrix.trace_sum]
  simp only [← hYdef]
  rw [Finset.sum_congr rfl fun i _ ↦ one i, Finset.sum_const, Finset.card_univ]
  simp only [AIdx, Idx, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

end FormalRV.QParamPPM.CczTeleport
